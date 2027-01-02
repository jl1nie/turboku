//! Try FUZIX programs without FUZIX: a 6809 with 64 KB, and its system calls answered here.
//!
//! What a program sees follows FUZIX's own sources: the header and the memory a program
//! gets (syscall_exec16.c), the stack it starts with, `swi` and where the values are
//! (lowlevel-6809.s, kernel09), the numbers of calls and errors (syscall_name.h, kernel.h).
//! What the bare 6809 would let pass and FUZIX would not is a mistake here: writing
//! outside $0100-$dfff, or relying on what memory held before.
use crate::link::Image;
use crate::run::End;
use crate::screen::{Screen, letter};
use rs6809::{Bus, Cpu};
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, VecDeque};
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::{Component, Path, PathBuf};
use std::rc::Rc;

const LOW: u16 = 0x0100;
const TOP: u16 = 0xe000;
/// Where `swi` goes: an RTI, reached after the call is answered.
const GATE: u16 = 0xff00;
/// Where a single function returns to.
const BACK: u16 = 0xff10;

pub mod errno {
    pub const ENOENT: u16 = 2;
    pub const ENOSYS: u16 = 38;
    pub const E2BIG: u16 = 7;
    pub const EBADF: u16 = 9;
    pub const EACCES: u16 = 13;
    pub const ENOMEM: u16 = 12;
    pub const EFAULT: u16 = 14;
    pub const EEXIST: u16 = 17;
    pub const EISDIR: u16 = 21;
    pub const EINVAL: u16 = 22;
    pub const EMFILE: u16 = 24;
    pub const EIO: u16 = 5;
    pub const ENOSPC: u16 = 28;
    pub const ECHILD: u16 = 10;
    pub const ENOTDIR: u16 = 20;
    pub const ENOTTY: u16 = 25;
    pub const EPIPE: u16 = 32;
}
use errno::*;
/// The call is made again later.
const WAIT: u16 = 0xffff;
/// What is said when there is a terminal and all its keys were typed.
pub const LAST_KEY: &str = "no more keys";

#[derive(Debug, Clone)]
pub enum Disk {
    Memory(BTreeMap<String, Vec<u8>>),
    /// Files of a real folder; nothing outside it.
    Folder(PathBuf),
}
enum Open {
    In,
    Out,
    Err,
    /// The place is that of all who have it from the same `open`.
    Mem { name: String, at: Rc<Cell<usize>> },
    Real(std::fs::File),
    /// What there is to read of a folder.
    List(Vec<u8>, usize),
    Pipe(Rc<RefCell<Vec<u8>>>),
}
/// A process and those that it forked share it.
type Shared = Rc<RefCell<Handle>>;
/// How much a pipe holds.
const PIPE: usize = 512;
/// A terminal: what is typed, and what shows.
pub struct Tty {
    pub screen: Screen,
    /// What will be typed. Each part comes when the program has nothing to do but wait.
    pub keys: VecDeque<Vec<u8>>,
    /// What the screen showed each time before that.
    pub shots: Vec<Screen>,
    /// The terminal that ku runs in: what it sends comes from here.
    pub real: Option<std::sync::mpsc::Receiver<Vec<u8>>>,
    typed: VecDeque<u8>,
    how: [u8; 20],
    /// A read came back with nothing, and nobody did anything since.
    idle: bool,
    /// Control-C was typed.
    stop: bool,
    /// The next character comes after the time of a read.
    late: bool,
}
impl Tty {
    pub fn new(keys: &[&[u8]]) -> Tty {
        let mut how = [0; 20];
        // ICRNL and IXON; OPOST and ONLCR; 8 bits; ECHO, ECHOE, ECHOK, ICANON and ISIG.
        how[..8].copy_from_slice(&[0x10, 0x02, 0, 0x05, 0, 0xbe, 0, 0x57]);
        how[8..16].copy_from_slice(&[4, 0, 8, 3, 21, 28, 17, 19]);
        Tty { screen: Screen::default(), keys: keys.iter().map(|k| k.to_vec()).collect(), shots: vec![], real: None, typed: VecDeque::new(), how, idle: false, stop: false, late: false }
    }
    /// What the terminal sends for Backspace, as stty tells the system: 8 at first.
    pub fn erase(&mut self, c: u8) {
        self.how[10] = c
    }
    fn raw(&self) -> bool {
        self.how[7] & 0x10 == 0
    }
    fn show(&mut self, text: &[u8]) -> Result<(), u16> {
        let mut v = vec![];
        for c in text {
            if *c == b'\n' && self.how[3] & 5 == 5 {
                v.push(b'\r')
            }
            v.push(*c)
        }
        self.idle = false;
        self.screen.put(&v);
        if self.real.is_some() {
            let s: String = v.iter().map(|c| letter(*c)).collect();
            let mut o = std::io::stdout();
            o.write_all(s.as_bytes()).and_then(|_| o.flush()).map_err(|_| EIO)?
        }
        Ok(())
    }
    fn type_(&mut self, keys: &[u8]) {
        for c in keys {
            let c = if *c == 13 && self.how[1] & 2 != 0 { 10 } else { *c };
            if !self.raw() && (c == 8 || c == 127) {
                if self.typed.back().is_some_and(|c| *c != 10) {
                    self.typed.pop_back();
                    let _ = self.show(b"\x08 \x08");
                }
                continue;
            }
            if self.how[7] & 0x40 != 0 && c == self.how[11] {
                self.stop = true;
                self.typed.clear();
                continue;
            }
            self.typed.push_back(c);
            if self.how[7] & 1 != 0 {
                let _ = self.show(&[c]);
            }
        }
        self.idle = false
    }
    /// Whether control-C was typed since it was asked for.
    fn stopped(&mut self) -> bool {
        if !self.raw()
            && let Some(r) = &self.real
            && let Ok(k) = r.try_recv()
        {
            self.type_(&k)
        }
        std::mem::take(&mut self.stop)
    }
    /// What a read gives now, None when it waits; the outer None when nothing will come.
    fn read(&mut self, n: usize) -> Option<Option<Vec<u8>>> {
        if let Some(r) = &self.real {
            // The time is in tenths of a second.
            let long = if self.raw() && self.how[8] == 0 { self.how[9] as u64 * 100 } else { 20 };
            if self.typed.is_empty() || !self.raw() {
                match r.recv_timeout(std::time::Duration::from_millis(long)) {
                    Ok(k) => self.type_(&k),
                    Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => return None,
                    _ => (),
                }
            }
        }
        // FUZIX counts tenths of a second from the last one that began, so a time of 1 can be
        // over at once, and it takes in one character every fiftieth of a second.
        let short = self.real.is_none() && self.raw() && self.how[8] == 0 && self.how[9] == 1;
        if short && std::mem::take(&mut self.late) {
            return Some(Some(vec![]));
        }
        let n = if short { n.min(1) } else { n };
        self.late = short && self.typed.len() > 1;
        let ready = if self.raw() { self.typed.len() } else { self.typed.iter().position(|c| *c == 10 || *c == 4).map_or(0, |k| k + 1) };
        if ready > 0 {
            self.idle = false;
            let v: Vec<u8> = self.typed.drain(..ready.min(n)).collect();
            return Some(Some(if v == [4] && !self.raw() { vec![] } else { v }));
        }
        let timed = self.raw() && self.how[8] == 0;
        if self.real.is_some() {
            return Some(if timed { Some(vec![]) } else { None });
        }
        if timed && !self.idle {
            self.idle = true;
            return Some(Some(vec![]));
        }
        self.shots.push(self.screen.clone());
        let k = self.keys.pop_front()?;
        self.type_(&k);
        Some(None)
    }
}
struct Handle {
    to: Open,
    read: bool,
    write: bool,
    append: bool,
}
pub struct World {
    /// What stands in /usr/lib/ku.
    pub lib: Option<PathBuf>,
    pub disk: Disk,
    /// The folder of `disk` that the program starts in, if it is not the top one.
    pub here: String,
    /// How many bytes the disk in memory can hold, if there is a limit.
    pub room: Option<usize>,
    /// What there is to read on the standard input.
    pub input: Vec<u8>,
    /// Take the standard input from here and show the output at once.
    pub live: bool,
    /// The standard output, and the error output.
    pub said: Vec<u8>,
    pub wrong: Vec<u8>,
    /// With one, input and output are there.
    pub tty: Option<Tty>,
    /// Programs may put fences into their memory, see `Fences`.
    pub fences: bool,
    /// What there is to read at 3, for a program that a debugger runs.
    pub guide: Vec<u8>,
    /// With one, there is a device from $FE80 to $FE8F: what was done to it, in order. What is
    /// read is how often it was used before.
    pub device: Option<Vec<Use>>,
    /// With a list, each program that takes the place of another is noted, for who measures them.
    pub turns: Option<Vec<Turn>>,
    /// How far down the stack went.
    pub low: u16,
}
/// A program that took the place of another: its name and arguments, the cycles so far, and the disk
/// in memory as it finds it.
pub struct Turn { pub name: String, pub args: Vec<String>, pub from: u64, pub disk: BTreeMap<String, Vec<u8>> }
/// An address of the device, a byte, and whether it was written.
pub type Use = (u16, u8, bool);
const DEVICE: std::ops::Range<u16> = 0xfe80..0xfe90;
/// Memory that nobody may touch, for programs that hand it out themselves: between two pieces
/// there is a gap, and who runs over the end of one is caught there. A program says so with
/// words that it writes to addresses that are no memory:
/// $FE00 an address, $FE02 a length, $FE04 1 for a fence or 0 to open it;
/// $FE06 the start of its pool, $FE08 where it keeps the end of its lower part, $FE0A the start of
/// the upper one, $FE0C how long the piece is that grows behind the lower one. What is
/// between is free: old fences there do not count, and but for 16 bytes nobody may write there,
/// or up to the address in $FE0E, where a piece ends that is lent for a short time.
#[derive(Clone)]
struct Fences {
    said: [u8; 16],
    at: Box<[bool; 65536]>,
}
impl Fences {
    fn word(&self, n: usize) -> u16 {
        (self.said[n] as u16) << 8 | self.said[n + 1] as u16
    }
    fn say(&mut self, n: usize, v: u8) {
        self.said[n] = v;
        if n == 5 {
            let a = self.word(0) as usize;
            let end = (a + self.word(2) as usize).min(65536);
            self.at[a..end].fill(v != 0)
        }
    }
    fn stops(&self, ram: &[u8; 65536], a: u16, write: bool) -> bool {
        let pool = self.word(6);
        if pool == 0 || a < pool {
            return self.at[a as usize];
        }
        let of = |n: usize| (ram[self.word(n) as usize] as usize) << 8 | ram[self.word(n) as usize + 1] as usize;
        let at = a as usize;
        if at >= of(10) { self.at[a as usize] } else { write && at >= of(8) + of(12) + 16 && a >= self.word(14) }
    }
}
/// What a program is doing.
struct Proc {
    id: u16,
    parent: u16,
    m: Mem,
    cpu: Cpu,
    open: Vec<Option<Shared>>,
    /// Where its variables end.
    end: u16,
    /// What it gave to _exit, and the signal that ended it.
    over: Option<u8>,
    signal: u8,
    /// It does not end by control-C.
    deaf: bool,
}
impl Default for World {
    fn default() -> World {
        World { lib: None, disk: Disk::Memory(BTreeMap::new()), room: None, here: String::new(), input: vec![], live: false, said: vec![], wrong: vec![], tty: None, guide: vec![], fences: false, device: None, turns: None, low: 0xffff }
    }
}
#[derive(Clone)]
struct Mem {
    ram: Box<[u8; 65536]>,
    bad: Option<(u16, bool)>,
    sp: u16,
    fences: Option<Box<Fences>>,
    device: Option<Vec<Use>>,
}
impl Mem {
    fn text(&self, a: u16) -> Result<String, u16> {
        let mut v = Vec::new();
        for n in 0..512 {
            let p = a.wrapping_add(n);
            if !(LOW..TOP).contains(&p) {
                return Err(EFAULT);
            }
            match self.ram[p as usize] {
                0 => return String::from_utf8(v).map_err(|_| ENOENT),
                c => v.push(c),
            }
        }
        Err(ENOENT)
    }
    /// The bytes a call may use, as FUZIX's valaddr cuts them.
    fn span(&self, a: u16, n: u16) -> Result<std::ops::Range<usize>, u16> {
        if !(LOW..TOP).contains(&a) { Err(EFAULT) } else { Ok(a as usize..(a as usize + n as usize).min(TOP as usize)) }
    }
    fn word(&self, a: u16) -> u16 {
        (self.ram[a as usize] as u16) << 8 | self.ram[a as usize + 1] as u16
    }
    fn put(&mut self, a: u16, v: u16) {
        self.ram[a as usize] = (v >> 8) as u8;
        self.ram[a as usize + 1] = v as u8
    }
}
impl Bus for Mem {
    fn read(&mut self, a: u16) -> u8 {
        if let Some(d) = &mut self.device
            && DEVICE.contains(&a)
        {
            d.push((a, d.len() as u8, false));
            return d.len() as u8 - 1;
        }
        if !(LOW..TOP).contains(&a) && a < GATE {
            self.bad.get_or_insert((a, false));
        }
        if let Some(f) = &self.fences
            && f.stops(&self.ram, a, false)
        {
            self.bad.get_or_insert((a, false));
        }
        self.ram[a as usize]
    }
    fn write(&mut self, a: u16, v: u8) {
        if let Some(d) = &mut self.device
            && DEVICE.contains(&a)
        {
            return d.push((a, v, true));
        }
        if let Some(f) = &mut self.fences {
            if (0xfe00..0xfe10).contains(&a) {
                return f.say(a as usize - 0xfe00, v);
            }
            if f.stops(&self.ram, a, true) {
                self.bad.get_or_insert((a, true));
            }
        }
        // The vector of swi3, which FUZIX leaves to programs.
        if !(LOW..TOP).contains(&a) && !(0xfff2..0xfff4).contains(&a) {
            self.bad.get_or_insert((a, true));
            return;
        }
        self.ram[a as usize] = v
    }
}
impl World {
    pub fn new(disk: Disk, input: &[u8]) -> World {
        World { disk, input: input.into(), ..World::default() }
    }
    /// The whole program with its arguments, or one function without any. `b` of the end is
    /// what the program gave to _exit, or the function returned.
    pub fn run(&mut self, i: &Image, f: Option<&str>, args: &[&str], max: u64) -> Result<End, String> {
        self.low = 0xffff;
        // Nobody clears what a program does not say it needs.
        let mut p = Proc { id: 1, parent: 0, m: Mem { ram: Box::new([0xa5; 65536]), bad: None, sp: 0, fences: self.fences.then(|| Box::new(Fences { said: [0; 16], at: Box::new([false; 65536]) })), device: self.device.clone() }, cpu: Cpu::default(), open: vec![], end: 0, over: None, signal: 0, deaf: false };
        p.open = [Open::In, Open::Out, Open::Err].map(|to| {
            let read = matches!(to, Open::In);
            Some(Rc::new(RefCell::new(Handle { to, read, write: !read, append: false })))
        }).into();
        if !self.guide.is_empty() {
            let b = Rc::new(RefCell::new(std::mem::take(&mut self.guide)));
            p.open.push(Some(Rc::new(RefCell::new(Handle { to: Open::Pipe(b), read: true, write: false, append: false }))))
        }
        let (m, cpu) = (&mut p.m, &mut p.cpu);
        (cpu.a, cpu.b, cpu.x, cpu.y, cpu.u) = (0x5a, 0x5a, 0x5a5a, 0x5a5a, 0x5a5a);
        cpu.cc = 0;
        let at = i.org as usize;
        m.ram[at..at + i.code.len()].copy_from_slice(&i.code);
        match f {
            None => load(&mut p, &i.code, args)?,
            Some(f) => {
                m.ram[i.bss.0 as usize..i.bss.0 as usize + i.bss.1 as usize].fill(0);
                cpu.s = TOP - 2;
                m.put(cpu.s, BACK);
                cpu.pc = *i.syms.get(f).ok_or(format!("no function {f}"))?
            }
        }
        p.m.put(0xfffa, GATE);
        p.m.ram[GATE as usize] = 0x3b;
        let mut all = vec![p];
        let mut spent = 0;
        // Whose turn it is, and how many could do nothing since somebody did something.
        let (mut at, mut stuck) = (0, 0);
        loop {
            let before = all[at].cpu.cycles;
            let more = self.turn(&mut all, at, f, max.saturating_sub(spent))?;
            spent += all[at].cpu.cycles - before;
            if self.tty.as_mut().is_some_and(|t| t.stopped()) {
                for p in all.iter_mut().filter(|p| !p.deaf && p.over.is_none()) {
                    (p.over, p.signal) = (Some(0), 2);
                    p.open.clear()
                }
            }
            if let Some(b) = all[0].over {
                self.device = all[0].m.device.take();
                return Ok(End { said: std::mem::take(&mut self.said), cycles: spent, b, halted: f.is_some() && all[0].cpu.pc == GATE });
            }
            stuck = if more { 0 } else { stuck + 1 };
            if stuck > all.len() * 2 + 2 && self.tty.as_ref().is_none_or(|t| t.real.is_none()) {
                return Err("every program waits for another one".into());
            }
            loop {
                at = (at + 1) % all.len();
                if all[at].over.is_none() {
                    break;
                }
            }
        }
    }
    /// One program until it waits, ends, or gives somebody something; false when it did
    /// nothing at all.
    fn turn(&mut self, all: &mut Vec<Proc>, at: usize, f: Option<&str>, max: u64) -> Result<bool, String> {
        let first = all[at].cpu.cycles;
        loop {
            if all[at].cpu.pc == GATE {
                // swi has put CC, A, B, DP, X, Y, U, PC on the stack; the return address of
                // the routine around it comes next, then the other values.
                let p = &mut all[at];
                let s = p.cpu.s;
                let (call, x) = (p.m.word(s + 1) as u8, p.m.word(s + 4));
                let more = [p.m.word(s + 14), p.m.word((s + 16).min(TOP)), p.m.word((s + 18).min(TOP))];
                p.m.sp = s;
                let mut give = false;
                let answer = match call {
                    0 => {
                        p.over = Some(x as u8);
                        p.open.clear();
                        let id = p.id;
                        // Its children have nobody to tell any more.
                        all.iter_mut().filter(|c| c.parent == id).for_each(|c| c.parent = 0);
                        return Ok(true);
                    }
                    23 => match self.exec(x, more[0], p)? {
                        Ok(()) => continue,
                        Err(e) => Err(e),
                    },
                    32 if x != 0 => Err(EINVAL),
                    32 => {
                        let id = all.iter().map(|p| p.id).max().unwrap() + 1;
                        let p = &all[at];
                        let mut c = Proc { id, parent: p.id, m: p.m.clone(), cpu: p.cpu.clone(), open: p.open.clone(), end: p.end, over: None, signal: 0, deaf: p.deaf };
                        c.m.put(s + 1, 0);
                        c.m.put(s + 4, 0);
                        step(&mut c)?;
                        all.push(c);
                        give = true;
                        Ok(id)
                    }
                    35 if x == 2 => {
                        let was = p.deaf;
                        p.deaf = more[0] == 1;
                        Ok(was as u16)
                    }
                    55 => {
                        let id = p.id;
                        let mine = |c: &Proc| c.parent == id && (x == 0xffff || c.id == x);
                        match all.iter().position(|c| mine(c) && c.over.is_some()) {
                            Some(k) => {
                                let c = &mut all[k];
                                c.parent = 0;
                                let (gone, b, sig) = (c.id, c.over.unwrap(), c.signal);
                                if more[0] != 0 {
                                    all[at].m.put(more[0], (b as u16) << 8 | sig as u16)
                                }
                                Ok(gone)
                            }
                            None if all.iter().any(mine) => return Ok(all[at].cpu.cycles != first),
                            None => Err(ECHILD),
                        }
                    }
                    _ => {
                        match self.call(call, x, more, p)? {
                            Some(a) => {
                                give = call == 8;
                                a
                            }
                            None => return Ok(all[at].cpu.cycles != first),
                        }
                    }
                };
                // On a mistake X is -1.
                let (d, x) = match answer {
                    Ok(v) => (0, v),
                    Err(e) => (e, 0xffff),
                };
                let p = &mut all[at];
                p.m.put(s + 1, d);
                p.m.put(s + 4, x);
                if give && all.len() > 1 {
                    step(&mut all[at])?;
                    return Ok(true);
                }
            }
            let p = &mut all[at];
            if p.cpu.pc == BACK && f.is_some() {
                p.over = Some(p.cpu.b);
                return Ok(true);
            }
            // An interrupt may come at any time and use the stack: nothing below it lasts.
            if (LOW + 12..TOP).contains(&p.cpu.s) {
                p.m.ram[p.cpu.s as usize - 12..p.cpu.s as usize].fill(0xee)
            }
            self.low = self.low.min(p.cpu.s);
            // Programs look whether there is enough: see stack.rs.
            if p.cpu.s < p.end.saturating_add(12) {
                return Err(format!("the stack has run into what is below it, pc ${:04x}, s ${:04x}", p.cpu.pc, p.cpu.s));
            }
            step(p)?;
            // Somebody may type control-C.
            if p.cpu.cycles - first > 1_000_000 && self.tty.as_ref().is_some_and(|t| t.real.is_some()) {
                return Ok(true);
            }
            if p.cpu.cycles - first > max {
                return Err(format!("no end after {max} cycles, pc ${:04x}", p.cpu.pc));
            }
        }
    }
    /// Another program in the place of this one; its open files stay open.
    fn exec(&mut self, name: u16, argv: u16, p: &mut Proc) -> Result<Result<(), u16>, String> {
        let (m, cpu) = (&mut p.m, &mut p.cpu);
        let get = |m: &Mem| {
            let mut v = vec![];
            // The system counts bytes, not names: see below.
            for n in 0..=494 {
                match m.word(argv.wrapping_add(n * 2)) {
                    0 => return Ok(v),
                    a => v.push(m.text(a)?),
                }
            }
            Err(EFAULT)
        };
        let (name, args) = match (m.text(name), get(m)) { (Ok(n), Ok(v)) => (n, v), (Err(e), _) | (_, Err(e)) => return Ok(Err(e)) };
        // The system keeps them in one block for a moment.
        if args.iter().map(|a| a.len() + 1).sum::<usize>() > 494 {
            return Ok(Err(E2BIG));
        }
        let code = match &self.disk {
            Disk::Memory(d) => d.get(&flat(&name)).cloned().ok_or(ENOENT),
            Disk::Folder(d) => Self::real(&self.lib, d, &self.here, &name).and_then(|p| std::fs::read(p).map_err(|e| kind(&e))),
        };
        let code = match code { Ok(c) => c, Err(e) => return Ok(Err(e)) };
        if let (Some(t), Disk::Memory(d)) = (&mut self.turns, &self.disk) { t.push(Turn { name: name.clone(), args: args.clone(), from: cpu.cycles, disk: d.clone() }) }
        m.ram.fill(0xa5);
        (m.ram[0xfffa], m.ram[0xfffb], m.ram[GATE as usize]) = ((GATE >> 8) as u8, GATE as u8, 0x3b);
        (cpu.a, cpu.b, cpu.x, cpu.y, cpu.u) = (0x5a, 0x5a, 0x5a5a, 0x5a5a, 0x5a5a);
        load(p, &code, &args.iter().map(|a| a.as_str()).collect::<Vec<_>>()).map_err(|e| format!("{name}: {e}")).map(Ok)
    }
    /// A call's answer; the outer mistake is a call that is not imitated here.
    /// None while the program has to wait.
    fn call(&mut self, n: u8, a: u16, v: [u16; 3], p: &mut Proc) -> Result<Option<Result<u16, u16>>, String> {
        let m = &mut p.m;
        Ok(Some(match n {
            1 => m.text(a).and_then(|t| self.start(&t, v[0], &mut p.open)),
            2 => match p.open.get_mut(a as usize).and_then(|h| h.take()) { Some(_) => Ok(0), None => Err(EBADF) },
            3 => m.text(a).and_then(|t| Ok((t, m.text(v[0])?))).and_then(|(a, b)| self.rename(&a, &b)),
            6 => m.text(a).and_then(|t| self.remove(&t)),
            7 | 8 => match if n == 7 { self.read(a, v[0], v[1], m, &p.open)? } else { self.write(a, v[0], v[1], m, &p.open) } {
                Err(WAIT) => return Ok(None),
                r => r,
            },
            9 => self.seek(a, v[0], v[1], m, &p.open),
            // Who may do what is not imitated: only whether the file is there.
            13 => m.text(a).and_then(|n| match &self.disk {
                Disk::Memory(d) => d.contains_key(&flat(&n)).then_some(0).ok_or(ENOENT),
                Disk::Folder(d) => Self::real(&self.lib, d, &self.here, &n).and_then(|p| p.metadata().map(|_| 0).map_err(|e| kind(&e))),
            }),
            // What it is, how many bytes it has, and nothing else.
            15 => m.text(a).and_then(|t| self.what(&t)).and_then(|(mode, size)| {
                m.span(v[0], 34)?;
                for i in 0..17 {
                    m.put(v[0] + i * 2, match i { 2 => mode, 3 => 1, 7 => (size >> 16) as u16, 8 => size as u16, _ => 0 })
                }
                Ok(0)
            }),
            17 | 36 => match p.open.get(a as usize).cloned().flatten() {
                None => Err(EBADF),
                Some(h) => {
                    let to = if n == 36 { v[0] as usize } else { p.open.iter().position(|h| h.is_none()).unwrap_or(p.open.len()) };
                    if to > 15 { Err(EMFILE) } else {
                        p.open.resize(p.open.len().max(to + 1), None);
                        p.open[to] = Some(h);
                        Ok(to as u16)
                    }
                }
            },
            18 => Ok(1),
            51 => match &self.disk {
                // A folder is there as soon as it has a file.
                Disk::Memory(_) => Ok(0),
                Disk::Folder(d) => m.text(a).and_then(|n| Self::real(&self.lib, d, &self.here, &n)).and_then(|p| std::fs::create_dir(p).map(|_| 0).map_err(|e| kind(&e))),
            },
            29 => self.ioctl(a, v[0], v[1], m, &p.open),
            40 => {
                let b = Rc::new(RefCell::new(vec![]));
                for k in [0, 1] {
                    let h = Handle { to: Open::Pipe(b.clone()), read: k == 0, write: k == 1, append: false };
                    let to = p.open.iter().position(|h| h.is_none()).unwrap_or(p.open.len());
                    p.open.resize(p.open.len().max(to + 1), None);
                    p.open[to] = Some(Rc::new(RefCell::new(h)));
                    m.put(a + k * 2, to as u16)
                }
                Ok(0)
            }
            // brk and sbrk: up to 512 bytes below the stack.
            30 | 31 => {
                let (was, to) = (p.end, if n == 31 { p.end.wrapping_add(a) } else { a });
                if to < LOW { Err(EINVAL) } else if to as u32 + 512 > m.sp as u32 { Err(ENOMEM) } else {
                    if to > was { m.ram[was as usize..to as usize].fill(0) }
                    p.end = to;
                    Ok(if n == 31 { was } else { 0 })
                }
            }
            // times, as if this were a 6809 at 2 MHz: what the program used in ticks of 1/50 s,
            // three that are 0 here, and the clock, which has tenths of a second.
            42 => {
                let t = |cycles: u64| ((p.cpu.cycles / cycles) as u32).to_be_bytes();
                let mut all = [0; 20];
                all[..4].copy_from_slice(&t(40_000));
                all[16..].copy_from_slice(&t(200_000));
                m.span(a, 20).map(|r| {
                    m.ram[r].copy_from_slice(&all);
                    0
                })
            }
            // Only kur knows it: where swi3 goes.
            243 => Err(ENOSYS),
            _ => return Err(format!("call {n} of FUZIX is not imitated here; the program may still be right")),
        }))
    }
    /// The mode and the size of a file or a folder.
    fn what(&self, name: &str) -> Result<(u16, u32), u16> {
        let (folder, size) = match &self.disk {
            Disk::Memory(d) => {
                let n = flat(name);
                let within = if n.is_empty() { n.clone() } else { format!("{n}/") };
                match d.get(&n) {
                    Some(f) => (false, f.len()),
                    None if n.is_empty() || d.keys().any(|k| k.starts_with(&within)) => (true, 0),
                    None => return Err(ENOENT),
                }
            }
            Disk::Folder(d) => {
                let i = Self::real(&self.lib, d, &self.here, name).and_then(|p| p.metadata().map_err(|e| kind(&e)))?;
                (i.is_dir(), i.len() as usize)
            }
        };
        Ok((if folder { 0x41ed } else { 0x81ed }, size as u32))
    }
    /// A path inside the folder, or none. Names start at `here` in it.
    fn real(lib: &Option<PathBuf>, root: &Path, here: &str, name: &str) -> Result<PathBuf, u16> {
        let below;
        let (root, name) = match (lib, name.strip_prefix("/usr/lib/ku/")) {
            (Some(l), Some(n)) => (&**l, n),
            _ if here.is_empty() || name.starts_with('/') => (root, name),
            _ => {
                below = format!("{here}/{name}");
                (root, &below[..])
            }
        };
        let p = Path::new(name);
        if !p.components().all(|c| matches!(c, Component::Normal(_) | Component::CurDir | Component::ParentDir)) {
            return Err(EACCES);
        }
        let root = root.canonicalize().map_err(|_| EIO)?;
        let full = root.join(p);
        // Links must not lead out either.
        let near = if full.symlink_metadata().is_ok() { full.canonicalize() } else { full.parent().unwrap_or(&root).canonicalize() }.map_err(|_| ENOENT)?;
        if near.starts_with(&root) { Ok(full) } else { Err(EACCES) }
    }
    fn start(&mut self, name: &str, how: u16, open: &mut Vec<Option<Shared>>) -> Result<u16, u16> {
        let (read, write) = match how & 3 { 0 => (true, false), 1 => (false, true), 2 => (true, true), _ => return Err(EINVAL) };
        let (append, create, new, empty) = (how & 4 != 0, how & 256 != 0, how & 512 != 0, how & 1024 != 0);
        let slot = match open.iter().position(|h| h.is_none()) {
            Some(n) => n,
            None if open.len() < 16 => {
                open.push(None);
                open.len() - 1
            }
            None => return Err(EMFILE),
        };
        if name.is_empty() {
            return Err(ENOENT);
        }
        let list = |names: Vec<String>| {
            let mut v = vec![];
            for (n, t) in [".".to_string(), "..".into()].into_iter().chain(names).enumerate() {
                v.extend((n as u16 + 1).to_be_bytes());
                v.extend(t.bytes().chain(std::iter::repeat(0)).take(30))
            }
            Open::List(v, 0)
        };
        let to = match &mut self.disk {
            Disk::Memory(files) => {
                // Something in a file, as if it were a folder.
                let folder = name.ends_with("/.");
                let name = flat(name);
                if folder && files.contains_key(&name) {
                    return Err(ENOTDIR);
                }
                let within = if name.is_empty() { name.clone() } else { format!("{name}/") };
                if !write && files.keys().any(|n| n.starts_with(&within)) {
                    let all: std::collections::BTreeSet<String> = files.keys().filter_map(|n| n.strip_prefix(&within)).map(|n| n.split('/').next().unwrap().to_string()).collect();
                    let to = list(all.into_iter().collect());
                    open[slot] = Some(Rc::new(RefCell::new(Handle { to, read, write, append })));
                    return Ok(slot as u16);
                }
                match files.get_mut(&name) {
                    Some(_) if create && new => return Err(EEXIST),
                    Some(f) => if empty { f.clear() },
                    None if create => {
                        files.insert(name.clone(), vec![]);
                    }
                    None => return Err(ENOENT),
                }
                Open::Mem { name, at: Rc::new(Cell::new(0)) }
            }
            Disk::Folder(d) => {
                let p = Self::real(&self.lib, d, &self.here, name)?;
                if p.is_dir() {
                    if write {
                        return Err(EISDIR);
                    }
                    let mut v: Vec<String> = std::fs::read_dir(&p).map_err(|e| kind(&e))?.filter_map(|e| e.ok()?.file_name().into_string().ok()).filter(|n| n.len() < 31).collect();
                    v.sort();
                    open[slot] = Some(Rc::new(RefCell::new(Handle { to: list(v), read, write, append })));
                    return Ok(slot as u16);
                }
                let there = p.exists();
                if there && create && new {
                    return Err(EEXIST);
                }
                if !there && !create {
                    return Err(ENOENT);
                }
                Open::Real(std::fs::OpenOptions::new().read(read || !write).write(write || create || empty).create(create).truncate(empty).open(&p).map_err(|e| kind(&e))?)
            }
        };
        open[slot] = Some(Rc::new(RefCell::new(Handle { to, read, write, append })));
        Ok(slot as u16)
    }
    fn remove(&mut self, name: &str) -> Result<u16, u16> {
        match &mut self.disk {
            Disk::Memory(f) => f.remove(&flat(name)).map(|_| 0).ok_or(ENOENT),
            Disk::Folder(d) => std::fs::remove_file(Self::real(&self.lib, d, &self.here, name)?).map(|_| 0).map_err(|e| kind(&e)),
        }
    }
    fn rename(&mut self, from: &str, to: &str) -> Result<u16, u16> {
        match &mut self.disk {
            Disk::Memory(f) => {
                let v = f.remove(&flat(from)).ok_or(ENOENT)?;
                f.insert(flat(to), v);
                Ok(0)
            }
            Disk::Folder(d) => std::fs::rename(Self::real(&self.lib, d, &self.here, from)?, Self::real(&self.lib, d, &self.here, to)?).map(|_| 0).map_err(|e| kind(&e)),
        }
    }
    /// Only what a terminal answers.
    fn ioctl(&mut self, fd: u16, what: u16, p: u16, m: &mut Mem, open: &[Option<Shared>]) -> Result<u16, u16> {
        let h = open.get(fd as usize).and_then(|h| h.as_ref()).ok_or(EBADF)?.borrow();
        let Some(t) = self.tty.as_mut().filter(|_| matches!(h.to, Open::In | Open::Out | Open::Err)) else { return Err(ENOTTY) };
        match what {
            1 => {
                let r = m.span(p, 20)?;
                m.ram[r].copy_from_slice(&t.how)
            }
            2..=4 => t.how.copy_from_slice(&m.ram[m.span(p, 20)?]),
            // The size of the window.
            10 => {
                m.put(p, crate::screen::ROWS as u16);
                m.put(p + 2, crate::screen::COLS as u16)
            }
            _ => return Err(EINVAL),
        }
        Ok(0)
    }
    /// The outer mistake: the terminal has nothing more, and the program waits for it.
    fn read(&mut self, fd: u16, p: u16, n: u16, m: &mut Mem, open: &[Option<Shared>]) -> Result<Result<u16, u16>, String> {
        let is = |h: &Shared| matches!(h.borrow().to, Open::In) && h.borrow().read;
        if n > 0
            && let Some(t) = &mut self.tty
            && open.get(fd as usize).and_then(|h| h.as_ref()).is_some_and(is)
        {
            let r = match m.span(p, n) { Ok(r) => r, Err(e) => return Ok(Err(e)) };
            return match t.read(r.len()) {
                None => Err(LAST_KEY.into()),
                Some(None) => Ok(Err(WAIT)),
                Some(Some(v)) => {
                    m.ram[r][..v.len()].copy_from_slice(&v);
                    Ok(Ok(v.len() as u16))
                }
            };
        }
        Ok(self.read_file(fd, p, n, m, open))
    }
    fn read_file(&mut self, fd: u16, p: u16, n: u16, m: &mut Mem, open: &[Option<Shared>]) -> Result<u16, u16> {
        if n == 0 {
            return Ok(0);
        }
        if n > 0x7fff {
            return Err(EINVAL);
        }
        let r = m.span(p, n)?;
        let mut h = open.get(fd as usize).and_then(|h| h.as_ref()).ok_or(EBADF)?.borrow_mut();
        let h = Some(&mut *h).filter(|h| h.read).ok_or(EBADF)?;
        let to = &mut m.ram[r];
        let got = match &mut h.to {
            Open::In if self.live => std::io::stdin().read(to).map_err(|_| EIO)?,
            // A terminal gives a line at a time.
            Open::In => {
                let k = self.input.iter().position(|c| *c == b'\n').map_or(self.input.len(), |k| k + 1).min(to.len());
                to[..k].copy_from_slice(&self.input[..k]);
                self.input.drain(..k);
                k
            }
            Open::Mem { name, at } => {
                // A file that was removed while open is gone here; FUZIX would keep it.
                let Disk::Memory(f) = &self.disk else { unreachable!() };
                let f = f.get(name).map_or(&[][..], |f| &f[..]);
                let from = &f[at.get().min(f.len())..];
                let k = from.len().min(to.len());
                to[..k].copy_from_slice(&from[..k]);
                at.set(at.get() + k);
                k
            }
            Open::Real(f) => f.read(to).map_err(|_| EIO)?,
            Open::List(v, at) => {
                let k = (v.len() - *at).min(to.len());
                to[..k].copy_from_slice(&v[*at..*at + k]);
                *at += k;
                k
            }
            Open::Pipe(b) => {
                let k = b.borrow().len().min(to.len());
                // The other end counts as one as long as somebody can write there.
                if k == 0 && Rc::strong_count(b) > 1 {
                    return Err(WAIT);
                }
                b.borrow_mut().drain(..k).enumerate().for_each(|(i, c)| to[i] = c);
                k
            }
            _ => return Err(EBADF),
        };
        Ok(got as u16)
    }
    fn write(&mut self, fd: u16, p: u16, n: u16, m: &mut Mem, open: &[Option<Shared>]) -> Result<u16, u16> {
        if n == 0 {
            return Ok(0);
        }
        if n > 0x7fff {
            return Err(EINVAL);
        }
        let from = &m.ram[m.span(p, n)?];
        let mut h = open.get(fd as usize).and_then(|h| h.as_ref()).ok_or(EBADF)?.borrow_mut();
        let h = Some(&mut *h).filter(|h| h.write).ok_or(EBADF)?;
        if let Some(t) = &mut self.tty
            && matches!(h.to, Open::Out | Open::Err)
        {
            t.show(from)?;
            return Ok(from.len() as u16);
        }
        match &mut h.to {
            Open::Pipe(b) => {
                if Rc::strong_count(b) < 2 {
                    return Err(EPIPE);
                }
                let k = (PIPE - b.borrow().len()).min(from.len());
                if k == 0 {
                    return Err(WAIT);
                }
                b.borrow_mut().extend(&from[..k]);
                return Ok(k as u16);
            }
            Open::Out => {
                self.said.extend(from);
                if self.live {
                    let mut o = std::io::stdout();
                    o.write_all(from).and_then(|_| o.flush()).map_err(|_| EIO)?
                }
            }
            Open::Err => {
                self.wrong.extend(from);
                if self.live { std::io::stderr().write_all(from).map_err(|_| EIO)? } else { self.said.extend(from) }
            }
            Open::Mem { name, at } => {
                let Disk::Memory(f) = &mut self.disk else { unreachable!() };
                let used: usize = f.values().map(|v| v.len()).sum();
                let f = f.entry(name.clone()).or_default();
                if h.append {
                    at.set(f.len())
                }
                // What fits, and nothing when it is full.
                let free = self.room.map_or(usize::MAX, |r| r.saturating_sub(used) + f.len().saturating_sub(at.get()));
                let from = &from[..from.len().min(free)];
                if from.is_empty() {
                    return Err(ENOSPC);
                }
                if f.len() < at.get() + from.len() {
                    f.resize(at.get() + from.len(), 0)
                }
                f[at.get()..at.get() + from.len()].copy_from_slice(from);
                at.set(at.get() + from.len());
                return Ok(from.len() as u16);
            }
            Open::Real(f) => {
                if h.append {
                    f.seek(SeekFrom::End(0)).map_err(|_| EIO)?;
                }
                f.write_all(from).map_err(|_| EIO)?
            }
            Open::In | Open::List(..) => return Err(EBADF),
        }
        Ok(from.len() as u16)
    }
    /// The offset is read from memory, and the new place written there.
    fn seek(&mut self, fd: u16, p: u16, from: u16, m: &mut Mem, open: &[Option<Shared>]) -> Result<u16, u16> {
        m.span(p, 4)?;
        let by = ((m.word(p) as i32) << 16 | m.word(p + 2) as i32) as i64;
        let mut h = open.get(fd as usize).and_then(|h| h.as_ref()).ok_or(EBADF)?.borrow_mut();
        let now = match &mut h.to {
            Open::Mem { name, at } => {
                let Disk::Memory(f) = &self.disk else { unreachable!() };
                let to = by + match from { 0 => 0, 1 => at.get() as i64, 2 => f.get(name).map_or(0, |f| f.len() as i64), _ => return Err(EINVAL) };
                if to < 0 {
                    return Err(EINVAL);
                }
                at.set(to as usize);
                to
            }
            Open::Real(f) => {
                let to = match from { 0 if by >= 0 => SeekFrom::Start(by as u64), 1 => SeekFrom::Current(by), 2 => SeekFrom::End(by), _ => return Err(EINVAL) };
                f.seek(to).map_err(|_| EINVAL)? as i64
            }
            _ => 0,
        };
        m.put(p, (now >> 16) as u16);
        m.put(p + 2, now as u16);
        Ok(0)
    }
}
fn kind(e: &std::io::Error) -> u16 {
    match e.kind() {
        std::io::ErrorKind::NotFound => ENOENT,
        std::io::ErrorKind::AlreadyExists => EEXIST,
        std::io::ErrorKind::PermissionDenied => EACCES,
        _ => EIO,
    }
}
/// A path without "." and "..".
fn flat(p: &str) -> String {
    let mut v: Vec<&str> = vec![];
    for c in p.split('/') {
        match c {
            "" | "." => {}
            ".." if v.last().is_some_and(|l| *l != "..") => drop(v.pop()),
            c => v.push(c),
        }
    }
    v.join("/")
}
/// Puts a program in the memory as execve does.
fn load(p: &mut Proc, code: &[u8], args: &[&str]) -> Result<(), String> {
    // Another program knows nothing of the fences of the one before.
    if let Some(f) = &mut p.m.fences {
        **f = Fences { said: [0; 16], at: Box::new([false; 65536]) }
    }
    if code.len() < 64 {
        return Err("FUZIX would not take this for a 6809 program".into());
    }
    let (m, cpu) = (&mut p.m, &mut p.cpu);
    let h = |n: usize| (code[n] as u16) << 8 | code[n + 1] as u16;
    let (text, data, bss) = (h(6), h(8), h(10));
    let (size, org) = (text as u32 + data as u32, (code[4] as u16) << 8);
    if h(0) != 0x80a8 || code[2] != 4 || code[3] != 0 {
        return Err("FUZIX would not take this for a 6809 program".into());
    }
    if size as usize != code.len() {
        return Err("the header does not fit the file".into());
    }
    if org < LOW || size + bss as u32 + 1024 > (TOP - org) as u32 {
        return Err("FUZIX would say there is not enough memory".into());
    }
    let at = org as usize;
    m.ram[at..at + code.len()].copy_from_slice(code);
    // Its own things take the place of the header.
    m.ram[at..at + 16].fill(0x3f);
    let b = at + size as usize;
    m.ram[b..b + bss as usize].fill(0);
    p.end = (b + bss as usize) as u16;
    stack(m, cpu, args);
    cpu.pc = org + code[12] as u16;
    Ok(())
}
/// Texts at the top, then the places of the environment and of the arguments, then argv
/// and argc: what execve leaves.
fn stack(m: &mut Mem, cpu: &mut Cpu, args: &[&str]) {
    // Folders have longer names on a real disk than in the tests, and all arguments are on
    // the stack: what works here must work there.
    let mut p = TOP - 2 - 160;
    let mut lists = [vec![], vec![]];
    for (l, texts) in lists.iter_mut().zip([args, &["TERM=vt100"]]) {
        for t in texts.iter().rev() {
            p -= t.len() as u16 + 1;
            m.ram[p as usize..p as usize + t.len()].copy_from_slice(t.as_bytes());
            m.ram[p as usize + t.len()] = 0;
            l.insert(0, p)
        }
    }
    let mut at = [0; 2];
    for (n, l) in lists.iter().enumerate() {
        p -= 2;
        m.put(p, 0);
        for a in l.iter().rev() {
            p -= 2;
            m.put(p, *a)
        }
        at[n] = p
    }
    m.put(p - 2, at[0]);
    m.put(p - 4, args.len() as u16);
    cpu.s = p - 4
}
/// One instruction.
fn step(p: &mut Proc) -> Result<(), String> {
    let pc = p.cpu.pc;
    p.cpu.step(&mut p.m).map_err(|e| e.to_string())?;
    match p.m.bad.take() {
        Some((a, w)) => Err(format!("the instruction at ${pc:04x} {} ${a:04x}, which is not the program's memory", if w { "writes" } else { "reads" })),
        None => Ok(()),
    }
}
