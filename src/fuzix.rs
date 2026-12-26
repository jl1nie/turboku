//! Try FUZIX programs without FUZIX: a 6809 with 64 KB, and its system calls answered here.
//!
//! What a program sees follows FUZIX's own sources: the header and the memory a program
//! gets (syscall_exec16.c), the stack it starts with, `swi` and where the values are
//! (lowlevel-6809.s, kernel09), the numbers of calls and errors (syscall_name.h, kernel.h).
//! What the bare 6809 would let pass and FUZIX would not is a mistake here: writing
//! outside $0100-$dfff, or relying on what memory held before.
use crate::link::Image;
use crate::run::End;
use rs6809::{Bus, Cpu};
use std::collections::BTreeMap;
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::{Component, Path, PathBuf};

const LOW: u16 = 0x0100;
const TOP: u16 = 0xe000;
/// Where `swi` goes: an RTI, reached after the call is answered.
const GATE: u16 = 0xff00;
/// Where a single function returns to.
const BACK: u16 = 0xff10;

pub mod errno {
    pub const ENOENT: u16 = 2;
    pub const EBADF: u16 = 9;
    pub const EACCES: u16 = 13;
    pub const ENOMEM: u16 = 12;
    pub const EFAULT: u16 = 14;
    pub const EEXIST: u16 = 17;
    pub const EISDIR: u16 = 21;
    pub const EINVAL: u16 = 22;
    pub const EMFILE: u16 = 24;
    pub const EIO: u16 = 5;
}
use errno::*;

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
    Mem { name: String, at: usize },
    Real(std::fs::File),
}
struct Handle {
    to: Open,
    read: bool,
    write: bool,
    append: bool,
}
pub struct World {
    pub disk: Disk,
    /// What there is to read on the standard input.
    pub input: Vec<u8>,
    /// Take the standard input from here and show the output at once.
    pub live: bool,
    /// The standard output, and the error output.
    pub said: Vec<u8>,
    pub wrong: Vec<u8>,
    open: Vec<Option<Handle>>,
    /// Where the program's variables end.
    end: u16,
}
impl Default for World {
    fn default() -> World {
        World { disk: Disk::Memory(BTreeMap::new()), input: vec![], live: false, said: vec![], wrong: vec![], open: vec![], end: 0 }
    }
}
struct Mem {
    ram: Box<[u8; 65536]>,
    bad: Option<(u16, bool)>,
    sp: u16,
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
        if !(LOW..TOP).contains(&a) && a < GATE {
            self.bad.get_or_insert((a, false));
        }
        self.ram[a as usize]
    }
    fn write(&mut self, a: u16, v: u8) {
        if !(LOW..TOP).contains(&a) {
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
        // Nobody clears what a program does not say it needs.
        let mut m = Mem { ram: Box::new([0xa5; 65536]), bad: None, sp: 0 };
        self.open = [Open::In, Open::Out, Open::Err].map(|to| {
            let read = matches!(to, Open::In);
            Some(Handle { to, read, write: !read, append: false })
        }).into();
        let mut cpu = Cpu::default();
        (cpu.a, cpu.b, cpu.x, cpu.y, cpu.u) = (0x5a, 0x5a, 0x5a5a, 0x5a5a, 0x5a5a);
        cpu.cc = 0;
        let at = i.org as usize;
        m.ram[at..at + i.code.len()].copy_from_slice(&i.code);
        match f {
            None => self.load(&mut m, &mut cpu, &i.code, args)?,
            Some(f) => {
                m.ram[i.bss.0 as usize..i.bss.0 as usize + i.bss.1 as usize].fill(0);
                cpu.s = TOP - 2;
                m.put(cpu.s, BACK);
                cpu.pc = *i.syms.get(f).ok_or(format!("no function {f}"))?
            }
        }
        m.put(0xfffa, GATE);
        m.ram[GATE as usize] = 0x3b;
        let done = |w: &mut World, cpu: &Cpu, b: u8, halted: bool| Ok(End { said: std::mem::take(&mut w.said), cycles: cpu.cycles, b, halted });
        loop {
            if cpu.pc == GATE {
                // swi has put CC, A, B, DP, X, Y, U, PC on the stack; the return address of
                // the routine around it comes next, then the other values.
                let s = cpu.s;
                let (call, x) = (m.word(s + 1), m.word(s + 4));
                let more = [m.word(s + 14), m.word((s + 16).min(TOP)), m.word((s + 18).min(TOP))];
                if call as u8 == 0 {
                    return done(self, &cpu, x as u8, f.is_some());
                }
                let answer = if call as u8 == 23 {
                    match self.exec(x, more[0], &mut m, &mut cpu)? {
                        Ok(()) => continue,
                        Err(e) => Err(e),
                    }
                } else {
                    m.sp = cpu.s;
                    self.call(call as u8, x, more, &mut m)?
                };
                // On a mistake X is -1.
                let (d, x) = match answer {
                    Ok(v) => (0, v),
                    Err(e) => (e, 0xffff),
                };
                m.put(s + 1, d);
                m.put(s + 4, x)
            }
            if cpu.pc == BACK && f.is_some() {
                return done(self, &cpu, cpu.b, false);
            }
            // An interrupt may come at any time and use the stack: nothing below it lasts.
            if (LOW + 12..TOP).contains(&cpu.s) {
                m.ram[cpu.s as usize - 12..cpu.s as usize].fill(0xee)
            }
            let pc = cpu.pc;
            cpu.step(&mut m).map_err(|e| e.to_string())?;
            if let Some((a, w)) = m.bad.take() {
                return Err(format!("the instruction at ${pc:04x} {} ${a:04x}, which is not the program's memory", if w { "writes" } else { "reads" }));
            }
            if cpu.cycles > max {
                return Err(format!("no end after {max} cycles, pc ${pc:04x}"));
            }
        }
    }
    /// Puts a program in the memory as execve does.
    fn load(&mut self, m: &mut Mem, cpu: &mut Cpu, code: &[u8], args: &[&str]) -> Result<(), String> {
        if code.len() < 64 {
            return Err("FUZIX would not take this for a 6809 program".into());
        }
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
        self.end = (b + bss as usize) as u16;
        self.stack(m, cpu, args);
        cpu.pc = org + code[12] as u16;
        Ok(())
    }
    /// Another program in the place of this one; its open files stay open.
    fn exec(&mut self, name: u16, argv: u16, m: &mut Mem, cpu: &mut Cpu) -> Result<Result<(), u16>, String> {
        let get = |m: &Mem| {
            let mut v = vec![];
            for n in 0..64 {
                match m.word(argv.wrapping_add(n * 2)) {
                    0 => return Ok(v),
                    a => v.push(m.text(a)?),
                }
            }
            Err(EFAULT)
        };
        let (name, args) = match (m.text(name), get(m)) { (Ok(n), Ok(v)) => (n, v), (Err(e), _) | (_, Err(e)) => return Ok(Err(e)) };
        let code = match &self.disk {
            Disk::Memory(d) => d.get(&name).cloned().ok_or(ENOENT),
            Disk::Folder(d) => Self::real(d, &name).and_then(|p| std::fs::read(p).map_err(|e| kind(&e))),
        };
        let code = match code { Ok(c) => c, Err(e) => return Ok(Err(e)) };
        m.ram.fill(0xa5);
        (m.ram[0xfffa], m.ram[0xfffb], m.ram[GATE as usize]) = ((GATE >> 8) as u8, GATE as u8, 0x3b);
        (cpu.a, cpu.b, cpu.x, cpu.y, cpu.u) = (0x5a, 0x5a, 0x5a5a, 0x5a5a, 0x5a5a);
        self.load(m, cpu, &code, &args.iter().map(|a| a.as_str()).collect::<Vec<_>>()).map_err(|e| format!("{name}: {e}")).map(Ok)
    }
    /// Texts at the top, then the places of the environment and of the arguments, then argv
    /// and argc: what execve leaves.
    fn stack(&self, m: &mut Mem, cpu: &mut Cpu, args: &[&str]) {
        let mut p = TOP - 2;
        let mut lists = [vec![], vec![]];
        for (l, texts) in lists.iter_mut().zip([args, &["TERM=vt52"]]) {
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
    /// A call's answer; the outer mistake is a call that is not imitated here.
    fn call(&mut self, n: u8, a: u16, v: [u16; 3], m: &mut Mem) -> Result<Result<u16, u16>, String> {
        Ok(match n {
            1 => m.text(a).and_then(|t| self.start(&t, v[0])),
            2 => match self.open.get_mut(a as usize).and_then(|h| h.take()) { Some(_) => Ok(0), None => Err(EBADF) },
            6 => m.text(a).and_then(|t| self.remove(&t)),
            7 => self.read(a, v[0], v[1], m),
            8 => self.write(a, v[0], v[1], m),
            9 => self.seek(a, v[0], v[1], m),
            // brk and sbrk: up to 512 bytes below the stack.
            30 | 31 => {
                let (was, to) = (self.end, if n == 31 { self.end.wrapping_add(a) } else { a });
                if to < LOW { Err(EINVAL) } else if to as u32 + 512 > m.sp as u32 { Err(ENOMEM) } else {
                    if to > was { m.ram[was as usize..to as usize].fill(0) }
                    self.end = to;
                    Ok(if n == 31 { was } else { 0 })
                }
            }
            _ => return Err(format!("call {n} of FUZIX is not imitated here; the program may still be right")),
        })
    }
    /// A path inside the folder, or none.
    fn real(root: &Path, name: &str) -> Result<PathBuf, u16> {
        let p = Path::new(name);
        if !p.components().all(|c| matches!(c, Component::Normal(_) | Component::CurDir)) {
            return Err(EACCES);
        }
        let root = root.canonicalize().map_err(|_| EIO)?;
        let full = root.join(p);
        // Links must not lead out either.
        let near = if full.symlink_metadata().is_ok() { full.canonicalize() } else { full.parent().unwrap_or(&root).canonicalize() }.map_err(|_| ENOENT)?;
        if near.starts_with(&root) { Ok(full) } else { Err(EACCES) }
    }
    fn start(&mut self, name: &str, how: u16) -> Result<u16, u16> {
        let (read, write) = match how & 3 { 0 => (true, false), 1 => (false, true), 2 => (true, true), _ => return Err(EINVAL) };
        let (append, create, new, empty) = (how & 4 != 0, how & 256 != 0, how & 512 != 0, how & 1024 != 0);
        let slot = match self.open.iter().position(|h| h.is_none()) {
            Some(n) => n,
            None if self.open.len() < 16 => {
                self.open.push(None);
                self.open.len() - 1
            }
            None => return Err(EMFILE),
        };
        if name.is_empty() {
            return Err(ENOENT);
        }
        let to = match &mut self.disk {
            Disk::Memory(files) => {
                let name = name.trim_start_matches("./").to_string();
                match files.get_mut(&name) {
                    Some(_) if create && new => return Err(EEXIST),
                    Some(f) => if empty { f.clear() },
                    None if create => {
                        files.insert(name.clone(), vec![]);
                    }
                    None => return Err(ENOENT),
                }
                Open::Mem { name, at: 0 }
            }
            Disk::Folder(d) => {
                let p = World::real(d, name)?;
                if p.is_dir() {
                    return Err(if write { EISDIR } else { EACCES });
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
        self.open[slot] = Some(Handle { to, read, write, append });
        Ok(slot as u16)
    }
    fn remove(&mut self, name: &str) -> Result<u16, u16> {
        match &mut self.disk {
            Disk::Memory(f) => f.remove(name.trim_start_matches("./")).map(|_| 0).ok_or(ENOENT),
            Disk::Folder(d) => std::fs::remove_file(World::real(d, name)?).map(|_| 0).map_err(|e| kind(&e)),
        }
    }
    fn read(&mut self, fd: u16, p: u16, n: u16, m: &mut Mem) -> Result<u16, u16> {
        if n == 0 {
            return Ok(0);
        }
        if n > 0x7fff {
            return Err(EINVAL);
        }
        let r = m.span(p, n)?;
        let h = self.open.get_mut(fd as usize).and_then(|h| h.as_mut()).filter(|h| h.read).ok_or(EBADF)?;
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
                let from = &f[(*at).min(f.len())..];
                let k = from.len().min(to.len());
                to[..k].copy_from_slice(&from[..k]);
                *at += k;
                k
            }
            Open::Real(f) => f.read(to).map_err(|_| EIO)?,
            _ => return Err(EBADF),
        };
        Ok(got as u16)
    }
    fn write(&mut self, fd: u16, p: u16, n: u16, m: &mut Mem) -> Result<u16, u16> {
        if n == 0 {
            return Ok(0);
        }
        if n > 0x7fff {
            return Err(EINVAL);
        }
        let from = &m.ram[m.span(p, n)?];
        let h = self.open.get_mut(fd as usize).and_then(|h| h.as_mut()).filter(|h| h.write).ok_or(EBADF)?;
        match &mut h.to {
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
                let f = f.entry(name.clone()).or_default();
                if h.append {
                    *at = f.len()
                }
                if f.len() < *at + from.len() {
                    f.resize(*at + from.len(), 0)
                }
                f[*at..*at + from.len()].copy_from_slice(from);
                *at += from.len()
            }
            Open::Real(f) => {
                if h.append {
                    f.seek(SeekFrom::End(0)).map_err(|_| EIO)?;
                }
                f.write_all(from).map_err(|_| EIO)?
            }
            Open::In => return Err(EBADF),
        }
        Ok(from.len() as u16)
    }
    /// The offset is read from memory, and the new place written there.
    fn seek(&mut self, fd: u16, p: u16, from: u16, m: &mut Mem) -> Result<u16, u16> {
        m.span(p, 4)?;
        let by = ((m.word(p) as i32) << 16 | m.word(p + 2) as i32) as i64;
        let h = self.open.get_mut(fd as usize).and_then(|h| h.as_mut()).ok_or(EBADF)?;
        let now = match &mut h.to {
            Open::Mem { name, at } => {
                let Disk::Memory(f) = &self.disk else { unreachable!() };
                let to = by + match from { 0 => 0, 1 => *at as i64, 2 => f.get(name).map_or(0, |f| f.len() as i64), _ => return Err(EINVAL) };
                if to < 0 {
                    return Err(EINVAL);
                }
                *at = to as usize;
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
