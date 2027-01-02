//! Try NetBSD/m68k programs on a PC: the CPU is QEMU's user mode as a separate program,
//! driven through its gdb stub, and NetBSD 1.6.2's system calls are answered here.
//!
//! QEMU is given nothing but a page of our own with one Linux system call in it, which makes
//! and protects memory. The program is loaded by us, at NetBSD's addresses. In its code
//! every `trap #0` becomes `trap #15`, which stops in the debugger, so no NetBSD call ever
//! reaches Linux; a `trap #0` not sure to be an instruction gets a breakpoint instead.
//! What a program sees follows sys/kern and sys/arch/m68k of 1.6.2 (see ABI-M68K.md).
//!
//! There is one QEMU for a program: `fork` and `vfork` run the child to its end first, in
//! the parent's QEMU, and put the parent's memory back (after `fork`); `exec` in a child
//! starts another.
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::io::{Read, Seek, SeekFrom, Write};
use std::os::unix::fs::MetadataExt;
use std::os::unix::net::UnixStream;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::rc::Rc;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

pub const PAGE: u32 = 4096;
/// The top of user space; `ps_strings` and the signal code are just below.
const TOP: u32 = 0xfffc_0000;
const STACK: u32 = 8 << 20;
const PS_STRINGS: u32 = TOP - 16;
const SIGCODE: u32 = PS_STRINGS - 20;
/// `sigcode` of sys/arch/m68k/m68k/sigcode.s: call the handler, `trap #3`, and exit if that
/// comes back.
const SIGTRAMP: [u16; 10] = [0x206f, 0x000c, 0x4e90, 0x588f, 0x4e43, 0x2f40, 0x0004, 0x7001, 0x4e40, 0];
/// Where ld.elf_so goes, and `mmap` without an address.
const INTERP: u32 = 0x5000_0000;
const MAPS: u32 = 0x4000_0000;
/// Our page in QEMU: `trap #15; trap #0; trap #15`.
const STUB: u32 = 0xf000_0000;

mod errno {
    pub const ENOENT: u32 = 2;
    pub const ESRCH: u32 = 3;
    pub const E2BIG: u32 = 7;
    pub const ENOEXEC: u32 = 8;
    pub const EBADF: u32 = 9;
    pub const ECHILD: u32 = 10;
    pub const ENOMEM: u32 = 12;
    pub const EACCES: u32 = 13;
    pub const EFAULT: u32 = 14;
    pub const EEXIST: u32 = 17;
    pub const ENOTDIR: u32 = 20;
    pub const EISDIR: u32 = 21;
    pub const EINVAL: u32 = 22;
    pub const EMFILE: u32 = 24;
    pub const ENOTTY: u32 = 25;
    pub const ESPIPE: u32 = 29;
    pub const EPIPE: u32 = 32;
    pub const ERANGE: u32 = 34;
    pub const EAGAIN: u32 = 35;
    pub const ENOTEMPTY: u32 = 66;
}
use errno::*;

/// How a program ended.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum End {
    Exit(u8),
    /// Killed by a signal, with the address of the instruction that was next or at fault.
    Signal { signal: u32, pc: u32 },
}

/// The files a program sees.
#[derive(Debug, Clone)]
pub enum Disk {
    /// Names from the root without the first `/`; directories are made as the names need.
    Memory(BTreeMap<String, Vec<u8>>),
    /// A folder of the PC as the root; nothing outside it.
    Folder(PathBuf),
}

type Bytes = Rc<RefCell<Vec<u8>>>;
#[derive(Clone)]
enum Node {
    Dir,
    /// Its bytes and permission bits.
    File(Bytes, u32),
}
enum Fs {
    Memory(BTreeMap<String, Node>),
    Folder(PathBuf),
}
struct Meta {
    mode: u32,
    size: u64,
    ino: u32,
    mtime: i64,
    nlink: u32,
}
const S_DIR: u32 = 0o040000;
const S_REG: u32 = 0o100000;
const S_LNK: u32 = 0o120000;
const S_CHR: u32 = 0o020000;
const S_FIFO: u32 = 0o010000;

/// A guest path as its parts from the root.
fn normal(cwd: &str, path: &str) -> String {
    let mut parts: Vec<&str> = vec![];
    let from = if path.starts_with('/') { "" } else { cwd };
    for p in from.split('/').chain(path.split('/')) {
        match p {
            "" | "." => (),
            ".." => {
                parts.pop();
            }
            _ => parts.push(p),
        }
    }
    parts.join("/")
}
fn number(name: &str) -> u32 {
    name.bytes().fold(2166136261u32, |h, b| (h ^ b as u32).wrapping_mul(16777619)) | 1
}
fn errno_of(e: std::io::Error) -> u32 {
    use std::io::ErrorKind::*;
    match e.kind() {
        NotFound => ENOENT,
        PermissionDenied => EACCES,
        AlreadyExists => EEXIST,
        NotADirectory => ENOTDIR,
        IsADirectory => EISDIR,
        DirectoryNotEmpty => ENOTEMPTY,
        _ => EINVAL,
    }
}

impl Fs {
    fn new(d: Disk) -> Fs {
        match d {
            Disk::Folder(p) => Fs::Folder(p),
            Disk::Memory(files) => {
                let mut t = BTreeMap::from([(String::new(), Node::Dir), ("tmp".into(), Node::Dir)]);
                for (name, data) in files {
                    let name = normal("", &name);
                    for (i, _) in name.match_indices('/') {
                        t.insert(name[..i].into(), Node::Dir);
                    }
                    t.insert(name, Node::File(Rc::new(RefCell::new(data)), 0o755));
                }
                Fs::Memory(t)
            }
        }
    }
    /// The file of the PC for a name, if no link leads out of the folder.
    fn host(root: &Path, name: &str) -> Result<PathBuf, u32> {
        let p = root.join(name);
        let top = root.canonicalize().map_err(errno_of)?;
        let parent = match name.is_empty() {
            true => root,
            false => p.parent().ok_or(EINVAL)?,
        };
        if !parent.canonicalize().map_err(errno_of)?.starts_with(&top) {
            return Err(EACCES);
        }
        Ok(p)
    }
    /// As `host`, for what follows a link in the last place too.
    fn inside(root: &Path, name: &str) -> Result<PathBuf, u32> {
        let p = Fs::host(root, name)?;
        match p.canonicalize() {
            Ok(c) if !c.starts_with(root.canonicalize().map_err(errno_of)?) => Err(EACCES),
            // A link to nothing may point outside: a file is not made through it.
            Err(_) if p.symlink_metadata().is_ok() => Err(ENOENT),
            _ => Ok(p),
        }
    }
    fn meta(&self, name: &str, follow: bool) -> Result<Meta, u32> {
        match self {
            Fs::Memory(t) => Ok(match t.get(name).ok_or(ENOENT)? {
                // fts trusts the count of links for the count of directories inside.
                Node::Dir => {
                    let under = self.list(name)?.into_iter().map(|n| normal(name, &n));
                    let dirs = under.filter(|n| matches!(t.get(n), Some(Node::Dir))).count();
                    Meta { mode: S_DIR | 0o755, size: 512, ino: number(name), mtime: 0, nlink: 2 + dirs as u32 }
                }
                Node::File(d, mode) => Meta { mode: S_REG | mode, size: d.borrow().len() as u64, ino: number(name), mtime: 0, nlink: 1 },
            }),
            Fs::Folder(root) => {
                let p = if follow { Fs::inside(root, name)? } else { Fs::host(root, name)? };
                let m = if follow { std::fs::metadata(p) } else { std::fs::symlink_metadata(p) }.map_err(errno_of)?;
                let kind = if m.is_dir() { S_DIR } else if m.file_type().is_symlink() { S_LNK } else { S_REG };
                Ok(Meta { mode: kind | (m.mode() & 0o7777), size: m.len(), ino: m.ino() as u32, mtime: m.mtime(), nlink: m.nlink() as u32 })
            }
        }
    }
    fn read(&self, name: &str) -> Result<Vec<u8>, u32> {
        match self {
            Fs::Memory(t) => match t.get(name).ok_or(ENOENT)? {
                Node::File(d, _) => Ok(d.borrow().clone()),
                Node::Dir => Err(EISDIR),
            },
            Fs::Folder(root) => std::fs::read(Fs::inside(root, name)?).map_err(errno_of),
        }
    }
    /// The names in a directory, without `.` and `..`.
    fn list(&self, name: &str) -> Result<Vec<String>, u32> {
        match self {
            Fs::Memory(t) => {
                let under = if name.is_empty() { String::new() } else { format!("{name}/") };
                Ok(t.keys().filter_map(|k| k.strip_prefix(&under)).filter(|k| !k.is_empty() && !k.contains('/')).map(String::from).collect())
            }
            Fs::Folder(root) => {
                let mut l: Vec<String> = std::fs::read_dir(Fs::inside(root, name)?).map_err(errno_of)?
                    .filter_map(|e| e.ok()?.file_name().into_string().ok()).collect();
                l.sort();
                Ok(l)
            }
        }
    }
    fn parent_is_dir(t: &BTreeMap<String, Node>, name: &str) -> Result<(), u32> {
        match t.get(name.rsplit_once('/').map_or("", |p| p.0)) {
            Some(Node::Dir) => Ok(()),
            Some(_) => Err(ENOTDIR),
            None => Err(ENOENT),
        }
    }
    fn open(&mut self, name: &str, flags: u32, mode: u32) -> Result<Open, u32> {
        let (write, create, trunc, excl) = (flags & 3 != 0, flags & 0x200 != 0, flags & 0x400 != 0, flags & 0x800 != 0);
        let found = self.meta(name, true);
        match &found {
            Ok(_) if create && excl => return Err(EEXIST),
            Ok(m) if m.mode & S_DIR != 0 => {
                if write {
                    return Err(EISDIR);
                }
                let mut l = vec![(".".to_string(), S_DIR), ("..".to_string(), S_DIR)];
                for n in self.list(name)? {
                    let full = normal(name, &n);
                    l.push((n, self.meta(&full, false).map_or(S_REG, |m| m.mode)));
                }
                return Ok(Open::Dir { name: name.into(), entries: l, at: 0 });
            }
            Err(e) if !(create && *e == ENOENT) => return Err(*e),
            _ => (),
        }
        match self {
            Fs::Memory(t) => {
                if found.is_err() {
                    Fs::parent_is_dir(t, name)?;
                    t.insert(name.into(), Node::File(Default::default(), mode));
                }
                let Some(Node::File(data, _)) = t.get(name) else { return Err(ENOENT) };
                if trunc && write {
                    data.borrow_mut().clear();
                }
                Ok(Open::Mem { name: name.into(), data: data.clone(), at: 0, append: flags & 8 != 0 })
            }
            Fs::Folder(root) => {
                use std::os::unix::fs::OpenOptionsExt;
                let p = Fs::inside(root, name)?;
                let f = std::fs::OpenOptions::new().read(flags & 3 != 1).write(write).create(create && write)
                    .truncate(trunc && write).append(write && flags & 8 != 0).mode(mode).open(p).map_err(errno_of)?;
                Ok(Open::Real { name: name.into(), file: f })
            }
        }
    }
    fn unlink(&mut self, name: &str, dir: bool) -> Result<(), u32> {
        let m = self.meta(name, false)?;
        if (m.mode & 0o170000 == S_DIR) != dir {
            return Err(if dir { ENOTDIR } else { EISDIR });
        }
        if dir && !self.list(name)?.is_empty() {
            return Err(ENOTEMPTY);
        }
        match self {
            Fs::Memory(t) => {
                t.remove(name);
                Ok(())
            }
            Fs::Folder(root) => {
                let p = Fs::host(root, name)?;
                if dir { std::fs::remove_dir(p) } else { std::fs::remove_file(p) }.map_err(errno_of)
            }
        }
    }
    fn chmod(&mut self, name: &str, mode: u32) -> Result<(), u32> {
        match self {
            Fs::Memory(t) => {
                if let Node::File(_, m) = t.get_mut(name).ok_or(ENOENT)? {
                    *m = mode & 0o7777;
                }
                Ok(())
            }
            Fs::Folder(root) => {
                let p = Fs::inside(root, name)?;
                std::fs::set_permissions(p, std::os::unix::fs::PermissionsExt::from_mode(mode & 0o7777)).map_err(errno_of)
            }
        }
    }
    fn mkdir(&mut self, name: &str) -> Result<(), u32> {
        match self {
            Fs::Memory(t) => {
                if t.contains_key(name) {
                    return Err(EEXIST);
                }
                Fs::parent_is_dir(t, name)?;
                t.insert(name.into(), Node::Dir);
                Ok(())
            }
            Fs::Folder(root) => std::fs::create_dir(Fs::host(root, name)?).map_err(errno_of),
        }
    }
    fn rename(&mut self, from: &str, to: &str) -> Result<(), u32> {
        match self {
            Fs::Memory(t) => {
                Fs::parent_is_dir(t, to)?;
                if !t.contains_key(from) {
                    return Err(ENOENT);
                }
                let under = format!("{from}/");
                let moved: Vec<String> = t.keys().filter(|k| *k == from || k.starts_with(&under)).cloned().collect();
                for k in moved {
                    let n = t.remove(&k).unwrap();
                    t.insert(format!("{to}{}", &k[from.len()..]), n);
                }
                Ok(())
            }
            Fs::Folder(root) => std::fs::rename(Fs::host(root, from)?, Fs::host(root, to)?).map_err(errno_of),
        }
    }
}

#[derive(Default)]
struct Pipe {
    data: VecDeque<u8>,
    readers: u32,
    writers: u32,
}
enum Open {
    In,
    Out,
    Err,
    Null,
    Mem { name: String, data: Bytes, at: u64, append: bool },
    Real { name: String, file: std::fs::File },
    Dir { name: String, entries: Vec<(String, u32)>, at: usize },
    PipeIn(Rc<RefCell<Pipe>>),
    PipeOut(Rc<RefCell<Pipe>>),
}
impl Drop for Open {
    fn drop(&mut self) {
        match self {
            Open::PipeIn(p) => p.borrow_mut().readers -= 1,
            Open::PipeOut(p) => p.borrow_mut().writers -= 1,
            _ => (),
        }
    }
}
type Handle = Rc<RefCell<Open>>;

#[derive(Clone, Copy, Default)]
struct Action {
    handler: u32,
    mask: [u32; 4],
    flags: u32,
}
#[derive(Clone)]
struct Proc {
    /// A descriptor and its close-on-exec flag.
    fds: Vec<Option<(Handle, bool)>>,
    cwd: String,
    umask: u32,
    pid: u32,
    ppid: u32,
    actions: BTreeMap<u32, Action>,
    mask: [u32; 4],
    pending: Vec<u32>,
    /// Children that have ended: pid and status.
    ended: Vec<(u32, u32)>,
}
impl Proc {
    fn put(&mut self, from: usize, h: Handle) -> Result<u32, u32> {
        let n = (from..256).find(|&i| self.fds.get(i).is_none_or(Option::is_none)).ok_or(EMFILE)?;
        if n >= self.fds.len() {
            self.fds.resize(n + 1, None);
        }
        self.fds[n] = Some((h, false));
        Ok(n as u32)
    }
    fn fd(&self, n: u32) -> Result<Handle, u32> {
        self.fds.get(n as usize).and_then(|f| f.as_ref()).map(|f| f.0.clone()).ok_or(EBADF)
    }
}

/// d0-d7, a0-a7, sr, pc; then FP.
const D0: usize = 0;
const D1: usize = 1;
const A0: usize = 8;
const A2: usize = 10;
const A6: usize = 14;
const SP: usize = 15;
const SR: usize = 16;
const PC: usize = 17;
const REGS: usize = 180;
type Regs = [u8; REGS];
fn get(r: &Regs, n: usize) -> u32 {
    u32::from_be_bytes(r[4 * n..4 * n + 4].try_into().unwrap())
}
fn set(r: &mut Regs, n: usize, v: u32) {
    r[4 * n..4 * n + 4].copy_from_slice(&v.to_be_bytes())
}

static COUNT: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(0);

/// QEMU and the connection to its gdb stub.
struct Gdb {
    child: Child,
    sock: UnixStream,
    got: Vec<u8>,
    until: Instant,
}
impl Drop for Gdb {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}
/// The ELF file of our page.
fn stub() -> Vec<u8> {
    let mut f = b"\x7fELF\x01\x02\x01\0\0\0\0\0\0\0\0\0".to_vec();
    let half = |f: &mut Vec<u8>, v: u16| f.extend(v.to_be_bytes());
    let word = |f: &mut Vec<u8>, v: u32| f.extend(v.to_be_bytes());
    half(&mut f, 2);
    half(&mut f, 4);
    for v in [1, STUB, 52, 0, 0] {
        word(&mut f, v);
    }
    for v in [52, 32, 1, 0, 0, 0] {
        half(&mut f, v);
    }
    // One segment: 6 bytes of code at file offset 4096.
    for v in [1, PAGE, STUB, STUB, 6, 6, 5, PAGE] {
        word(&mut f, v);
    }
    f.resize(PAGE as usize, 0);
    for v in [0x4e4f, 0x4e40, 0x4e4f] {
        half(&mut f, v);
    }
    f
}
/// The emulator: `QEMU_M68K`, or qemu-m68k in the path.
pub fn qemu() -> String {
    std::env::var("QEMU_M68K").unwrap_or_else(|_| "qemu-m68k".into())
}
/// The processor: `m68040`, or what the environment variable QEMU_M68K_CPU says, such as `m68030`.
pub fn cpu() -> String {
    std::env::var("QEMU_M68K_CPU").unwrap_or_else(|_| "m68040".into())
}
/// Whether programs can be run here.
pub fn available() -> bool {
    Command::new(qemu()).arg("-version").stdout(Stdio::null()).status().is_ok_and(|s| s.success())
}
fn hexed(b: &[u8]) -> String {
    b.iter().map(|b| format!("{b:02x}")).collect()
}
fn unhex(s: &[u8]) -> Result<Vec<u8>, String> {
    let d = |c: u8| (c as char).to_digit(16).ok_or_else(|| format!("gdb: {}", String::from_utf8_lossy(s)));
    s.chunks(2).map(|c| Ok((d(c[0])? * 16 + d(*c.get(1).unwrap_or(&b'?'))?) as u8)).collect()
}
impl Gdb {
    fn start(until: Instant) -> Result<Gdb, String> {
        let n = COUNT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("ku68k-{}-{n}", std::process::id()));
        std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        let (elf, sock) = (dir.join("stub"), dir.join("gdb"));
        std::fs::write(&elf, stub()).map_err(|e| e.to_string())?;
        // QEMU loads only what may be executed.
        std::fs::set_permissions(&elf, std::os::unix::fs::PermissionsExt::from_mode(0o700)).map_err(|e| e.to_string())?;
        // Guest addresses from 4 GiB up in QEMU, so that page 2 of the guest can be mapped.
        let mut child = Command::new(qemu()).args(["-cpu", &cpu(), "-B", "0x100000000", "-g"]).arg(&sock).arg(&elf)
            .stdin(Stdio::null()).stdout(Stdio::null()).stderr(Stdio::null()).spawn()
            .map_err(|e| { let _ = std::fs::remove_dir_all(&dir); format!("{}: {e} (running m68k programs needs QEMU's user mode: package qemu-user, or QEMU_M68K)", qemu()) })?;
        let s = loop {
            match UnixStream::connect(&sock) {
                Ok(s) => break s,
                Err(e) => {
                    if child.try_wait().ok().flatten().is_some() || Instant::now() > until {
                        let _ = child.kill();
                        let _ = child.wait();
                        let _ = std::fs::remove_dir_all(&dir);
                        return Err(format!("{}: no gdb stub: {e}", qemu()));
                    }
                    std::thread::sleep(Duration::from_millis(1))
                }
            }
        };
        let mut g = Gdb { child, sock: s, got: vec![], until };
        g.cont()?;
        // QEMU is running: the files have served, and none is left if we are killed.
        let _ = std::fs::remove_dir_all(&dir);
        Ok(g)
    }
    fn ask(&mut self, cmd: &str) -> Result<Vec<u8>, String> {
        let sum = cmd.bytes().fold(0u8, |a, b| a.wrapping_add(b));
        self.sock.write_all(format!("${cmd}#{sum:02x}").as_bytes()).map_err(|e| format!("gdb: {e}"))?;
        loop {
            if let Some(i) = self.got.iter().position(|&c| c == b'$')
                && let Some(j) = self.got[i..].iter().position(|&c| c == b'#').map(|j| i + j)
                && self.got.len() >= j + 3
            {
                let r = self.got[i + 1..j].to_vec();
                self.got.drain(..j + 3);
                self.sock.write_all(b"+").map_err(|e| format!("gdb: {e}"))?;
                return Ok(r);
            }
            let left = self.until.saturating_duration_since(Instant::now());
            if left.is_zero() {
                return Err("the program ran out of time".into());
            }
            self.sock.set_read_timeout(Some(left)).map_err(|e| e.to_string())?;
            let mut b = [0; 4096];
            match self.sock.read(&mut b) {
                Ok(0) => return Err("QEMU stopped".into()),
                Ok(n) => self.got.extend(&b[..n]),
                Err(e) if matches!(e.kind(), std::io::ErrorKind::WouldBlock | std::io::ErrorKind::TimedOut) => (),
                Err(e) => return Err(format!("gdb: {e}")),
            }
        }
    }
    fn ok(&mut self, cmd: &str) -> Result<(), String> {
        let r = self.ask(cmd)?;
        if r == b"OK" { Ok(()) } else { Err(format!("gdb: {} for {}", String::from_utf8_lossy(&r), &cmd[..cmd.len().min(30)])) }
    }
    /// Run until something stops it; the signal, as gdb numbers it.
    fn cont(&mut self) -> Result<u32, String> {
        let r = self.ask("c")?;
        match r.first() {
            Some(b'T' | b'S') => Ok(unhex(&r[1..3])?[0] as u32),
            _ => Err(format!("QEMU ended: {}", String::from_utf8_lossy(&r))),
        }
    }
    fn regs(&mut self) -> Result<Regs, String> {
        let r = self.ask("g")?;
        unhex(&r)?.try_into().map_err(|v: Vec<u8>| format!("gdb: {} bytes of registers, not {REGS}", v.len()))
    }
    fn set_regs(&mut self, r: &Regs) -> Result<(), String> {
        self.ok(&format!("G{}", hexed(r)))
    }
}

/// One address space.
struct Machine {
    gdb: Gdb,
    /// The protection of every page that is mapped.
    pages: BTreeMap<u32, u8>,
    /// `trap #0` made into `trap #15`, and those left with a breakpoint.
    patched: BTreeSet<u32>,
    breaks: BTreeSet<u32>,
    /// The end of the data: what `break` set last.
    brk: u32,
}
impl Machine {
    /// A Linux system call, made by our page; the registers stay as they were.
    fn linux(&mut self, nr: u32, a: [u32; 6]) -> Result<u32, String> {
        let was = self.gdb.regs()?;
        let mut r = was;
        set(&mut r, D0, nr);
        for (n, v) in [1, 2, 3, 4, 5, A0].into_iter().zip(a) {
            set(&mut r, n, v);
        }
        set(&mut r, PC, STUB + 2);
        self.gdb.set_regs(&r)?;
        if self.gdb.cont()? != 5 {
            return Err("QEMU: our system call did not return".into());
        }
        let d0 = get(&self.gdb.regs()?, D0);
        self.gdb.set_regs(&was)?;
        Ok(d0)
    }
    /// Map fresh pages, over whatever was there.
    fn map(&mut self, addr: u32, len: u32, prot: u8) -> Result<(), String> {
        if len == 0 {
            return Ok(());
        }
        self.forget(addr, len)?;
        let got = self.linux(192, [addr, len, prot as u32, 0x32, u32::MAX, 0])?;
        if got != addr {
            return Err(format!("QEMU cannot map {len:#x} bytes at {addr:#x}"));
        }
        for p in (addr..addr + len).step_by(PAGE as usize) {
            self.pages.insert(p, prot);
        }
        Ok(())
    }
    fn forget(&mut self, addr: u32, len: u32) -> Result<(), String> {
        let end = addr.saturating_add(len);
        let gone: Vec<u32> = self.breaks.range(addr..end).copied().collect();
        for b in gone {
            self.gdb.ok(&format!("z0,{b:x},2"))?;
            self.breaks.remove(&b);
        }
        self.patched.retain(|&a| a < addr || a >= end);
        self.pages.retain(|&a, _| a < addr || a >= end);
        Ok(())
    }
    fn unmap(&mut self, addr: u32, len: u32) -> Result<(), String> {
        self.forget(addr, len)?;
        self.linux(91, [addr, len, 0, 0, 0, 0])?;
        Ok(())
    }
    fn protect(&mut self, addr: u32, len: u32, prot: u8) -> Result<(), String> {
        if len == 0 {
            return Ok(());
        }
        if self.linux(125, [addr, len, prot as u32, 0, 0, 0])? != 0 {
            return Err(format!("QEMU cannot protect {addr:#x}"));
        }
        for (_, p) in self.pages.range_mut(addr..addr.saturating_add(len)) {
            *p = prot;
        }
        Ok(())
    }
    fn read(&mut self, addr: u32, len: u32) -> Result<Option<Vec<u8>>, String> {
        let mut v = Vec::with_capacity(len as usize);
        while (v.len() as u32) < len {
            let at = addr.wrapping_add(v.len() as u32);
            let n = (len - v.len() as u32).min(0x700);
            let r = self.gdb.ask(&format!("m{at:x},{n:x}"))?;
            if r.first() == Some(&b'E') {
                return Ok(None);
            }
            v.extend(unhex(&r)?);
        }
        Ok(Some(v))
    }
    /// False where the program may not write.
    fn write(&mut self, addr: u32, data: &[u8]) -> Result<bool, String> {
        for (i, c) in data.chunks(0x700).enumerate() {
            let at = addr.wrapping_add(i as u32 * 0x700);
            if self.gdb.ask(&format!("M{at:x},{:x}:{}", c.len(), hexed(c)))? != b"OK" {
                return Ok(false);
            }
        }
        Ok(true)
    }
    /// Put code where it will run: its system calls stop in the debugger.
    fn write_code(&mut self, addr: u32, data: &[u8]) -> Result<(), String> {
        let mut data = data.to_vec();
        let word = |d: &[u8], i: usize| u16::from_be_bytes([d[i], d[i + 1]]);
        let mut breaks = vec![];
        for i in (0..data.len().saturating_sub(1)).step_by(2) {
            if word(&data, i) != 0x4e40 {
                continue;
            }
            // Surely an instruction after `moveq #n,%d0` or `move.l #n,%d0`.
            if i >= 2 && data[i - 2] == 0x70 || i >= 6 && word(&data, i - 6) == 0x203c {
                data[i + 1] = 0x4f;
                self.patched.insert(addr + i as u32);
            } else {
                breaks.push(addr + i as u32);
            }
        }
        if !self.write(addr, &data)? {
            return Err(format!("cannot load at {addr:#x}"));
        }
        for b in breaks {
            self.gdb.ok(&format!("Z0,{b:x},2"))?;
            self.breaks.insert(b);
        }
        Ok(())
    }
    /// What `fork` must put back.
    fn snapshot(&mut self) -> Result<Snapshot, String> {
        let pages = self.pages.clone();
        let mut data: Vec<(u32, u32)> = vec![];
        for (&p, &prot) in &pages {
            if prot & 2 == 0 {
                continue;
            }
            match data.last_mut() {
                Some((a, n)) if *a + *n == p => *n += PAGE,
                _ => data.push((p, PAGE)),
            }
        }
        // Of the stack only what is in use.
        let sp = get(&self.gdb.regs()?, SP) & !(PAGE - 1);
        let mut saved = vec![];
        for (mut a, mut n) in data {
            if a >= TOP - STACK && a < sp && sp < a + n {
                (a, n) = (sp - PAGE, a + n - sp + PAGE);
            }
            saved.push((a, self.read(a, n)?.ok_or("cannot save memory")?));
        }
        Ok(Snapshot { pages, data: saved, brk: self.brk })
    }
    fn restore(&mut self, s: Snapshot) -> Result<(), String> {
        let new: Vec<u32> = self.pages.keys().filter(|p| !s.pages.contains_key(p)).copied().collect();
        for p in new {
            self.unmap(p, PAGE)?;
        }
        for (&p, &prot) in &s.pages {
            match self.pages.get(&p) {
                None => self.map(p, PAGE, prot)?,
                Some(&now) if now != prot => self.protect(p, PAGE, prot)?,
                _ => (),
            }
        }
        for (a, d) in s.data {
            if !self.write(a, &d)? {
                return Err("cannot put memory back".into());
            }
        }
        self.brk = s.brk;
        Ok(())
    }
}
struct Snapshot {
    pages: BTreeMap<u32, u8>,
    data: Vec<(u32, Vec<u8>)>,
    brk: u32,
}

struct Segment {
    addr: u32,
    mem: u32,
    data: Vec<u8>,
    prot: u8,
}
struct Elf {
    entry: u32,
    dynamic: bool,
    segments: Vec<Segment>,
    interp: Option<String>,
    phdr: u32,
    phnum: u32,
}
fn elf(f: &[u8]) -> Option<Elf> {
    let word = |at: usize| Some(u32::from_be_bytes(f.get(at..at + 4)?.try_into().ok()?));
    let half = |at: usize| Some(u16::from_be_bytes(f.get(at..at + 2)?.try_into().ok()?));
    if !f.starts_with(b"\x7fELF\x01\x02") || half(18)? != 4 || !matches!(half(16)?, 2 | 3) {
        return None;
    }
    let (phoff, phnum) = (word(28)?, half(44)? as u32);
    let mut e = Elf { entry: word(24)?, dynamic: half(16)? == 3, segments: vec![], interp: None, phdr: 0, phnum };
    for i in 0..phnum {
        let h = (phoff + 32 * i) as usize;
        let (kind, off, addr, size, mem, flags) = (word(h)?, word(h + 4)? as usize, word(h + 8)?, word(h + 16)? as usize, word(h + 20)?, word(h + 24)?);
        let data = f.get(off..off.checked_add(size)?)?;
        match kind {
            1 => {
                if off as u32 <= phoff && phoff < (off + size) as u32 {
                    e.phdr = addr + (phoff - off as u32);
                }
                let prot = (flags >> 2 & 1) | (flags & 2) | (flags & 1) << 2;
                addr.checked_add(mem).filter(|&end| end < INTERP)?;
                e.segments.push(Segment { addr, mem: mem.max(size as u32), data: data.to_vec(), prot: prot as u8 });
            }
            3 => e.interp = Some(String::from_utf8_lossy(data.strip_suffix(b"\0")?).into_owned()),
            _ => (),
        }
    }
    (!e.segments.is_empty()).then_some(e)
}
/// Whether the kernel takes it for a program of NetBSD: a PT_NOTE of at most 1024 bytes that
/// starts with the note of NetBSD (`netbsd_elf32_signature`). Programs only, not ld.elf_so.
fn signed(f: &[u8]) -> bool {
    let word = |at: usize| f.get(at..at + 4).map_or(0, |b| u32::from_be_bytes(b.try_into().unwrap()) as usize);
    let (phoff, phnum) = (word(28), word(42) & 0xffff);
    (0..phnum).map(|i| phoff + 32 * i).any(|h| {
        let (at, size) = (word(h + 4), word(h + 16));
        word(h) == 4 && (20..=1024).contains(&size) && f.get(at..at + 20).is_some_and(|n| n == b"\0\0\0\x07\0\0\0\x04\0\0\0\x01NetBSD\0\0")
    })
}

/// A parent waiting for its child to end.
struct Parent {
    proc: Proc,
    regs: Regs,
    /// After `fork`, the memory to put back.
    memory: Option<Snapshot>,
    /// Its QEMU, if the child has one of its own by now.
    machine: Option<Machine>,
}
enum Did {
    /// d0, and d1 if the call has a second result.
    Ok(u32, Option<u32>),
    Fail(u32),
    /// The registers are as the program shall see them.
    Done,
    Ends(u32),
}

/// A PC that answers the system calls of NetBSD.
pub struct World {
    fs: Fs,
    pub out: Vec<u8>,
    pub err: Vec<u8>,
    /// Read as the program asks for it.
    pub stdin: Box<dyn Read>,
    /// What `ioctl` says of the three standard descriptors.
    pub tty: bool,
    /// Also send what is written to our own output at once.
    pub echo: bool,
    pub timeout: Duration,
    parents: Vec<Parent>,
    pid: u32,
}
impl World {
    pub fn new(disk: Disk, stdin: &[u8]) -> World {
        World { fs: Fs::new(disk), out: vec![], err: vec![], stdin: Box::new(std::io::Cursor::new(stdin.to_vec())), tty: false, echo: false, timeout: Duration::from_secs(60), parents: vec![], pid: 100 }
    }
    /// A file, by its name from the root.
    pub fn file(&self, name: &str) -> Option<Vec<u8>> {
        self.fs.read(&normal("", name)).ok()
    }
    /// Run a program from its image to its end. An error is the runner's, not the program's:
    /// no QEMU, a call that is not imitated, out of time.
    pub fn run(&mut self, image: &[u8], argv: &[&str], env: &[&str]) -> Result<End, String> {
        let until = Instant::now() + self.timeout;
        let std = |o| Some((Rc::new(RefCell::new(o)), false));
        let mut p = Proc {
            fds: vec![std(Open::In), std(Open::Out), std(Open::Err)],
            cwd: String::new(), umask: 0o22, pid: self.pid, ppid: 1,
            actions: BTreeMap::new(), mask: [0; 4], pending: vec![], ended: vec![],
        };
        let argv: Vec<Vec<u8>> = argv.iter().map(|a| a.as_bytes().to_vec()).collect();
        let env: Vec<Vec<u8>> = env.iter().map(|a| a.as_bytes().to_vec()).collect();
        let mut m = self.load(image, &argv, &env, until)?.map_err(|e| format!("not a program that can be loaded (errno {e})"))?;
        self.parents.clear();
        loop {
            let status = self.step(&mut m, &mut p, until)?;
            let Some(status) = status else { continue };
            let Some(mut up) = self.parents.pop() else {
                return Ok(match status & 127 {
                    0 => End::Exit((status >> 8) as u8),
                    s => {
                    let r = m.gdb.regs()?;
                    if std::env::var("KU68K_TRACE").is_ok() {
                        // Who called: the frames lie behind each other from a6 on.
                        eprintln!("registers {r:x?}");
                        let mut a = get(&r, 14);
                        for _ in 0..40 {
                            let Some(b) = m.read(a, 8)? else { break };
                            let w = |n: usize| u32::from_be_bytes(b[n..n + 4].try_into().unwrap());
                            eprintln!("called from {:#x}", w(4));
                            a = w(0)
                        }
                    }
                        End::Signal { signal: s, pc: get(&r, PC) }
                    }
                });
            };
            if let Some(old) = up.machine.take() {
                m = old;
            }
            if let Some(s) = up.memory.take() {
                m.restore(s)?;
            }
            m.gdb.set_regs(&up.regs)?;
            up.proc.ended.push((p.pid, status));
            p = up.proc;
            if p.actions.get(&20).is_some_and(|a| a.handler > 1) {
                p.pending.push(20);
            }
            if let Some(status) = self.signals(&mut m, &mut p)? {
                // Killed on return: taken as any process that ends.
                if self.parents.is_empty() {
                    return Ok(End::Signal { signal: status, pc: get(&m.gdb.regs()?, PC) });
                }
                return Err(format!("signal {status} to a parent that is itself a child: not imitated"));
            }
        }
    }
    /// A new address space with the program in it, ready to start.
    fn load(&mut self, image: &[u8], argv: &[Vec<u8>], env: &[Vec<u8>], until: Instant) -> Result<Result<Machine, u32>, String> {
        let Some(prog) = elf(image).filter(|e| !e.dynamic && signed(image)) else { return Ok(Err(ENOEXEC)) };
        let interp = match &prog.interp {
            None => None,
            Some(n) => match self.fs.read(&normal("", n)) {
                Err(e) => return Ok(Err(e)),
                Ok(f) => match elf(&f) {
                    Some(e) => Some(e),
                    None => return Ok(Err(ENOEXEC)),
                },
            },
        };
        let mut m = Machine { gdb: Gdb::start(until)?, pages: BTreeMap::new(), patched: BTreeSet::new(), breaks: BTreeSet::new(), brk: 0 };
        let images = [Some((&prog, 0)), interp.as_ref().map(|i| (i, if i.dynamic { INTERP } else { 0 }))];
        for (e, base) in images.into_iter().flatten() {
            let mut pages: BTreeMap<u32, u8> = BTreeMap::new();
            for s in &e.segments {
                for p in ((s.addr + base) & !(PAGE - 1)..s.addr + base + s.mem).step_by(PAGE as usize) {
                    *pages.entry(p).or_default() |= s.prot;
                }
            }
            for &p in pages.keys() {
                m.map(p, PAGE, 3)?;
            }
            for s in &e.segments {
                if s.prot & 4 != 0 {
                    m.write_code(s.addr + base, &s.data)?;
                } else if !m.write(s.addr + base, &s.data)? {
                    return Err("cannot load the data".into());
                }
            }
            for (p, prot) in pages {
                m.protect(p, PAGE, prot)?;
            }
        }
        m.brk = prog.segments.iter().map(|s| s.addr + s.mem).max().unwrap_or(0);
        // The stack, from the top: ps_strings, the signal code, then as copyargs lays out.
        m.map(TOP - STACK, STACK, 7)?;
        let mut aux = vec![];
        if let Some(i) = &interp {
            let base = if i.dynamic { INTERP } else { 0 };
            for (k, v) in [(3, prog.phdr), (4, 32), (5, prog.phnum), (6, PAGE), (7, base), (8, 0), (9, prog.entry)] {
                aux.extend([k, v]);
            }
        }
        aux.extend([0, 0]);
        let strings: usize = argv.iter().chain(env).map(|s| s.len() + 1).sum();
        if strings > 256 * 1024 {
            return Ok(Err(E2BIG));
        }
        let vectors = 4 * (1 + argv.len() + 1 + env.len() + 1 + aux.len());
        let sp = (SIGCODE - (vectors + strings) as u32) & !3;
        let mut words = vec![argv.len() as u32];
        let mut at = sp + vectors as u32;
        let mut text = vec![];
        for list in [argv, env] {
            for s in list {
                words.push(at);
                at += s.len() as u32 + 1;
                text.extend(s);
                text.push(0);
            }
            words.push(0);
        }
        words.extend(aux);
        let mut stack: Vec<u8> = words.iter().flat_map(|w| w.to_be_bytes()).collect();
        stack.extend(text);
        let ps = [sp + 4, argv.len() as u32, sp + 8 + 4 * argv.len() as u32, env.len() as u32];
        let tramp: Vec<u8> = SIGTRAMP.iter().flat_map(|w| w.to_be_bytes()).collect();
        let ps: Vec<u8> = ps.iter().flat_map(|w| w.to_be_bytes()).collect();
        if !(m.write(sp, &stack)? && m.write(PS_STRINGS, &ps)? && m.write(SIGCODE, &tramp)?) {
            return Err("cannot write the stack".into());
        }
        // Its `trap #0` with a breakpoint, so that the program reads the kernel's bytes.
        m.gdb.ok(&format!("Z0,{:x},2", SIGCODE + 16))?;
        m.breaks.insert(SIGCODE + 16);
        let mut r = m.gdb.regs()?;
        r[..4 * 18].fill(0);
        set(&mut r, A2, PS_STRINGS);
        set(&mut r, SP, sp);
        let entry = interp.as_ref().map_or(prog.entry, |i| i.entry + if i.dynamic { INTERP } else { 0 });
        set(&mut r, PC, entry & !1);
        m.gdb.set_regs(&r)?;
        Ok(Ok(m))
    }
    /// Run to the next stop and deal with it; the status of the process if it ended.
    fn step(&mut self, m: &mut Machine, p: &mut Proc, until: Instant) -> Result<Option<u32>, String> {
        let stop = m.gdb.cont()?;
        if Instant::now() > until {
            return Err("the program ran out of time".into());
        }
        let mut r = m.gdb.regs()?;
        let pc = get(&r, PC);
        let before = match stop {
            4 => m.read(pc.wrapping_sub(2), 2)?.map_or(0, |w| u16::from_be_bytes([w[0], w[1]])),
            _ => 0,
        };
        let call = stop == 5 && (m.breaks.contains(&pc) || m.patched.contains(&pc.wrapping_sub(2)));
        if call {
            if m.breaks.contains(&pc) {
                set(&mut r, PC, pc + 2);
            }
            let did = self.call(m, p, &mut r, until)?;
            match did {
                Did::Ok(d0, d1) => {
                    // a0 stays: only kernels with COMPAT_AOUT_M68K put the result there too.
                    set(&mut r, D0, d0);
                    if let Some(d1) = d1 {
                        set(&mut r, D1, d1);
                    }
                    let sr = get(&r, SR) & !1;
                    set(&mut r, SR, sr);
                    m.gdb.set_regs(&r)?;
                }
                Did::Fail(e) => {
                    set(&mut r, D0, e);
                    let sr = get(&r, SR) | 1;
                    set(&mut r, SR, sr);
                    m.gdb.set_regs(&r)?;
                }
                Did::Done => (),
                Did::Ends(status) => return Ok(Some(status)),
            }
        } else if stop == 4 && before == 0x4e4c {
            // trap #12: cachectl. QEMU sees written code by itself.
            set(&mut r, D0, 0);
            m.gdb.set_regs(&r)?;
        } else if stop == 4 && pc == SIGCODE + 10 {
            return self.sigreturn(m, p, &r).map(|_| None);
        } else {
            // A fault. gdb's numbers are BSD's for these.
            let sig = match stop {
                4 | 5 | 7 | 8 | 10 | 11 => stop,
                _ => return Err(format!("QEMU stopped with signal {stop} at {pc:#x}")),
            };
            if p.actions.get(&sig).is_none_or(|a| a.handler <= 1) {
                return Ok(Some(sig));
            }
            p.pending.push(sig);
        }
        self.signals(m, p)
    }
    /// Deliver what is pending and not masked.
    fn signals(&mut self, m: &mut Machine, p: &mut Proc) -> Result<Option<u32>, String> {
        let masked = |mask: &[u32; 4], s: u32| mask[(s - 1) as usize / 32] & 1 << ((s - 1) % 32) != 0;
        let Some(i) = p.pending.iter().position(|&s| !masked(&p.mask, s)) else { return Ok(None) };
        let sig = p.pending.remove(i);
        let a = p.actions.get(&sig).copied().unwrap_or_default();
        match a.handler {
            0 if matches!(sig, 16 | 19 | 20 | 28 | 29) => return Ok(None),
            1 => return Ok(None),
            0 if matches!(sig, 17 | 18 | 21 | 22) => return Err(format!("signal {sig} stops a process: not imitated")),
            0 => return Ok(Some(sig)),
            _ => (),
        }
        // signum, code, context, handler; our saved registers; the sigcontext.
        let mut r = m.gdb.regs()?;
        let sp = get(&r, SP);
        let fp = (sp - (16 + 4 + REGS as u32 + 44)) & !3;
        let (state, context) = (fp + 16, fp + 16 + 4 + REGS as u32);
        let mut f: Vec<u8> = [sig, 0, context, a.handler, 7].iter().flat_map(|w| w.to_be_bytes()).collect();
        f.extend(r);
        for w in [0, p.mask[0], sp, get(&r, A6), state, get(&r, PC), get(&r, SR)].iter().chain(&p.mask) {
            f.extend(w.to_be_bytes());
        }
        if !m.write(fp, &f)? {
            return Ok(Some(4));
        }
        for i in 0..4 {
            p.mask[i] |= a.mask[i];
        }
        if a.flags & 0x10 == 0 {
            p.mask[(sig - 1) as usize / 32] |= 1 << ((sig - 1) % 32);
        }
        if a.flags & 4 != 0 {
            p.actions.remove(&sig);
        }
        set(&mut r, SP, fp);
        set(&mut r, PC, SIGCODE);
        m.gdb.set_regs(&r)?;
        Ok(None)
    }
    fn sigreturn(&mut self, m: &mut Machine, p: &mut Proc, r: &Regs) -> Result<(), String> {
        let bad = || "sigreturn: a bad context".to_string();
        let at = m.read(get(r, SP) + 4, 4)?.ok_or_else(bad)?;
        let c = m.read(u32::from_be_bytes(at.try_into().unwrap()), 44)?.ok_or_else(bad)?;
        let word = |i: usize| u32::from_be_bytes(c[4 * i..4 * i + 4].try_into().unwrap());
        let mut new = *r;
        if word(4) != 0 {
            let s = m.read(word(4), 4 + REGS as u32)?.ok_or_else(bad)?;
            if s[..4] != [0; 4] {
                new.copy_from_slice(&s[4..]);
            }
        }
        set(&mut new, SP, word(2));
        set(&mut new, A6, word(3));
        set(&mut new, PC, word(5));
        set(&mut new, SR, word(6) & 0x1f);
        p.mask = [word(7), word(8), word(9), word(10)];
        m.gdb.set_regs(&new)?;
        self.signals(m, p)?;
        Ok(())
    }
    fn call(&mut self, m: &mut Machine, p: &mut Proc, r: &mut Regs, until: Instant) -> Result<Did, String> {
        let sp = get(r, SP);
        let mut raw = vec![];
        for n in [48, 32, 16, 4] {
            if let Some(b) = m.read(sp.wrapping_add(4), n)? {
                raw = b;
                break;
            }
        }
        raw.resize(48, 0);
        let mut a: Vec<u32> = raw.chunks(4).map(|c| u32::from_be_bytes(c.try_into().unwrap())).collect();
        let mut nr = get(r, D0);
        if nr == 0 {
            nr = a.remove(0);
        } else if nr == 198 {
            // __syscall: the number is a 64-bit argument, its low half second.
            nr = a[1];
            a.drain(..2);
        }
        a.resize(8, 0);
        if std::env::var_os("KU68K_TRACE").is_some() {
            eprintln!("[{}] call {nr} ({:x}, {:x}, {:x}, {:x})", p.pid, a[0], a[1], a[2], a[3]);
        }
        Ok(match self.answer(nr, &a, m, p, r, until)? {
            Ok(d) => d,
            Err(e) => Did::Fail(e),
        })
    }
}

/// A string of the program.
fn text(m: &mut Machine, mut at: u32) -> Result<Result<Vec<u8>, u32>, String> {
    let mut s = vec![];
    loop {
        let n = 64.min(PAGE - at % PAGE);
        let Some(b) = m.read(at, n)? else { return Ok(Err(EFAULT)) };
        if let Some(end) = b.iter().position(|&c| c == 0) {
            s.extend(&b[..end]);
            return Ok(Ok(s));
        }
        s.extend(b);
        at += n;
        if s.len() > 65536 {
            return Ok(Err(E2BIG));
        }
    }
}
fn words(w: &[u32]) -> Vec<u8> {
    w.iter().flat_map(|w| w.to_be_bytes()).collect()
}
fn stat(x: &Meta) -> Vec<u8> {
    // struct stat of 1.6, 104 bytes: offsets as GCC lays it out.
    let mut s = vec![0; 104];
    let mut at = |o: usize, v: u32| s[o..o + 4].copy_from_slice(&v.to_be_bytes());
    for (o, v) in [(4, x.ino), (8, x.mode), (12, x.nlink), (28, x.mtime as u32), (36, x.mtime as u32), (44, x.mtime as u32)] {
        at(o, v);
    }
    at(56, (x.size >> 32) as u32);
    at(60, x.size as u32);
    at(68, x.size.div_ceil(512) as u32);
    at(72, 8192);
    s
}
fn off(hi: u32, lo: u32) -> u64 {
    (hi as u64) << 32 | lo as u64
}

macro_rules! ask {
    ($e:expr) => {
        match $e {
            Ok(v) => v,
            Err(e) => return Ok(Err(e)),
        }
    };
}
impl World {
    fn read_open(&mut self, o: &mut Open, n: usize, at: Option<u64>) -> Result<Result<Vec<u8>, u32>, String> {
        Ok(Ok(match o {
            Open::In => {
                let mut v = vec![0; n.min(1 << 16)];
                let got = ask!(self.stdin.read(&mut v).map_err(errno_of));
                v.truncate(got);
                v
            }
            Open::Null => vec![],
            Open::Mem { data, at: pos, .. } => {
                let d = data.borrow();
                let from = (at.unwrap_or(*pos).min(d.len() as u64)) as usize;
                let v = d[from..d.len().min(from + n)].to_vec();
                if at.is_none() {
                    *pos += v.len() as u64;
                }
                v
            }
            Open::Real { file, .. } => {
                let mut v = vec![0; n.min(1 << 24)];
                let got = match at {
                    Some(at) => std::os::unix::fs::FileExt::read_at(file, &mut v, at),
                    None => file.read(&mut v),
                };
                v.truncate(ask!(got.map_err(errno_of)));
                v
            }
            Open::Dir { .. } => return Ok(Err(EISDIR)),
            Open::PipeIn(q) => {
                let mut q = q.borrow_mut();
                if q.data.is_empty() && q.writers > 0 && n > 0 {
                    return Err("a read from a pipe whose writer cannot run: children run to their end first".into());
                }
                let n = n.min(q.data.len());
                q.data.drain(..n).collect()
            }
            _ => return Ok(Err(EBADF)),
        }))
    }
    fn write_open(&mut self, o: &mut Open, d: &[u8], at: Option<u64>) -> Result<u32, u32> {
        match o {
            Open::Out | Open::Err => {
                let err = matches!(o, Open::Err);
                if err { &mut self.err } else { &mut self.out }.extend(d);
                if self.echo {
                    let _ = if err { std::io::stderr().write_all(d) } else { std::io::stdout().write_all(d).and_then(|_| std::io::stdout().flush()) };
                }
            }
            Open::Null => (),
            Open::Mem { data, at: pos, append, .. } => {
                let mut f = data.borrow_mut();
                let from = at.unwrap_or(if *append { f.len() as u64 } else { *pos });
                let end = from.checked_add(d.len() as u64).filter(|&e| e < 1 << 28).ok_or(EINVAL)? as usize;
                if end > f.len() {
                    f.resize(end, 0);
                }
                f[from as usize..end].copy_from_slice(d);
                if at.is_none() {
                    *pos = end as u64;
                }
            }
            Open::Real { file, .. } => match at {
                Some(at) => std::os::unix::fs::FileExt::write_all_at(file, d, at).map_err(errno_of)?,
                None => file.write_all(d).map_err(errno_of)?,
            },
            Open::PipeOut(q) => {
                let mut q = q.borrow_mut();
                if q.readers == 0 {
                    return Err(EPIPE);
                }
                q.data.extend(d);
            }
            _ => return Err(EBADF),
        }
        Ok(d.len() as u32)
    }
    fn open_meta(&mut self, o: &Open) -> Result<Meta, u32> {
        match o {
            Open::In | Open::Out | Open::Err | Open::Null => Ok(Meta { mode: S_CHR | 0o620, size: 0, ino: 3, mtime: 0, nlink: 1 }),
            Open::PipeIn(q) | Open::PipeOut(q) => Ok(Meta { mode: S_FIFO | 0o600, size: q.borrow().data.len() as u64, ino: 5, mtime: 0, nlink: 1 }),
            Open::Mem { name, data, .. } => Ok(Meta { mode: S_REG | 0o755, size: data.borrow().len() as u64, ino: number(name), mtime: 0, nlink: 1 }),
            Open::Real { name, .. } | Open::Dir { name, .. } => self.fs.meta(name, true),
        }
    }
    fn answer(&mut self, nr: u32, a: &[u32], m: &mut Machine, p: &mut Proc, r: &mut Regs, until: Instant) -> Result<Result<Did, u32>, String> {
        let ok = |v| Ok(Ok(Did::Ok(v, None)));
        let fail = |e| Ok(Err(e));
        macro_rules! path {
            ($at:expr) => {
                normal(&p.cwd, &String::from_utf8_lossy(&ask!(text(m, $at)?)))
            };
        }
        macro_rules! give {
            ($at:expr, $data:expr) => {
                if !m.write($at, $data)? {
                    return Ok(Err(EFAULT));
                }
            };
        }
        macro_rules! take {
            ($at:expr, $n:expr) => {
                match m.read($at, $n)? {
                    Some(v) => v,
                    None => return Ok(Err(EFAULT)),
                }
            };
        }
        let long = |v: &[u8], i: usize| u32::from_be_bytes(v[i..i + 4].try_into().unwrap());
        match nr {
            1 => Ok(Ok(Did::Ends((a[0] & 255) << 8))),
            // fork, vfork: the child first.
            2 | 66 | 282 => {
                if self.parents.len() > 32 {
                    return fail(EAGAIN);
                }
                self.pid += 1;
                let mut up = *r;
                set(&mut up, D0, self.pid);
                set(&mut up, D1, 0);
                let sr = get(&up, SR) & !1;
                set(&mut up, SR, sr);
                let memory = if nr == 2 { Some(m.snapshot()?) } else { None };
                self.parents.push(Parent { proc: p.clone(), regs: up, memory, machine: None });
                (p.ppid, p.pid) = (p.pid, self.pid);
                p.ended.clear();
                p.pending.clear();
                // child_return sets d0 alone.
                Ok(Ok(Did::Ok(0, None)))
            }
            3 => {
                let h = ask!(p.fd(a[0]));
                let v = ask!(self.read_open(&mut h.borrow_mut(), a[2].min(1 << 24) as usize, None)?);
                give!(a[1], &v);
                ok(v.len() as u32)
            }
            4 => {
                let h = ask!(p.fd(a[0]));
                let d = take!(a[1], a[2].min(1 << 24));
                let n = ask!(self.write_open(&mut h.borrow_mut(), &d, None));
                ok(n)
            }
            5 => {
                let name = path!(a[0]);
                let o = match name.as_str() {
                    "dev/null" => Open::Null,
                    "dev/stdin" => Open::In,
                    "dev/stdout" => Open::Out,
                    "dev/stderr" => Open::Err,
                    _ => ask!(self.fs.open(&name, a[1], a[2] & !p.umask & 0o7777)),
                };
                ok(ask!(p.put(0, Rc::new(RefCell::new(o)))))
            }
            6 => {
                ask!(p.fd(a[0]));
                p.fds[a[0] as usize] = None;
                ok(0)
            }
            // wait4(pid, status, options, rusage)
            7 => {
                let want = a[0] as i32;
                let Some(i) = p.ended.iter().position(|c| want <= 0 || c.0 == want as u32) else { return fail(ECHILD) };
                let (pid, status) = p.ended.remove(i);
                if a[1] != 0 {
                    give!(a[1], &status.to_be_bytes());
                }
                if a[3] != 0 {
                    give!(a[3], &[0; 72]);
                }
                ok(pid)
            }
            10 | 137 => {
                let name = path!(a[0]);
                ask!(self.fs.unlink(&name, nr == 137));
                ok(0)
            }
            12 | 13 => {
                let name = if nr == 12 {
                    path!(a[0])
                } else {
                    match &*ask!(p.fd(a[0])).borrow() {
                        Open::Dir { name, .. } => name.clone(),
                        _ => return fail(ENOTDIR),
                    }
                };
                if ask!(self.fs.meta(&name, true)).mode & S_DIR == 0 {
                    return fail(ENOTDIR);
                }
                p.cwd = name;
                ok(0)
            }
            15 => {
                let name = path!(a[0]);
                ask!(self.fs.chmod(&name, a[1]));
                ok(0)
            }
            // Owners, times and the like: nothing is kept.
            16 | 34 | 36 | 75 | 82 | 95 | 96 | 123 | 124 | 131 | 138 | 147 | 181..=183 | 23 | 195 | 206 => ok(0),
            // break(new end)
            17 => {
                let up = |v: u32| v.checked_add(PAGE - 1).map(|v| v & !(PAGE - 1));
                let (Some(was), Some(now)) = (up(m.brk), up(a[0])) else { return fail(ENOMEM) };
                if now > MAPS || now < m.brk && now < 0x2000 {
                    return fail(ENOMEM);
                }
                if now > was {
                    m.map(was, now - was, 3)?;
                } else if now < was {
                    m.unmap(now, was - now)?;
                }
                m.brk = a[0];
                ok(0)
            }
            20 => Ok(Ok(Did::Ok(p.pid, Some(p.ppid)))),
            24 => Ok(Ok(Did::Ok(0, Some(0)))),
            25 | 43 | 47 | 305 => ok(0),
            39 => ok(p.ppid),
            33 => {
                let name = path!(a[0]);
                ask!(self.fs.meta(&name, true));
                ok(0)
            }
            37 => {
                if a[1] > 63 {
                    return fail(EINVAL);
                }
                // A waiting parent gets it when it goes on.
                let to = match a[0] {
                    0 => p,
                    n if n == p.pid => p,
                    n => match self.parents.iter_mut().find(|x| x.proc.pid == n) {
                        Some(x) => &mut x.proc,
                        None => return fail(ESRCH),
                    },
                };
                if a[1] != 0 {
                    to.pending.push(a[1]);
                }
                ok(0)
            }
            41 => {
                let h = ask!(p.fd(a[0]));
                ok(ask!(p.put(0, h)))
            }
            42 => {
                let q = Rc::new(RefCell::new(Pipe { readers: 1, writers: 1, ..Default::default() }));
                let i = ask!(p.put(0, Rc::new(RefCell::new(Open::PipeIn(q.clone())))));
                let o = ask!(p.put(0, Rc::new(RefCell::new(Open::PipeOut(q)))));
                Ok(Ok(Did::Ok(i, Some(o))))
            }
            54 => {
                let h = ask!(p.fd(a[0]));
                if !self.tty || !matches!(*h.borrow(), Open::In | Open::Out | Open::Err) {
                    return fail(ENOTTY);
                }
                match a[1] {
                    // TIOCGETA: 8-bit, echo and line editing.
                    0x402c7413 => {
                        let mut t = words(&[0x2b02, 3, 0x4b00, 0x5cb]);
                        t.resize(44, 0);
                        give!(a[2], &t);
                    }
                    0x40087468 => give!(a[2], &[0, 24, 0, 80, 0, 0, 0, 0]),
                    0x40047477 => give!(a[2], &p.pid.to_be_bytes()),
                    0x802c7414..=0x802c7416 => (),
                    _ => return fail(ENOTTY),
                }
                ok(0)
            }
            57 | 9 => fail(EACCES),
            // No network and no syslog.
            97 | 98 => fail(47),
            133 => fail(EBADF),
            // statfs, fstatfs: one file system, "ffs", of unknown size (fts asks its kind).
            157 | 158 => {
                if nr == 157 {
                    let name = path!(a[0]);
                    ask!(self.fs.meta(&name, true));
                } else {
                    ask!(p.fd(a[0]));
                }
                let mut v = vec![0; 256];
                v[4..8].copy_from_slice(&8192u32.to_be_bytes());
                v[60..63].copy_from_slice(b"ffs");
                give!(a[1], &v);
                ok(0)
            }
            58 => {
                let name = path!(a[0]);
                let Fs::Folder(root) = &self.fs else { return fail(EINVAL) };
                let to = ask!(std::fs::read_link(ask!(Fs::host(root, &name))).map_err(errno_of));
                let to = to.into_os_string().into_encoded_bytes();
                let n = to.len().min(a[2] as usize);
                give!(a[1], &to[..n]);
                ok(n as u32)
            }
            59 => {
                let name = path!(a[0]);
                let mut lists = [vec![], vec![]];
                for (k, list) in lists.iter_mut().enumerate() {
                    let mut at = a[1 + k];
                    while at != 0 {
                        let s = long(&take!(at, 4), 0);
                        if s == 0 {
                            break;
                        }
                        list.push(ask!(text(m, s)?));
                        if list.len() > 4096 {
                            return fail(E2BIG);
                        }
                        at += 4;
                    }
                }
                let mut image = ask!(self.fs.read(&name));
                let [mut argv, env] = lists;
                // A script: its interpreter, the one argument of that line, its name.
                if image.starts_with(b"#!") {
                    let line = String::from_utf8_lossy(image[2..].split(|&c| c == b'\n').next().unwrap_or_default()).into_owned();
                    let (prog, arg) = line.trim().split_once([' ', '\t']).unwrap_or((line.trim(), ""));
                    let mut new: Vec<Vec<u8>> = vec![prog.into()];
                    if !arg.trim().is_empty() {
                        new.push(arg.trim().into());
                    }
                    new.push(format!("/{name}").into_bytes());
                    new.extend(argv.drain(..).skip(1));
                    argv = new;
                    image = ask!(self.fs.read(&normal(&p.cwd, prog)));
                }
                let new = ask!(self.load(&image, &argv, &env, until)?);
                let old = std::mem::replace(m, new);
                // The parent may be waiting in the QEMU that is left.
                if let Some(up) = self.parents.last_mut()
                    && up.machine.is_none()
                {
                    up.machine = Some(old);
                }
                for f in &mut p.fds {
                    if f.as_ref().is_some_and(|f| f.1) {
                        *f = None;
                    }
                }
                p.actions.retain(|_, a| a.handler == 1);
                Ok(Ok(Did::Done))
            }
            60 => {
                let was = p.umask;
                p.umask = a[0] & 0o777;
                ok(was)
            }
            73 => {
                if a[0] % PAGE != 0 {
                    return fail(EINVAL);
                }
                m.unmap(a[0], a[1].div_ceil(PAGE) * PAGE)?;
                ok(0)
            }
            74 => {
                let from = a[0] & !(PAGE - 1);
                let len = (a[0] - from + a[1]).div_ceil(PAGE) * PAGE;
                if !(from..from + len).step_by(PAGE as usize).all(|x| m.pages.contains_key(&x)) {
                    return fail(ENOMEM);
                }
                m.protect(from, len, a[2] as u8 & 7)?;
                ok(0)
            }
            79 => {
                if a[0] > 0 {
                    give!(a[1], &[0; 4]);
                }
                ok(1)
            }
            81 | 207 | 286 => ok(p.pid),
            83 => {
                if a[2] != 0 {
                    give!(a[2], &[0; 16]);
                }
                ok(0)
            }
            90 => {
                let h = ask!(p.fd(a[0]));
                if a[1] >= 256 {
                    return fail(EBADF);
                }
                if a[0] != a[1] {
                    if a[1] as usize >= p.fds.len() {
                        p.fds.resize(a[1] as usize + 1, None);
                    }
                    p.fds[a[1] as usize] = Some((h, false));
                }
                ok(a[1])
            }
            92 => {
                let h = ask!(p.fd(a[0]));
                match a[1] {
                    0 => ok(ask!(p.put(a[2].min(256) as usize, h))),
                    1 => ok(p.fds[a[0] as usize].as_ref().unwrap().1 as u32),
                    2 => {
                        p.fds[a[0] as usize].as_mut().unwrap().1 = a[2] & 1 != 0;
                        ok(0)
                    }
                    3 => ok(match &*h.borrow() {
                        Open::In | Open::PipeIn(_) | Open::Dir { .. } => 0,
                        Open::Out | Open::Err | Open::PipeOut(_) => 1,
                        _ => 2,
                    }),
                    4 => ok(0),
                    _ => fail(EINVAL),
                }
            }
            // select, poll: whatever is asked about is ready.
            93 => ok(a[0].min(1)),
            116 => {
                let t = SystemTime::now().duration_since(UNIX_EPOCH).unwrap_or_default();
                if a[0] != 0 {
                    give!(a[0], &words(&[t.as_secs() as u32, t.subsec_micros()]));
                }
                if a[1] != 0 {
                    give!(a[1], &[0; 8]);
                }
                ok(0)
            }
            117 => {
                give!(a[1], &[0; 72]);
                ok(0)
            }
            120 | 121 => {
                let h = ask!(p.fd(a[0]));
                if a[2] > 1024 {
                    return fail(EINVAL);
                }
                let v = take!(a[1], 8 * a[2]);
                let mut total = 0;
                for i in v.chunks(8) {
                    let (at, n) = (long(i, 0), long(i, 4).min(1 << 24));
                    if nr == 121 {
                        let d = take!(at, n);
                        total += ask!(self.write_open(&mut h.borrow_mut(), &d, None));
                    } else {
                        let d = ask!(self.read_open(&mut h.borrow_mut(), n as usize, None)?);
                        give!(at, &d);
                        total += d.len() as u32;
                        if d.len() < n as usize {
                            break;
                        }
                    }
                }
                ok(total)
            }
            128 | 270 => {
                let (from, to) = (path!(a[0]), path!(a[1]));
                ask!(self.fs.rename(&from, &to));
                ok(0)
            }
            136 => {
                let name = path!(a[0]);
                ask!(self.fs.mkdir(&name));
                ok(0)
            }
            // pread, pwrite(fd, buf, n, pad, offset)
            173 | 174 => {
                let h = ask!(p.fd(a[0]));
                let at = off(a[4], a[5]);
                if matches!(*h.borrow(), Open::PipeIn(_) | Open::PipeOut(_)) {
                    return fail(ESPIPE);
                }
                if nr == 173 {
                    let v = ask!(self.read_open(&mut h.borrow_mut(), a[2].min(1 << 24) as usize, Some(at))?);
                    give!(a[1], &v);
                    ok(v.len() as u32)
                } else {
                    let d = take!(a[1], a[2].min(1 << 24));
                    ok(ask!(self.write_open(&mut h.borrow_mut(), &d, Some(at))))
                }
            }
            194 => {
                let n = match a[0] {
                    3 => STACK,
                    2 => MAPS,
                    8 => 256,
                    _ => 0x7fffffff,
                };
                give!(a[1], &words(&[0, n, 0, n]));
                ok(0)
            }
            // mmap(addr, len, prot, flags, fd, pad, offset)
            197 => {
                let (len, prot, flags) = (a[1], a[2] as u8 & 7, a[3]);
                // Nothing to map is no mistake: ld.elf_so asks it for a bss of no pages.
                if len == 0 {
                    return ok(a[0]);
                }
                let Some(size) = len.checked_add(PAGE - 1).map(|n| n & !(PAGE - 1)).filter(|&n| n > 0 && n <= 1 << 28) else { return fail(EINVAL) };
                let data = if flags & 0x1000 != 0 {
                    vec![]
                } else {
                    let h = ask!(p.fd(a[4]));
                    ask!(self.read_open(&mut h.borrow_mut(), len as usize, Some(off(a[6], a[7])))?)
                };
                let free = |m: &Machine, at: u32| at.checked_add(size).is_some_and(|e| at >= PAGE && e <= TOP - STACK && m.pages.range(at..e).next().is_none());
                let at = if flags & 0x10 != 0 {
                    if a[0] % PAGE != 0 || a[0].checked_add(size).is_none_or(|e| e > TOP - STACK) {
                        return fail(EINVAL);
                    }
                    a[0]
                } else if a[0] % PAGE == 0 && free(m, a[0]) {
                    a[0]
                } else {
                    let mut at = MAPS;
                    while !free(m, at) {
                        match m.pages.range(at..).next() {
                            Some((&used, _)) if at < TOP - STACK - size => at = used + PAGE,
                            _ => return fail(ENOMEM),
                        }
                    }
                    at
                };
                m.map(at, size, 3)?;
                if prot & 4 != 0 && !data.is_empty() {
                    m.write_code(at, &data)?;
                } else if !m.write(at, &data)? {
                    return fail(EFAULT);
                }
                m.protect(at, size, prot)?;
                ok(at)
            }
            // lseek(fd, pad, offset, whence)
            199 => {
                let h = ask!(p.fd(a[0]));
                let (by, whence) = (off(a[2], a[3]) as i64, a[4]);
                let size = ask!(self.open_meta(&h.borrow())).size as i64;
                let to = match &mut *h.borrow_mut() {
                    Open::Mem { at, .. } => {
                        let to = match whence {
                            0 => by,
                            1 => *at as i64 + by,
                            2 => size + by,
                            _ => -1,
                        };
                        if to < 0 {
                            return fail(EINVAL);
                        }
                        *at = to as u64;
                        to as u64
                    }
                    Open::Real { file, .. } => {
                        let from = match whence {
                            0 => SeekFrom::Start(by as u64),
                            1 => SeekFrom::Current(by),
                            2 => SeekFrom::End(by),
                            _ => return fail(EINVAL),
                        };
                        ask!(file.seek(from).map_err(errno_of))
                    }
                    // The position in a directory counts its entries.
                    Open::Dir { at, .. } => {
                        match whence {
                            0 => *at = by as usize,
                            1 => *at = (*at as i64 + by) as usize,
                            _ => return fail(EINVAL),
                        }
                        *at as u64
                    }
                    Open::PipeIn(_) | Open::PipeOut(_) => return fail(ESPIPE),
                    _ => 0,
                };
                Ok(Ok(Did::Ok((to >> 32) as u32, Some(to as u32))))
            }
            // truncate(path, pad, length), ftruncate(fd, pad, length)
            200 | 201 => {
                let h = if nr == 200 {
                    let name = path!(a[0]);
                    Rc::new(RefCell::new(ask!(self.fs.open(&name, 1, 0))))
                } else {
                    ask!(p.fd(a[0]))
                };
                let n = off(a[2], a[3]);
                if n > 1 << 28 {
                    return fail(EINVAL);
                }
                match &mut *h.borrow_mut() {
                    Open::Mem { data, .. } => data.borrow_mut().resize(n as usize, 0),
                    Open::Real { file, .. } => ask!(file.set_len(n).map_err(errno_of)),
                    _ => return fail(EINVAL),
                }
                ok(0)
            }
            // __sysctl(name, namelen, old, oldlenp, new, newlen)
            202 => {
                let mib = take!(a[0], 8);
                let n = |v: u32| v.to_be_bytes().to_vec();
                let s = |v: &str| [v.as_bytes(), b"\0"].concat();
                let v = match (long(&mib, 0), long(&mib, 4)) {
                    (1, 1) => s("NetBSD"),
                    (1, 2) => s("1.6.2"),
                    (1, 3) => n(106020000),
                    (1, 8) => n(256 * 1024),
                    (1, 10) => s("ku68k"),
                    (6, 1) => s("nano68k"),
                    (6, 3) => n(1),
                    (6, 4) => n(4321),
                    (6, 5 | 6) => n(32 << 20),
                    (6, 7) => n(PAGE),
                    (6, 10) => s("m68k"),
                    (8, 1) => s("/usr/bin:/bin:/usr/sbin:/sbin"),
                    (x, y) => return Err(format!("sysctl {x}.{y} is not imitated")),
                };
                if a[3] == 0 {
                    return ok(0);
                }
                let room = long(&take!(a[3], 4), 0) as usize;
                if a[2] != 0 {
                    if room < v.len() {
                        return fail(ENOMEM);
                    }
                    give!(a[2], &v);
                }
                give!(a[3], &(v.len() as u32).to_be_bytes());
                ok(0)
            }
            209 => ok(a[1]),
            232 => {
                let t = SystemTime::now().duration_since(UNIX_EPOCH).unwrap_or_default();
                give!(a[1], &words(&[t.as_secs() as u32, t.subsec_nanos()]));
                ok(0)
            }
            240 => ok(0),
            // getdents(fd, buf, n): struct dirent {fileno, reclen, type, namlen, name}.
            272 => {
                let h = ask!(p.fd(a[0]));
                let mut o = h.borrow_mut();
                let Open::Dir { name, entries, at } = &mut *o else { return fail(EINVAL) };
                let mut v = vec![];
                while let Some((e, mode)) = entries.get(*at) {
                    let size = (8 + e.len() + 1 + 3) & !3;
                    if v.len() + size > a[2] as usize {
                        break;
                    }
                    let kind = (mode >> 12) as u8;
                    v.extend(number(&normal(name, e)).to_be_bytes());
                    v.extend((size as u16).to_be_bytes());
                    v.extend([kind, e.len() as u8]);
                    v.extend(e.bytes());
                    v.resize(v.len() + size - 8 - e.len(), 0);
                    *at += 1;
                }
                if v.is_empty() && *at < entries.len() {
                    return fail(EINVAL);
                }
                give!(a[1], &v);
                ok(v.len() as u32)
            }
            278 | 280 => {
                let name = path!(a[0]);
                let x = if name == "dev/null" {
                    Meta { mode: S_CHR | 0o666, size: 0, ino: 3, mtime: 0, nlink: 1 }
                } else {
                    ask!(self.fs.meta(&name, nr == 278))
                };
                give!(a[1], &stat(&x));
                ok(0)
            }
            279 => {
                let h = ask!(p.fd(a[0]));
                let x = ask!(self.open_meta(&h.borrow()));
                give!(a[1], &stat(&x));
                ok(0)
            }
            281 => ok(0),
            // __sigaction14(signal, new, old): handler, mask, flags.
            291 => {
                if a[0] == 0 || a[0] > 63 || a[1] != 0 && matches!(a[0], 9 | 17) {
                    return fail(EINVAL);
                }
                let was = p.actions.get(&a[0]).copied().unwrap_or_default();
                if a[1] != 0 {
                    let v = take!(a[1], 24);
                    p.actions.insert(a[0], Action { handler: long(&v, 0), mask: [long(&v, 4), long(&v, 8), long(&v, 12), long(&v, 16)], flags: long(&v, 20) });
                }
                if a[2] != 0 {
                    give!(a[2], &words(&[was.handler, was.mask[0], was.mask[1], was.mask[2], was.mask[3], was.flags]));
                }
                ok(0)
            }
            292 => {
                let mut v = [0u32; 4];
                for &s in &p.pending {
                    v[(s - 1) as usize / 32] |= 1 << ((s - 1) % 32);
                }
                give!(a[0], &words(&v));
                ok(0)
            }
            293 => {
                let was = p.mask;
                if a[1] != 0 {
                    let v = take!(a[1], 16);
                    for i in 0..4 {
                        let set = long(&v, 4 * i);
                        match a[0] {
                            1 => p.mask[i] |= set,
                            2 => p.mask[i] &= !set,
                            3 => p.mask[i] = set,
                            _ => return fail(EINVAL),
                        }
                    }
                }
                if a[2] != 0 {
                    give!(a[2], &words(&was));
                }
                ok(0)
            }
            // __sigsuspend14: every child has ended already, so only SIGCHLD can be waited for.
            294 => {
                if p.ended.is_empty() {
                    return Err("sigsuspend with nothing to come".into());
                }
                fail(4)
            }
            296 => {
                let s = [b"/", p.cwd.as_bytes(), b"\0"].concat();
                if s.len() > a[1] as usize {
                    return fail(ERANGE);
                }
                give!(a[0], &s);
                ok(s.len() as u32)
            }
            _ => Err(format!("system call {nr} is not imitated (arguments {:x}, {:x}, {:x})", a[0], a[1], a[2])),
        }
    }
}
