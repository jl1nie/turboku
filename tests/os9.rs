//! OS-9 is not a target of the compiler. This shows that the way FUZIX is reached fits it too: the
//! same public functions, with other assembly text behind them. Calls are answered as the
//! OS-9 manual says: `swi2` and the number behind it, values in registers, carry and B
//! for mistakes. (Position-independent code and variables behind U are another matter.)
use ku::codegen::{Inline, Options};
use ku::modules::{self, Places};
use rs6809::{Bus, Cpu};
use std::fs;

const LOW_S: &str = "
; X: name, B: how -> Result<u8, u8>, two bytes: which one in A, the value in B
open:   tfr b,a
        swi2
        fcb $84
        bcs 1f
        tfr a,b
        clra
        rts
1:      lda #1
        rts
close:  tfr b,a
        swi2
        fcb $8f
        rts
; B: path, X: where, the count on the stack. The end of a file is a mistake (211) there.
read:   pshs y
        ldy 4,s
        tfr b,a
        swi2
        fcb $89
        bcs 1f
        tfr y,x
2:      clrb
        puls y,pc
1:      ldx #0
        cmpb #211
        beq 2b
        exg a,b
        tfr d,x
        ldb #1
        puls y,pc
; B: path, X: low half of the place, the high half on the stack. OS-9 wants X:U.
seek:   pshs u
        tfr b,a
        tfr x,u
        ldx 4,s
        swi2
        fcb $88
        puls u,pc
";
const LOW: &str = "unsafe extern fn open(name: *u8, how: u8) -> Result<u8, u8>
unsafe extern fn read(path: u8, to: *u8, n: usize) -> Result<usize, u8>
unsafe extern safe fn seek(path: u8, at: u32)
unsafe extern safe fn close(path: u8)
pub own struct File { path: u8 } drop end
pub fn start(name: []u8) -> Result<File, u8> { match unsafe { open(&name[0] as *u8, 1) } { Ok(p) => return Ok(File(p)), Err(e) => return Err(e) } }
pub fn get(f: &File, to: []mut u8) -> Result<usize, u8> { return unsafe { read(f.path, &to[0] as *u8, to.len) } }
pub fn go(f: &File, at: u32) { seek(f.path, at) }
pub fn end(f: File) { let File(p) = f
 close(p) }
";
const MAIN: &str = "
use low
var buf: [4]u8
fn f() -> u16 {
    var n: u16 = 0
    match low.start(\"none\") { Ok(f) => low.end(f), Err(e) => n = u16(e) }
    match low.start(\"data\") {
        Ok(f) => {
            low.go(&f, 0x10002)
            loop { match low.get(&f, &mut buf) {
                Ok(k) => { if k == 0 { break }
                    n += u16(k) * 1000 + u16(buf[0]) }
                Err(_) => n += 1
            } }
            low.end(f)
        }
        Err(_) => n = 1
    }
    return n
}
";
#[test]
fn the_same_way_in() {
    let d = std::env::temp_dir().join(format!("ku-os9-{}", std::process::id()));
    fs::create_dir_all(&d).unwrap();
    fs::write(d.join("low.ku"), LOW).unwrap();
    fs::write(d.join("low.s"), LOW_S).unwrap();
    let t = &ku::project::TARGETS[0];
    let p = ku::check(&modules::load("main.ku", MAIN, &Places { dirs: vec![d.clone()], target: t.files, ..Default::default() }).unwrap()).unwrap();
    fs::remove_dir_all(&d).unwrap();
    for o in [Options::default(), Options { inline: Inline::Off, ..Options::default() }, Options { search: false, ..Options::default() }, Options { size: 30.0, ..Options::default() }] {
        let i = ku::link::build(&p, &o, t).unwrap();
        let mut m = ku::run::load(&i);
        let mut c = Cpu::default();
        (c.s, c.y, c.u, c.pc) = (0xfdfe, 0x5a5a, 0xa5a5, i.syms["f"]);
        m.write16(0xfdfe, 0xfff0);
        // SWI2 goes to an RTI that comes after the answer.
        m.write16(0xfff4, 0xff00);
        m.write(0xff00, 0x3b);
        let (file, mut at, mut closed) = (b"0123456", 0x10000, 0);
        while c.pc != 0xfff0 {
            if c.pc == 0xff00 {
                // On the stack: CC, A, B, DP, X, Y, U, PC.
                let s = c.s;
                let (pc, x, y, u) = (m.read16(s + 10), m.read16(s + 4), m.read16(s + 6), m.read16(s + 8));
                let n = m.read(pc);
                m.write16(s + 10, pc + 1);
                let a = m.read(s + 1);
                let mut wrong = 0;
                match n {
                    0x84 => if m.read(x) == b'd' { m.write(s + 1, 5) } else { wrong = 216 },
                    0x88 => at = (x as usize) << 16 | u as usize,
                    0x89 => {
                        assert_eq!(a, 5);
                        let from = &file[(at - 0x10000).min(7)..];
                        let k = from.len().min(y as usize);
                        for (n, b) in from[..k].iter().enumerate() { m.write(x + n as u16, *b) }
                        at += k;
                        m.write16(s + 6, k as u16);
                        if k == 0 { wrong = 211 }
                    }
                    0x8f => closed += 1,
                    _ => panic!("call {n:x}"),
                }
                let cc = m.read(s);
                m.write(s, if wrong != 0 { cc | 1 } else { cc & !1 });
                if wrong != 0 { m.write(s + 2, wrong) }
            }
            c.step(&mut m).unwrap();
            assert!(c.cycles < 100_000)
        }
        // 216, then "2345" and "6".
        assert_eq!((c.d(), closed), (216 + 4000 + b'2' as u16 + 1000 + b'6' as u16, 1));
        assert_eq!((c.y, c.u, c.s), (0x5a5a, 0xa5a5, 0xfe00))
    }
}

// ---- kur, which runs programs for FUZIX: OS9.md ----
/// The check that OS-9 makes over all of a module, with its CRC: always the same then.
fn crc(m: &[u8]) -> u32 {
    m.iter().fold(0xffffff, |c, b| {
        (0..8).fold(c ^ (*b as u32) << 16, |c, _| if c & 0x800000 != 0 { c << 1 ^ 0x800063 } else { c << 1 } & 0xffffff)
    })
}
#[test]
fn the_modules_are_what_os9_takes() {
    for name in ["kur", "ku", "tku"] {
        let m = ku::os9::module(name).unwrap();
        let word = |k: usize| u16::from_be_bytes([m[k], m[k + 1]]) as usize;
        assert_eq!((word(0), word(2)), (0x87cd, m.len()));
        assert!(m.len() <= 0x1e00, "it has to fit below $FE00");
        assert_eq!(m[..9].iter().fold(0, |a, b| a ^ b), 0xff);
        assert_eq!(word(11), 0xe000);
        let n = &m[word(4)..][..name.len()];
        assert_eq!(n.iter().map(|b| (b & 0x7f) as char).collect::<String>(), name);
        assert!(n[n.len() - 1] & 0x80 != 0 && n[..n.len() - 1].iter().all(|b| b & 0x80 == 0));
        assert_eq!(crc(&m), 0x800fe3);
    }
    // With a program in it: how much memory is left depends on how long it is.
    for (n, bss, high) in [(100, 0xd900u16, Some(0xe000)), (100, 0xdb00, None), (0x1200, 0, Some(0xc000)), (0x2e00, 0x8d00, Some(0xc000)), (0x2e00, 0x8d01, None), (0x4c00, 10, Some(0xa000)), (0xc000, 0, None)] {
        let mut p = vec![0x12; n];
        p[..14].copy_from_slice(&[0x80, 0xa8, 4, 0, 1, 0, (n >> 8) as u8, n as u8, 0, 0, (bss >> 8) as u8, bss as u8, 1, 0]);
        let m = ku::os9::with("prog", &p).unwrap();
        assert_eq!(m.is_some(), high.is_some(), "{n} {bss}");
        let (Some(m), Some(high)) = (m, high) else { continue };
        let word = |k: usize| u16::from_be_bytes([m[k], m[k + 1]]) as usize;
        assert_eq!((word(0), word(2), word(11)), (0x87cd, m.len(), high));
        assert!(high + m.len() <= 0xfe00);
        assert_eq!(m[..9].iter().fold(0, |a, b| a ^ b), 0xff);
        assert_eq!(m[word(4)..m.len() - 3], *b"pro\xe7");
        assert_eq!((m[13], &m[word(14)..word(4)]), (0, &p[..]));
        assert_eq!(crc(&m), 0x800fe3);
    }
    assert!(ku::os9::module("").is_err() && ku::os9::module("a/b").is_err());
}
/// On the real NitrOS-9. KU_OS9: what demo/os9.sh made; KU_RS6809: the folder of rs6809 with
/// its program and its starter kit. Without them there is nothing to run it on.
#[test]
fn calls_on_nitros9() {
    let (Ok(image), Ok(rs)) = (std::env::var("KU_OS9"), std::env::var("KU_RS6809")) else {
        eprintln!("not run: KU_OS9 and KU_RS6809 are not set");
        return;
    };
    let script = std::env::temp_dir().join(format!("ku-os9-{}.tsv", std::process::id()));
    let lines = ["chd /d1/tests", "ku -O2 calls.ku", "ku -O2 /d1/examples/hello.ku", "/d1/tests/calls a \"b c\"", "kur hello", "ku -k /d1/examples/hello.ku", "kur hello", "kur nothing", "echo ALL-DONE"];
    fs::write(&script, "Time ?\t2026/12/28 10:00:00\n".to_string() + &lines.map(|l| format!("OS9:\t{l}\n")).concat()).unwrap();
    let out = std::process::Command::new(format!("{rs}/target/release/rs6809"))
        .args(["--rom", &format!("{rs}/reference/nitros9-basic09-starter-kit/nitros9-runtime/6809M.bin"), "--disk", &image])
        .args(["--volatile-disk", "--ram-kb", "1024", "--boot", "--until", "\r\nALL-DONE\r\n", "--max-cycles", "20000000000", "--script"])
        .arg(&script)
        .stdin(std::process::Stdio::null())
        .output()
        .unwrap();
    fs::remove_file(&script).unwrap();
    let said = String::from_utf8_lossy(&out.stdout).replace('\r', "");
    assert!(out.status.success(), "{said}");
    assert!(!said.contains("BAD"), "{said}");
    // In one file with kur: started by calls, and by kur. And without it.
    assert_eq!(said.matches("Hello, 6809!\n").count(), 3, "{said}");
    assert_eq!(said.matches("; with kur ").count(), 2, "{said}");
    for s in [
        "<calls><a><b c>\npid is there: true\nat 11\n16: abXYefghij\nmore\nend 0\n5: more\n",
        "one.txt: mode 8124 size 16 links 1",
        "rename 0\none.txt: no such file\na-longer-name.txt: mode 81B6 size 16",
        "rename over 0\nother: mode 81B6 size 16",
        "folder true false there true false\n[..][.][in]\nunlink 0\nunlink 0\nother: no such file\n6: l1\nl2\nback on the screen\nout: mode 81B6 size 14",
        "memory true\nHello, 6809!\n",
        "code 0 signal 0\nheard 107 bytes, code 0\ncannot start it\nnot there: 127\ndone\n",
        "ERROR #216",
    ] {
        assert!(said.contains(s), "{s:?} is not in\n{said}");
    }
}
