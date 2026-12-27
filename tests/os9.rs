//! OS-9 is not a target yet. This shows that the way FUZIX is reached fits it too: the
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
const LOW: &str = "unsafe
extern fn open(name: *u8, how: u8) -> Result<u8, u8>
extern fn read(path: u8, to: *u8, n: u16) -> Result<u16, u8>
extern fn seek(path: u8, at: u32)
extern fn close(path: u8)
pub own struct File { path: u8 } drop end
pub fn start(name: *u8) -> Result<File, u8> { match open(name, 1) { Ok(p) => return Ok(File(p)), Err(e) => return Err(e) } }
pub fn get(f: &File, to: []mut u8) -> Result<u16, u8> { return read(f.path, &to[0], to.len) }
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
            loop { match low.get(&f, &buf) {
                Ok(k) => { if k == 0 { break }
                    n += k * 1000 + u16(buf[0]) }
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
