//! Programs on the m68k that have to do with the system: the terminal, other programs, folders,
//! projects, and functions in assembly.
use ku::m68k::build::Image;
use ku::m68k::run::{Disk, End, World, available};
use ku::project::{self, Built, Project};
use ku::screen::Screen;
use std::cell::RefCell;
use std::collections::{BTreeMap, VecDeque};
use std::path::Path;
use std::rc::Rc;
#[path = "common/m68k.rs"]
#[allow(dead_code)]
mod m68k;

fn home() -> &'static Path { Path::new(env!("CARGO_MANIFEST_DIR")) }
fn netbsd() -> &'static project::Target { project::target("netbsd").unwrap() }
fn made(src: &str) -> Image {
    let p = ku::modules::load("main.ku", src, &ku::modules::Places { target: netbsd().files, ..Default::default() }).map_err(|e| e.to_string()).and_then(|m| project::checked(&m, &Default::default(), netbsd()));
    let Built::Elf(i) = p.and_then(|p| project::make(&p, &Default::default(), netbsd())).unwrap() else { unreachable!() };
    i
}
fn project_of(d: &str) -> Image {
    let Built::Elf(i) = Project::open_for(&home().join(d), Some(netbsd())).unwrap().made(&Default::default()).unwrap() else { unreachable!() };
    i
}
/// Each part comes for a read of its own; nothing in between, as when the time is over.
struct Keys(Rc<RefCell<VecDeque<Vec<u8>>>>);
impl std::io::Read for Keys {
    fn read(&mut self, to: &mut [u8]) -> std::io::Result<usize> {
        let mut l = self.0.borrow_mut();
        let Some(k) = l.pop_front() else { return Err(std::io::ErrorKind::Other.into()) };
        to[..k.len()].copy_from_slice(&k);
        Ok(k.len())
    }
}
/// What the screen shows at the end, the files, and the number.
fn play(i: &Image, files: &[(&str, &str)], args: &[&str], keys: &[&str]) -> (String, World, End) {
    let d: BTreeMap<String, Vec<u8>> = files.iter().map(|(n, t)| (n.to_string(), t.as_bytes().to_vec())).collect();
    let mut w = World::new(Disk::Memory(d), b"");
    w.tty = true;
    w.stdin = Box::new(Keys(Rc::new(RefCell::new(keys.iter().flat_map(|k| [k.as_bytes().to_vec(), vec![]]).collect()))));
    let e = w.run(&i.elf, args, &[]).unwrap();
    let mut s = Screen::default();
    // What stands there before it is cleared for the end.
    let at = w.out.windows(7).rposition(|x| x == b"\x1b[H\x1b[2J").unwrap();
    s.put(&w.out[..at]);
    assert!(s.wrong.is_empty(), "{:?}", s.wrong);
    (s.text(true), w, e)
}
#[test]
fn on_the_screen() {
    if !available() { return }
    let i = made(&std::fs::read_to_string(home().join("examples/reversi.ku")).unwrap());
    let (s, _, e) = play(&i, &[], &["reversi"], &["+", "-", "\r", "n", "\x1b[C", "q"]);
    assert_eq!(e, End::Exit(0));
    assert!(s.contains("you 2   computer 2") && s.contains("looks 3 moves ahead"), "{s}");
    // The editor: three lines down, some text, and F2 saves. It has to look as on the 6809.
    let keys = ["\x1b[B", "\x1b[B", "\x1b[B", "    con.write(\"Hi\")", "\r", "\x1bOQ", "\x1bx"];
    let hello = "use con\n\nfn main() {\n}\n";
    let (s, w, e) = play(&project_of("tku"), &[("hello.ku", hello)], &["tku", "hello.ku"], &keys);
    assert_eq!(e, End::Exit(0));
    let (old_s, old) = on_6809(&[("hello.ku", hello)], &keys);
    assert_eq!(w.file("hello.ku").unwrap(), old);
    assert_eq!(s, old_s)
}
/// The same with the editor for FUZIX: the screen before the last key, and hello.ku at the end.
fn on_6809(files: &[(&str, &str)], keys: &[&str]) -> (String, Vec<u8>) {
    use ku::fuzix::{Disk, Tty, World};
    // As tests/tku.rs makes it: otherwise there is no room for it.
    let small = ku::codegen::Options { inline: ku::codegen::Inline::Off, size: 30.0, ..Default::default() };
    let i = ku::link::Image::fuzix(Project::open(&home().join("tku")).unwrap().build(&small).unwrap().code);
    let mut d: BTreeMap<String, Vec<u8>> = files.iter().map(|(n, t)| (n.to_string(), t.as_bytes().to_vec())).collect();
    d.insert("tku".into(), i.code.clone());
    let mut w = World::new(Disk::Memory(d), b"");
    w.tty = Some(Tty::new(&keys.iter().map(|k| k.as_bytes()).collect::<Vec<_>>()));
    assert_eq!(w.run(&i, None, &["tku", "hello.ku"], 30_000_000_000).unwrap().b, 0);
    let s = w.tty.unwrap().shots.last().unwrap().text(true);
    let Disk::Memory(mut d) = w.disk else { unreachable!() };
    (s, d.remove("hello.ku").unwrap())
}
#[test]
fn chip8() {
    if !available() { return }
    let i = made(&std::fs::read_to_string(home().join("examples/chip8.ku")).unwrap());
    // 7 + 5, once more if it is 12, and the digit 8 on the screen: 14 points.
    let code: Vec<u8> = [0x6107u16, 0x7105, 0x310c, 0x0000, 0x6008, 0xf029, 0x6205, 0xd225, 0x1210].iter().flat_map(|w| w.to_be_bytes()).collect();
    let mut w = World::new(Disk::Memory([("all".to_string(), code)].into()), b"");
    assert_eq!(w.run(&i.elf, &["chip8", "-t", "all"], &[]).unwrap(), End::Exit(0), "{}", String::from_utf8_lossy(&w.out));
    assert!(String::from_utf8_lossy(&w.out).contains("\n16 points are on\n"), "{}", String::from_utf8_lossy(&w.out))
}
/// `os.execv`, and the arguments of a program.
#[test]
fn another_program() {
    if !available() { return }
    let i = made("use os
use con
var all: [300][]u8
fn main(args: [][]u8) -> u8 {
    if args.len != 2 {
        print(\"{args.len}{args[args.len - 1]}{args[1].len}\")
        return 0
    }
    var n: usize = 0
    for c in args[1] { n = n * 10 + usize(c - '0') }
    for i in 0..n { all[i] = \"a\" }
    all[0] = args[0]
    all[n - 1] = \"z\"
    if let Err(e) = os.execv(\"t\", all[..n]) { con.write(os.strerror(e)) }
    return 1
}");
    for (n, said) in [("3", "3z1"), ("256", "256z1"), ("257", "that is too much to give to a program")] {
        let mut w = World::new(Disk::Memory([("t".to_string(), i.elf.clone())].into()), b"");
        w.run(&i.elf, &["t", n], &[("A=B")]).unwrap();
        assert_eq!(String::from_utf8_lossy(&w.out), said)
    }
}
#[test]
fn projects() {
    if !available() { return }
    for d in ["words", "ring", "slope"] {
        let p = Project::open_for(&home().join("examples").join(d), Some(netbsd())).unwrap();
        for (n, ok, said) in p.test(&Default::default()).unwrap() { assert!(ok, "{d} {n}: {said}") }
    }
}
/// name.m68k.s stands beside name.s; registers and results as in docs/ja/M68K-KU.md.
#[test]
fn assembly() {
    if !available() { return }
    let d = std::env::temp_dir().join(format!("ku-m68k-s-{}", std::process::id()));
    std::fs::create_dir_all(d.join("src")).unwrap();
    let put = |n: &str, t: &str| std::fs::write(d.join(n), t).unwrap();
    put("ku.toml", "name = \"t\"\ntarget = \"fuzix\"\n");
    put("src/low.ku", "pub struct P { a: u8, b: u32, c: u16 }\npub unsafe extern safe fn sum(a: u8, p: *u8, b: u32, s: []u8, c: i16) -> u32\npub unsafe extern safe fn half(n: u16) -> Option<u16>\npub unsafe extern safe fn rest(s: []u8) -> []u8\npub unsafe extern safe fn three(p: &P) -> P\n");
    put("src/low.s", "sum: rts\n");
    put("src/low.m68k.s", "\
| d0 a, a0 p, d1 b, a1 and 4(sp) s, 8(sp) c
sum:    and.l   #0xff,%d0
        add.l   %d1,%d0
        moveq.l #0,%d1
        move.b  (%a0),%d1
        add.l   %d1,%d0
        move.b  (%a1),%d1
        add.l   %d1,%d0
        add.l   (4,%sp),%d0
        move.w  (10,%sp),%d1
        ext.l   %d1
        add.l   %d1,%d0
        rts
half:   moveq.l #0,%d1          | None
        btst    #0,%d0
        bne     1f
        and.l   #0xffff,%d0
        lsr.l   #1,%d0
        moveq.l #1,%d1          | Some
1:      rts
rest:   addq.l  #1,%a0
        subq.l  #1,%d0
        rts
| a struct comes back where a1 says
three:  move.b  (%a0),(%a1)
        move.l  (2,%a0),%d0
        addq.l  #1,%d0
        move.l  %d0,(2,%a1)
        move.w  (6,%a0),(6,%a1)
        rts
");
    put("src/main.ku", "use low\nfn main() {\n let s = \"abc\"\n let p = low.P(1, 70000, 3)\n let q = low.three(&p)\n print(\"{low.sum(200, &s[1] as *u8, 100000, s, -5)} {low.rest(s)} {q.a} {q.b} {q.c}\")\n for i in 4..6 { match low.half(i) { Some(n) => print(\" {n}\"), None => print(\" none\") } }\n}\n");
    let p = Project::open_for(&d, Some(netbsd())).unwrap().made(&Default::default());
    std::fs::remove_dir_all(&d).unwrap();
    assert_eq!(m68k::ran(p.unwrap().bytes(), &["t"]), Ok((0, format!("{} bc 1 70001 3 2 none", 200 + 98 + 100000 + 97 + 3 - 5))))
}
