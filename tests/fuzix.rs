//! Programs for FUZIX, with its system calls imitated, and functions written in assembly.
use ku::codegen::{Inline, Options};
use ku::fuzix::{Disk, World};
use ku::link::Image;
use ku::modules::{self, Places};
use ku::project::{self, Project, Target};
use std::fs;
use std::path::PathBuf;

fn fuzix() -> &'static Target {
    project::target("fuzix").unwrap()
}
fn options() -> [Options; 6] {
    [Options::default(), Options { size: 30.0, ..Options::default() }, Options { search: false, ..Options::default() }, Options { inline: Inline::Off, ..Options::default() }, Options { inline: Inline::All, ..Options::default() }, Options { inline: Inline::Small, size: 30.0, ..Options::default() }]
}
fn build(src: &str, o: &Options) -> Image {
    ku::compile_for(src, o, fuzix()).unwrap_or_else(|e| panic!("{e}\n{src}"))
}
/// The same end with every set of options: number, output, files.
fn run(src: &str, args: &[&str], input: &str, files: &[(&str, &str)]) -> (u8, String, Vec<(String, String)>) {
    let mut all: Vec<_> = options().iter().map(|o| {
        let disk = files.iter().map(|(n, t)| (n.to_string(), t.as_bytes().to_vec())).collect();
        let mut w = World::new(Disk::Memory(disk), input.as_bytes());
        let e = w.run(&build(src, o), None, args, 20_000_000).unwrap_or_else(|e| panic!("{e}\n{src}"));
        let Disk::Memory(d) = w.disk else { unreachable!() };
        (e.b, String::from_utf8(e.said).unwrap(), d.into_iter().map(|(n, t)| (n, String::from_utf8(t).unwrap())).collect::<Vec<_>>())
    }).collect();
    assert!(all.iter().all(|x| *x == all[0]), "{all:?}\n{src}");
    all.remove(0)
}
fn folder(name: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("ku-{}-{name}", std::process::id()));
    fs::create_dir_all(&d).unwrap();
    d
}
#[test]
fn header() {
    // As FUZIX's crt0_6809.s has it. The smallest file is 64 bytes.
    let i = build("fn main() { }", &Options::default());
    assert_eq!(i.code[..16], [0x80, 0xa8, 4, 0, 1, 0, 0, 64, 0, 0, 0, 0, 16, 0, 0, 0]);
    assert_eq!((i.org, i.code.len()), (0x100, 64));
    let i = build("var g: [1000]u8\nfn main(a: [][]u8) -> u8 { g[a.len] = 1\n return g[1] }", &Options::default());
    assert_eq!((i.code[6] as usize) << 8 | i.code[7] as usize, i.code.len());
    assert_eq!(i.code[10..12], [3, 0xe8]);
    // 1 KB is left for the stack.
    assert_eq!(run("var g: [56000]u8\nfn main() -> u8 { g[55999] = 1\n return g[55998] }", &["t"], "", &[]).0, 0);
    let e = ku::compile_for("var g: [56001]u8\nfn main() { g[1] = 1 }", &Options::default(), fuzix()).unwrap_err();
    assert!(e.msg.contains("there is room up to $dc00"), "{e}");
}
#[test]
fn begin_and_end() {
    let r = |s: &str, a: &[&str]| { let r = run(s, a, "", &[]); (r.0, r.1) };
    assert_eq!(r("fn main() { }", &["x"]), (0, "".into()));
    assert_eq!(r("fn main() -> u8 { return 7 }", &["x"]), (7, "".into()));
    assert_eq!(r("fn main(a: [][]u8) -> u8 { return u8(a.len) }", &["x", "", "z"]), (3, "".into()));
    let all = "use con\nuse str\nfn main(args: [][]u8) { for a in args { con.write(a)\n con.putc('|') } }";
    assert_eq!(r(all, &["name", "one", "", "two words"]), (0, "name|one||two words|".into()));
    // Variables start as zeros, whatever memory held.
    assert_eq!(r("var g: [300]u8\nvar s: u8\nfn main() -> u8 { for x in g { s |= x }\n return s }", &["x"]), (0, "".into()));
    assert_eq!(r("use os\nuse con\nfn deep() { con.write(\"a\")\n os.exit(9) }\nfn main() -> u8 { deep()\n con.write(\"b\")\n return 1 }", &["x"]), (9, "a".into()));
    assert_eq!(r("fn main() { panic(\"no way\") }", &["x"]), (255, "no way\n".into()));
    assert_eq!(r("fn main() -> u8 { assert(1 == 2)\n return 1 }", &["x"]).0, 255);
    // The board gives no arguments, and takes the number.
    let i = ku::compile("use con\nfn main(args: [][]u8) -> u8 { con.putn(u16(args.len))\n return 3 }", &Options::default()).unwrap();
    assert_eq!(ku::run::machine(&i, 100_000).unwrap().0, b"0");
    for bad in ["fn main(n: u16) { }", "fn main() -> u16 { return 1 }", "fn main(a: []u8) { }", "fn main(a: &u8) { }"] {
        assert!(ku::front(bad).unwrap_err().msg.contains("main is written"), "{bad}")
    }
}
#[test]
fn files() {
    let t = |b: &str, files: &[(&str, &str)]| { let r = run(&format!("use os\nuse con\nvar buf: [10]u8\nfn far(r: Result<u32, u8>) {{ match r {{ Ok(n) => print(\"{{n}}\"), Err(e) => con.putn(u16(e)) }}\n con.putc(' ') }}\nfn say(r: Result<usize, u8>) {{ match r {{ Ok(n) => con.putn(u16(n)), Err(e) => {{ con.putc('E')\n con.putn(u16(e)) }} }}\n con.putc(' ') }}\nfn go(f: os.File) {{ {b}\n let _ = os.close(f) }}\nfn main(args: [][]u8) -> u8 {{ match os.open(\"in\", os.READ) {{ Ok(f) => go(f), Err(e) => return e }}\n return 0 }}"), &["t"], "", files); (r.0, r.1, r.2) };
    let one = |s: &str| vec![("in".to_string(), s.to_string())];
    assert_eq!(t("", &[]), (2, "".into(), vec![]));
    assert_eq!(t("say(os.read(&f, &mut buf))\n con.write(&buf)\n say(os.read(&f, &mut buf))\n con.write(buf[..3])\n say(os.read(&f, &mut buf))", &[("in", "0123456789abc")]), (0, "10 01234567893 abc0 ".into(), one("0123456789abc")));
    assert_eq!(t("far(os.lseek(&f, 5, os.SEEK_SET))\n say(os.read(&f, &mut buf[..2]))\n con.write(buf[..2])\n say(os.read(&f, &mut buf[..0]))", &[("in", "0123456789abc")]), (0, "5 2 560 ".into(), one("0123456789abc")));
    // Open for reading only.
    assert_eq!(t("say(os.write(&f, \"x\"))", &[("in", "")]).1, "E9 ");
    let w = "match os.creat(\"out\") { Ok(o) => { say(os.write(&o, \"hello\"))\n far(os.lseek(&o, 70000, os.SEEK_SET))\n far(os.lseek(&o, 1, os.SEEK_SET))\n say(os.write(&o, \"E\"))\n let _ = os.close(o) }, Err(e) => con.write(os.strerror(e)) }\n match os.open(\"out\", os.APPEND) { Ok(o) => { say(os.write(&o, \"!\"))\n let _ = os.close(o) }, Err(e) => con.write(os.strerror(e)) }\n say(os.unlink(\"in\"))\n say(os.unlink(\"in\"))";
    assert_eq!(t(w, &[("in", ""), ("out", "something long")]), (0, "5 70000 1 1 1 0 E2 ".into(), vec![("out".into(), "hEllo!".into())]));
    // Names that FUZIX could not take; more files than a program may have open.
    assert_eq!(t("var long: [128]u8\n for p in &mut long { p.* = 'a' }\n match os.open(&long, os.READ) { Ok(x) => let _ = os.close(x), Err(e) => con.write(os.strerror(e)) }", &[("in", "")]).1, "the name is too long");
    let many = "fn more(n: u8) -> u8 { match os.open(\"in\", os.READ) { Ok(f) => { let r = more(n + 1)\n let _ = os.close(f)\n return r }, Err(e) => { con.putn(u16(e))\n return n } } }";
    assert_eq!(run(&format!("use os\nuse con\n{many}\nfn main() -> u8 {{ return more(3) + more(3) }}"), &["t"], "", &[("in", "")]).0, 32);
}
#[test]
fn input() {
    let s = "use os\nuse con\nfn main() -> u8 { var b: [4]u8\n let f = os.stdin()\n loop { match os.read(&f, &mut b) { Ok(n) => { if n == 0 { break }\n con.putn(u16(n))\n con.write(b[..n]) }, Err(e) => { break } } }\n let _ = os.close(f)\n let e = os.stderr()\n let _ = os.write(&e, \"done\")\n let _ = os.close(e)\n con.putc('.')\n match con.getc() { Some(c) => return c, None => return 4 } }";
    let r = run(s, &["t"], "abcdef\nx\n", &[]);
    assert_eq!((r.0, r.1.as_str()), (4, "4abcd3ef\n2x\ndone."));
}
/// The time it has used, in 1/50 s of a 6809 at 2 MHz.
#[test]
fn ticks() {
    let s = "use os\nfn main() {\n let a = os.ticks()\n var b = a\n while b < a + 3 { b = os.ticks() }\n print(\"{b - a}\") }";
    let e = World::default().run(&build(s, &Options::default()), None, &["t"], 1_000_000).unwrap();
    assert_eq!(e.said, b"3");
    // Three ticks, and then the print.
    assert!((120_000..130_000).contains(&e.cycles), "{}", e.cycles)
}
/// What the system knows of a file and a folder, and a file under another number.
#[test]
fn what_a_file_is() {
    let s = r#"use os
var s: os.Stat
fn is(n: []u8) { match os.stat(n, &mut s) {
  Ok(_) => print("{s.mode >> 12:X} {s.size}, ")
  Err(e) => print("E{e}, ") } }
fn there(n: []u8) { print("{os.is_there(n)} {os.is_folder(n)}, ") }
fn main() -> Result<u8, Error> {
    is("d/in")
    is("d")
    is("no")
    there("d/in")
    there("d")
    there("no")
    let f = os.open("d/in", os.READ)?
    let g = os.dup(&f)?
    let _ = os.close(f)
    var b: [2]u8
    print("{os.lseek(&g, -2, os.SEEK_END)?} ")
    os.read(&g, &mut b)?
    print("{b[..2]} ")
    os.open("no", os.READ)? "it is not there"
    return Ok(0)
}"#;
    let r = run(s, &["t"], "", &[("d/in", "abcde")]);
    assert_eq!((r.0, r.1.as_str()), (1, "8 5, 4 0, E2, true false, true true, false false, 3 de it is not there (2)\n"));
}
/// A tool of the usual kind, on real files, and nothing outside their folder.
#[test]
fn a_real_folder() {
    let d = folder("disk");
    fs::write(d.join("a"), "one\ntwo\n").unwrap();
    fs::create_dir_all(d.join("sub")).unwrap();
    let src = fs::read_to_string(PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("examples/copy.ku")).unwrap();
    let i = build(&src, &Options::default());
    let go = |a: &[&str]| {
        let mut w = World::new(Disk::Folder(d.clone()), b"");
        let e = w.run(&i, None, a, 10_000_000).unwrap();
        (e.b, String::from_utf8(e.said).unwrap())
    };
    assert_eq!(go(&["copy", "a", "sub/b"]), (0, "8 bytes\n".into()));
    assert_eq!(fs::read_to_string(d.join("sub/b")).unwrap(), "one\ntwo\n");
    assert_eq!(go(&["copy", "none", "c"]), (2, "none: no such file\n".into()));
    assert_eq!(go(&["copy", "a", "../x"]).0, 13);
    assert_eq!(go(&["copy", "/etc/passwd", "c"]).0, 13);
    assert_eq!(go(&["copy", "a", "nosub/c"]).0, 2);
    assert_eq!(go(&["copy", "a"]).0, 1);
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink("/etc", d.join("out")).unwrap();
        assert_eq!(go(&["copy", "out/passwd", "c"]).0, 13)
    }
    fs::remove_dir_all(&d).unwrap()
}
#[test]
fn memory_of_its_own() {
    for (b, why) in [("let p = 0xe000 as *u8\n p.* = 1", "writes $e000"), ("let p = 0xff as *u8\n return p.*", "reads $00ff")] {
        let i = build(&format!("fn main() -> u8 {{ unsafe {{ {b} }}\n return 0 }}"), &Options::default());
        let e = World::default().run(&i, None, &["t"], 10_000).err().unwrap();
        assert!(e.contains(why), "{e}")
    }
}
/// What the examples print on the board they print on FUZIX.
#[test]
fn both_targets() {
    let d = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("examples");
    for f in ["hello.ku", "files.ku", "closures.ku"] {
        let s = fs::read_to_string(d.join(f)).unwrap();
        let a = ku::run::machine(&ku::compile(&s, &Options::default()).unwrap(), 10_000_000).unwrap().0;
        assert_eq!(String::from_utf8(a).unwrap(), run(&s, &["x"], "", &[]).1, "{f}")
    }
}
#[test]
fn a_project() {
    let d = folder("project").join("tool");
    project::new(&d, fuzix()).unwrap();
    fs::write(d.join("src/main.ku"), "use os\nunsafe extern safe fn swap(n: u16) -> u16\nfn main() -> u8 { return u8(swap(0x0503)) }\nfn test_swap() -> bool { return swap(0x1234) == 0x3412 }\nfn test_disk() -> bool { match os.open(\"x\", os.READ) { Ok(f) => { let _ = os.close(f)\n return false }, Err(e) => {} }\n match os.creat(\"x\") { Ok(f) => { let _ = os.close(f)\n return true }, Err(e) => return false } }\nfn test_exit() -> bool { os.exit(1)\n return true }\n").unwrap();
    fs::write(d.join("src/main.s"), "; high and low byte change places\nswap:   exg a,b\n        rts\n").unwrap();
    let p = Project::open(&d).unwrap();
    let i = p.build(&Options::default()).unwrap();
    assert_eq!(World::default().run(&i, None, &["tool"], 10_000).unwrap().b, 5);
    let t: Vec<(String, bool)> = p.test(&Options::default()).unwrap().into_iter().map(|t| (t.0, t.1)).collect();
    assert_eq!(t, [("test_swap".into(), true), ("test_disk".into(), true), ("test_exit".into(), false)]);
    fs::remove_dir_all(d.parent().unwrap()).unwrap()
}
/// A file with functions in assembly, called with every kind of value.
struct Mixed(PathBuf);
impl Mixed {
    fn new(name: &str, text: &str) -> Mixed {
        let d = folder(name);
        fs::write(d.join("low.s"), text).unwrap();
        Mixed(d)
    }
    fn front(&self, low: &str, main: &str) -> Result<ku::ir::Program, String> {
        fs::write(self.0.join("low.ku"), low).unwrap();
        let p = Places { dirs: vec![self.0.clone()], target: project::TARGETS[0].files, ..Default::default() };
        ku::check(&modules::load("main.ku", main, &p).map_err(|e| e.to_string())?).map_err(|e| e.to_string())
    }
}
impl Drop for Mixed {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
#[test]
fn assembly() {
    let m = Mixed::new("low", "\
; comments may stand anywhere
sub3:   pshs x          ; D - X - the one on the stack
        subd ,s++
        subd 2,s
        rts
sum:    pshs u
        tfr d,u
        leau ,x
        pshs d
        clra
        clrb
1:      ldx ,s
        beq 2f
        leax -1,x
        stx ,s
        addb ,u+
        adca #0
        bra 1b
2:      leas 2,s
        puls u,pc
half:   lsra
        rorb
        bcs 1f
        tfr d,x
        clrb
        rts
1:      ldb #1
        rts
start_of: ldx #bss.
        rts
");
    let low = "pub unsafe extern safe fn sub3(a: u16, b: u16, c: u16) -> u16\npub unsafe extern safe fn sum(s: []u8) -> u16\npub unsafe extern safe fn half(n: u16) -> Option<u16>\npub unsafe extern safe fn start_of() -> *u8\n";
    // An Option is None (0) or Some (1), so 'half' above gives Some for odd numbers.
    let main = "use low\nvar buf: [4]u8\nfn call(f: fn(u16, u16, u16) -> u16) -> u16 { return f(100, 20, 3) }\nfn f() -> u16 { var n: u16 = 0\n for i in 0..4 { buf[i] = u8(i) * 100 }\n n += low.sub3(1000, 200, 30)\n n += low.sum(&buf)\n n += call(low.sub3)\n if low.start_of() as usize == (&buf[0]) as usize { n += 1 }\n match low.half(9) { Some(_) => n += 10000, None => n += 20000 }\n match low.half(8) { Some(_) => n += 10000, None => n += 20000 }\n return n }";
    let p = m.front(low, main).unwrap();
    for o in options() {
        let i = ku::link::build(&p, &o, &project::TARGETS[0]).unwrap();
        assert_eq!(ku::run::call(&i, &mut ku::run::load(&i), "f", &[]).unwrap().ret, 770 + (100 + 200 + 44) + 77 + 1 + 30000)
    }
    let refused = |low: &str, main: &str, why: &str| {
        let e = m.front(low, main).and_then(|p| ku::link::build(&p, &Options::default(), &project::TARGETS[0]).map_err(|e| e.to_string())).err().unwrap_or_else(|| panic!("accepted: {low}"));
        assert!(e.contains(why), "{e}")
    };
    refused("unsafe extern safe fn other()", "use low\nfn main() { }", "there is no 'other:'");
    refused("unsafe extern safe fn sum(s: []u8) -> u16 { return 1 }", "use low\nfn main() { }", "its body is in the .s file");
    refused("unsafe extern var x: u8", "use low\nfn main() { }", "'extern' goes before fn");
    refused("unsafe extern safe fn sum(s: []u8) -> u16", "use low\nfn main() { low.sum(\"x\") }", "is not pub");
    refused("", "unsafe extern safe fn sum(s: []u8) -> u16\nfn main() { }", "belongs in main.s");
    fs::write(m.0.join("low.s"), "sum: frob\n").unwrap();
    refused("pub unsafe extern safe fn sum(s: []u8) -> u16", "use low\nfn main() { low.sum(\"x\") }", "assembly text of low.sum");
    fs::write(m.0.join("low.s"), "sum: bra far\n").unwrap();
    refused("pub unsafe extern safe fn sum(s: []u8) -> u16", "use low\nfn main() { low.sum(\"x\") }", "'far' is not known");
}
/// A name in one function is not that of another one, and what an operand says is what is made, or it is refused.
#[test]
fn names_and_operands_of_assembly() {
    let m = Mixed::new("names", "\
one:    ldb #step.
step.   equ 1
        bra go.
        ldb #99
go.:    clra
        rts
two:    ldb #step.
step.   equ 2
        bra go.
        ldb #98
        nop
go.:    clra
        rts
third:  leas -2,s       ; what the address in the table leads to
        leax table.,pcr
        stx ,s
        ldb ten.,pcr
        tfr s,x
        ldx [,x++]
        abx
        tfr x,d
        leas 2,s
        rts
table.  fdb 300
ten.    fcb ten
ten     equ 10
");
    let low = "pub unsafe extern safe fn one() -> u16\npub unsafe extern safe fn two() -> u16\npub unsafe extern safe fn third() -> u16\n";
    for (main, sum) in [("low.one() + low.two() * 16", 0x21), ("low.two() + low.one() * 16", 0x12), ("low.third()", 310)] {
        let p = m.front(low, &format!("use low\nfn main() -> u8 {{ if {main} == {sum} {{ return 7 }}\n return 1 }}")).unwrap();
        for o in options() {
            let i = ku::link::build(&p, &o, fuzix()).unwrap();
            assert_eq!(World::default().run(&i, None, &["t"], 10_000).unwrap().b, 7, "{main}")
        }
    }
    // Between two words that are nowhere else.
    let made = |t: &str| -> Result<Vec<u8>, String> {
        fs::write(m.0.join("low.s"), format!("f: fdb $f1e2,$d3c4\n{t}\n fdb $c4d3,$e2f1\nfive. equ 5\nplace. rts\n")).unwrap();
        let p = m.front("pub unsafe extern safe fn f()", "use low\nfn main() { low.f() }")?;
        let c = ku::link::build(&p, &Options::default(), &project::TARGETS[0]).map_err(|e| e.to_string())?.code;
        let at = |w: [u8; 4]| c.windows(4).position(|x| x == w).unwrap();
        Ok(c[at([0xf1, 0xe2, 0xd3, 0xc4]) + 4..at([0xc4, 0xd3, 0xe2, 0xf1])].to_vec())
    };
    for (t, want) in [
        (" ldd [,x++]", &[0xec, 0x91][..]), (" ldd [,--y]", &[0xec, 0xb3]), (" ldd ,x++", &[0xec, 0x81]), (" lda ,-u", &[0xa6, 0xc2]),
        (" fcb five.,five.+1,$ff", &[5, 6, 0xff]), (" andcc #five.", &[0x1c, 5]), (" orcc #five.+1", &[0x1a, 6]), (" lda <five.", &[0x96, 5]),
        (" jsr $e000", &[0xbd, 0xe0, 0]), (" jmp $e000", &[0x7e, 0xe0, 0]),
        ("1: ldx #2f-1b", &[]), ("1: leax 1b,pcr", &[0x30, 0x8d, 0xff, 0xfc]), (" swi2", &[0x10, 0x3f]),
    ] {
        match made(t) {
            Ok(b) if !want.is_empty() => assert_eq!(b, want, "{t}"),
            Err(_) if want.is_empty() => (),
            x => panic!("{t}: {x:02x?}"),
        }
    }
    for (t, why) in [
        (" lda 5,d", "no such instruction"), (" ldd ,x+++", "no such instruction"), (" ldd [,x+]", "operand"), (" ldd 3,x+", "operand"), (" lda x,dp", "operand"),
        (" sta #5", "no such instruction"), (" leax #5", "no such instruction"), (" rts 5", "no such instruction"), (" ldd", "no such instruction"), (" bne #5", "no such instruction"),
        (" rmb five.", "rmb takes a number"), (" fcb #5", ""), (" label five.", "unknown instruction"),
        (" fcb place.", "is no byte"), (" lda #place.", "is no byte"), (" lda <place.", "is no byte"),
        ("five. equ 6", "'five.' is there twice"), ("other. equ far.", "'far.' is not known there"), (" ldx #far.", "'far.' is not known there"),
    ] {
        let e = made(t).err().unwrap_or_else(|| panic!("accepted: {t}"));
        assert!(e.contains(why) && e.contains("low.f"), "{t}: {e}")
    }
}
/// fork, waitpid, pipe, dup2 and execve.
#[test]
fn processes() {
    let i = ku::compile_for(include_str!("fuzix_fork.ku"), &Options::default(), project::target("fuzix").unwrap()).unwrap();
    let mut w = World::new(Disk::Memory([("t".to_string(), i.code.clone())].into()), b"");
    let e = w.run(&i, None, &["t"], 5_000_000).unwrap();
    let sum: u32 = (0..200).map(|i| format!("{i} ").bytes().map(|c| c as u32).sum::<u32>()).sum();
    assert_eq!(String::from_utf8_lossy(&e.said), format!("690 bytes, sum {sum}, true, 300\nin the other program\nit gave 7\nnone left: 10\nno terminal: 25\n"))
}
/// `os.execv` takes 64 names and no more; the system itself counts only the bytes.
#[test]
fn as_many_names_as_execv_takes() {
    let src = "use os
use con
var all: [66][]u8
fn main(args: [][]u8) -> u8 {
    if args.len != 2 {
        con.putn(u16(args.len))
        con.write(args[args.len - 1])
        return 0
    }
    var n: usize = 0
    for c in args[1] { n = n * 10 + usize(c - '0') }
    for i in 0..n { all[i] = \"a\" }
    all[0] = args[0]
    all[n - 1] = \"z\"
    if let Err(e) = os.execv(\"t\", all[..n]) { con.write(os.strerror(e)) }
    return 1
}";
    for o in options() {
        let i = build(src, &o);
        for (n, said) in [("63", "63z"), ("64", "64z"), ("65", "that is too much to give to a program")] {
            let mut w = World::new(Disk::Memory([("t".to_string(), i.code.clone())].into()), b"");
            assert_eq!(String::from_utf8(w.run(&i, None, &["t", n], 5_000_000).unwrap().said).unwrap(), said);
        }
    }
}
