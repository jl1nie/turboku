//! Point 2 of M68K.md: objects and executables. What needs tools that are not there is left
//! out with a note: GNU binutils for the m68k, `qemu-m68k`, and the tools of NetBSD 1.6.2 in
//! the Docker image netbsd162-build (`KU_NB_USR`: the folder mounted as /usr/nb,
//! `KU_NB_COMP`: comp.tgz of the release, for crt0 and libc).
//! With `KU_M68K_OUT` set, the programs for NetBSD itself are left in that folder.
use ku::m68k::asm::*;
use ku::m68k::elf::*;
use std::path::{Path, PathBuf};
use std::process::Command;

const LD: &str = "/usr/bin/m68k-linux-gnu-ld";
const READELF: &str = "/usr/bin/m68k-linux-gnu-readelf";
const QEMU: &str = "/usr/bin/qemu-m68k";

// ---- the program, written with our instructions ----
fn i(op: &str, size: Option<Size>, args: &[Arg]) -> Item {
    Item::Ins(Ins { op: intern(op).unwrap(), size, args: args.to_vec() })
}
const B: Option<Size> = Some(Size::B);
const W: Option<Size> = Some(Size::W);
const L: Option<Size> = Some(Size::L);
fn d(n: u8) -> Arg {
    Arg::D(n)
}
fn a(n: u8) -> Arg {
    Arg::A(n)
}
fn imm(v: i64) -> Arg {
    Arg::Imm(v)
}
fn to(s: &str) -> Arg {
    Arg::Label(s.into(), 0)
}
fn sym(s: &str) -> Arg {
    Arg::Sym(s.into(), 0)
}
fn at(s: &str) -> Item {
    Item::Label(s.into())
}
/// An argument of the function, counted from 0, when nothing else was pushed.
fn param(n: i32) -> Arg {
    Arg::Disp(7, 4 + 4 * n)
}
const SP: Arg = Arg::A(7);
const PUSH: Arg = Arg::Pre(7);
fn object_of(code: &[Item], global: &[&str]) -> Object {
    Object::from_code(&assemble(code).unwrap(), global)
}
fn variable(o: &mut Object, name: &str, sect: Sect, bytes: &[u8]) {
    let (value, size) = match sect {
        Sect::Rodata => (o.rodata.len(), bytes.len()),
        Sect::Data => (o.data.len(), bytes.len()),
        _ => (o.bss as usize, bytes.len()),
    };
    match sect {
        Sect::Rodata => o.rodata.extend(bytes),
        Sect::Data => o.data.extend(bytes),
        _ => o.bss += size as u32,
    }
    o.symbols.push(Symbol { name: name.into(), sect, value: value as u32, size: size as u32, global: true, func: false });
}
/// `_start`, `write` and `_exit`, for NetBSD and for Linux (which qemu-m68k imitates).
fn system(netbsd: bool) -> Object {
    let mut v = vec![at("_start"), i("bsr", None, &[to("main")]), i("move", L, &[d(0), PUSH]), i("bsr", None, &[to("_exit")]), i("illegal", None, &[])];
    if netbsd {
        // The arguments are where C put them; the number of the call is in d0.
        v.extend([at("_exit"), i("moveq", L, &[imm(1), d(0)]), i("trap", None, &[imm(0)]), i("illegal", None, &[])]);
        v.extend([at("write"), i("moveq", L, &[imm(4), d(0)]), i("trap", None, &[imm(0)]), i("rts", None, &[])]);
    } else {
        v.extend([at("_exit"), i("move", L, &[param(0), d(1)]), i("moveq", L, &[imm(1), d(0)]), i("trap", None, &[imm(0)])]);
        v.extend([
            at("write"), i("movem", L, &[Arg::Regs(0x0c), PUSH]),
            i("move", L, &[param(2), d(1)]), i("move", L, &[param(3), d(2)]), i("move", L, &[param(4), d(3)]),
            i("moveq", L, &[imm(4), d(0)]), i("trap", None, &[imm(0)]),
            i("movem", L, &[Arg::Post(7), Arg::Regs(0x0c)]), i("rts", None, &[]),
        ]);
    }
    object_of(&v, &["_start", "_exit", "write"])
}
/// `main`: calls into the other objects in every way that gives a relocation.
fn caller() -> Object {
    let code = [
        at("main"),
        i("movem", L, &[Arg::Regs(0x0404), PUSH]), // d2, a2
        i("pea", None, &[Arg::Abs(10)]),
        i("bsr", None, &[to("c_work")]), // PC32
        i("addq", L, &[imm(4), SP]),
        i("move", L, &[d(0), d(2)]),
        i("move", L, &[d(2), PUSH]),
        i("jsr", None, &[sym("ours_hex")]), // Abs32
        i("addq", L, &[imm(4), SP]),
        // Through a pointer that the linker put into the data.
        i("pea", None, &[Arg::Abs(12)]),
        i("movea", L, &[sym("pointer"), a(2)]),
        i("jsr", None, &[Arg::Ind(2)]),
        i("addq", L, &[imm(4), SP]),
        i("add", L, &[d(0), d(2)]),
        // Half an address (`movea.w` would take the sign from it), and a PC-relative one of
        // another section.
        i("moveq", L, &[imm(0), d(0)]),
        i("move", W, &[Arg::ImmSym("counter".into(), 0), d(0)]), // Abs16
        i("movea", L, &[d(0), a(0)]),
        i("add", L, &[Arg::Ind(0), d(2)]),
        i("pea", None, &[Arg::Abs(6)]),
        i("pea", None, &[Arg::PcRel("greeting".into(), 0)]), // PC32
        i("pea", None, &[Arg::Abs(1)]),
        i("bsr", None, &[to("write")]),
        i("lea", None, &[Arg::Disp(7, 12), a(7)]),
        i("move", L, &[d(2), PUSH]),
        i("bsr", W, &[to("ours_twice")]), // PC16
        i("addq", L, &[imm(4), SP]),
        i("move", L, &[d(0), PUSH]),
        i("bsr", L, &[to("ours_hex")]),
        i("addq", L, &[imm(4), SP]),
        i("move", L, &[d(2), PUSH]),
        i("bsr", B, &[to("ours_low")]), // PC8, to the start of the next object
        i("addq", L, &[imm(4), SP]),
        i("movem", L, &[Arg::Post(7), Arg::Regs(0x0404)]),
        i("rts", None, &[]),
    ];
    let mut o = object_of(&code, &["main"]);
    variable(&mut o, "greeting", Sect::Rodata, b"ours!\n");
    o
}
fn callee() -> Object {
    let code = [
        at("ours_low"),
        i("move", L, &[param(0), d(0)]),
        i("andi", L, &[imm(0x7f), d(0)]),
        i("rts", None, &[]),
        at("ours_square"),
        i("move", L, &[param(0), d(0)]),
        i("muls", L, &[d(0), d(0)]),
        i("addq", L, &[imm(1), sym("counter")]),
        i("rts", None, &[]),
        at("ours_twice"),
        i("move", L, &[param(0), d(0)]),
        i("add", L, &[d(0), d(0)]),
        i("rts", None, &[]),
        // Writes a number as 8 hexadecimal digits and a newline.
        at("ours_hex"),
        i("move", L, &[param(0), d(1)]),
        i("lea", None, &[sym("buffer"), a(0)]),
        i("moveq", L, &[imm(7), d(0)]),
        at("digit"),
        i("rol", L, &[imm(4), d(1)]),
        i("move", L, &[d(1), a(1)]),
        i("andi", L, &[imm(15), d(1)]),
        i("move", B, &[Arg::PcRelIdx("digits".into(), 0, Index { reg: 1, long: true, scale: 1 }), Arg::Post(0)]),
        i("move", L, &[a(1), d(1)]),
        i("dbf", None, &[d(0), to("digit")]),
        i("move", B, &[imm(10), Arg::Ind(0)]),
        i("pea", None, &[Arg::Abs(9)]),
        i("pea", None, &[sym("buffer")]),
        i("pea", None, &[Arg::Abs(1)]),
        i("bsr", None, &[to("write")]),
        i("lea", None, &[Arg::Disp(7, 12), a(7)]),
        i("rts", None, &[]),
        // In the text, where the index above reaches it after linking.
        at("digits"),
        Item::Bytes(b"0123456789abcdef".to_vec()),
    ];
    let mut o = object_of(&code, &["ours_low", "ours_square", "ours_twice", "ours_hex"]);
    variable(&mut o, "counter", Sect::Data, &[0, 0, 0, 5]);
    variable(&mut o, "pointer", Sect::Data, &[0; 4]);
    o.relocs[2].push(Reloc { at: 4, kind: RelKind::Abs32, sym: "ours_square".into(), add: 0 });
    variable(&mut o, "buffer", Sect::Bss, &[0; 12]);
    o
}
/// What the C file below does, for the programs that are made without C.
fn work() -> Object {
    let code = [
        at("c_work"),
        i("movem", L, &[Arg::Regs(0x001c), PUSH]), // d2-d4
        i("moveq", L, &[imm(0), d(2)]),
        i("moveq", L, &[imm(0), d(3)]),
        at("again"),
        i("move", L, &[d(2), PUSH]),
        i("bsr", None, &[to("ours_square")]),
        i("addq", L, &[imm(4), SP]),
        i("add", L, &[d(0), d(3)]),
        i("move", L, &[d(2), d(4)]),
        i("andi", L, &[imm(3), d(4)]),
        i("addq", L, &[imm(1), d(4)]),
        i("add", L, &[d(4), d(3)]),
        i("addq", L, &[imm(1), d(2)]),
        i("cmp", L, &[Arg::Disp(7, 16), d(2)]),
        i("blt", None, &[to("again")]),
        i("pea", None, &[Arg::Abs(7)]),
        i("pea", None, &[sym("hello")]),
        i("pea", None, &[Arg::Abs(1)]),
        i("bsr", None, &[to("write")]),
        i("lea", None, &[Arg::Disp(7, 12), a(7)]),
        i("move", L, &[d(3), d(0)]),
        i("movem", L, &[Arg::Post(7), Arg::Regs(0x001c)]),
        i("rts", None, &[]),
    ];
    let mut o = object_of(&code, &["c_work"]);
    variable(&mut o, "hello", Sect::Rodata, b"from C\n");
    o
}
const C: &str = r#"
extern int write(int, const void *, int);
extern int ours_square(int);
static int sum;
int add[4] = {1, 2, 3, 4};
static const char hello[] = "from C\n";
#ifdef HOSTED
#include <stdio.h>
#endif
int c_work(int n) {
    int i;
    for (i = 0; i < n; i++)
        sum += ours_square(i) + add[i & 3];
#ifdef HOSTED
    printf("printf %d\n", sum);
    fflush(stdout);
#endif
    write(1, hello, 7);
    return sum;
}
"#;
/// 285 squares and 23 more; 12 squared; the counter after 11 calls. Then twice that, and the
/// low bits of it.
fn said() -> (String, i32) {
    let sum = 308 + 144 + (5 + 11);
    (format!("from C\n{:08x}\nours!\n{:08x}\n", 308, 2 * sum), sum & 0x7f)
}

// ---- tools ----
fn work_dir(name: &str) -> PathBuf {
    let d = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}
fn there(tool: &str) -> bool {
    let found = Path::new(tool).exists();
    if !found {
        eprintln!("skipped: no {tool}");
    }
    found
}
/// Succeeds without a warning; what it printed.
fn quiet(c: &mut Command) -> String {
    let r = c.output().unwrap();
    let e = String::from_utf8_lossy(&r.stderr);
    assert!(r.status.success() && e.is_empty(), "{c:?}\n{e}");
    String::from_utf8_lossy(&r.stdout).into()
}
fn runs(path: &Path) -> (String, i32) {
    let r = Command::new(QEMU).arg(path).output().unwrap();
    (String::from_utf8_lossy(&r.stdout).into(), r.status.code().unwrap_or(-1))
}
fn program(path: &Path, bytes: &[u8]) {
    use std::os::unix::fs::PermissionsExt;
    std::fs::write(path, bytes).unwrap();
    std::fs::set_permissions(path, std::fs::Permissions::from_mode(0o755)).unwrap();
}
fn setting(name: &str, under_home: &str) -> PathBuf {
    std::env::var_os(name).map_or_else(|| Path::new(&std::env::var_os("HOME").unwrap_or_default()).join(under_home), PathBuf::from)
}
/// A shell script in the image of the NetBSD tools, with `dir` as /w; None when it is not there.
fn netbsd(dir: &Path, script: &str) -> Option<String> {
    let usr = setting("KU_NB_USR", "src/nano68k/build/netbsd/work/usr");
    let image = Command::new("docker").args(["image", "inspect", "netbsd162-build"]).output().is_ok_and(|r| r.status.success());
    if !usr.join("tools/bin").exists() || !image {
        eprintln!("skipped: no NetBSD 1.6.2 tools (Docker image netbsd162-build, {})", usr.display());
        return None;
    }
    let who = |f| quiet(Command::new("id").arg(f)).trim().to_string();
    Some(quiet(Command::new("docker").args(["run", "--rm", "--user", &format!("{}:{}", who("-u"), who("-g")), "-v"])
        .arg(format!("{}:/usr/nb:ro", usr.display())).arg("-v").arg(format!("{}:/w", dir.display()))
        .args(["netbsd162-build", "bash", "-c"])
        .arg(format!("set -e; cd /w; export PATH=/usr/nb/tools/bin:$PATH; p=m68k--netbsdelf; {script}"))))
}
/// The note that GNU ld needs from somewhere for NetBSD to start a program without crt0.
const NOTE: &str = ".section \".note.netbsd.ident\",\"a\"\n.p2align 2\n.long 7,4,1\n.ascii \"NetBSD\\0\\0\"\n.long 199905\n";

fn write_objects(dir: &Path, list: &[(&str, &Object)]) {
    for (n, o) in list {
        std::fs::write(dir.join(n), object(o).unwrap()).unwrap();
    }
}

// ---- tests ----
#[test]
fn the_same_input_gives_the_same_file() {
    let (o, p) = (caller(), caller());
    assert_eq!(object(&o).unwrap(), object(&p).unwrap());
    let all = || [system(true), caller(), callee(), work()];
    let x = executable(&all(), &Link::default()).unwrap();
    assert_eq!(x, executable(&all(), &Link::default()).unwrap());
    let has = |b: &[u8], s: &[u8]| b.windows(s.len()).any(|w| w == s);
    let here = env!("CARGO_MANIFEST_DIR").as_bytes();
    assert!(!has(&x, here) && !has(&object(&o).unwrap(), here));
}

#[test]
fn an_executable_is_as_netbsd_wants_it() {
    let all = [system(true), caller(), callee(), work()];
    let x = executable(&all, &Link::default()).unwrap();
    let word = |at: usize| u32::from_be_bytes(x[at..at + 4].try_into().unwrap());
    // type, offset, address, _, in the file, in memory, flags, alignment
    let ph = |n: usize| std::array::from_fn::<u32, 8, _>(|k| word(52 + 32 * n + 4 * k));
    let [text, data, note] = [ph(0), ph(1), ph(2)];
    assert_eq!((text[0], text[2], text[6], data[0], data[6], note[0]), (1, BASE, 5, 1, 6, 4));
    for s in [text, data] {
        assert_eq!((s[2] - s[1]) % PAGE, 0, "address and place in the file");
    }
    assert!(data[2] / PAGE > (text[2] + text[5] - 1) / PAGE, "a page is both written and run");
    let entry = word(24);
    assert!(entry >= text[2] && entry < text[2] + text[5]);
    // What the kernel of 1.6.2 reads: sizes 7 and 4, type 1, the name.
    let n = &x[note[1] as usize..][..note[4] as usize];
    assert_eq!(n, [&[0, 0, 0, 7, 0, 0, 0, 4, 0, 0, 0, 1][..], b"NetBSD\0\0", &199905u32.to_be_bytes()].concat());
    // Without the symbol table it is the same program.
    let y = executable(&all, &Link { symbols: false, ..Link::default() }).unwrap();
    assert!(y.len() < x.len());
    assert_eq!(x[52..data[1] as usize + data[4] as usize], y[52..data[1] as usize + data[4] as usize]);
}

#[test]
fn bytes_are_filled_in_as_the_relocation_says() {
    // The 8-bit address, which no program here can use: taken down to where it fits.
    let mut o = object_of(&[at("_start"), i("move", B, &[Arg::ImmSym("_start".into(), 0), d(0)])], &["_start"]);
    let mut plain = o.clone();
    plain.relocs[0].clear();
    let whole = executable(&[plain], &Link::default()).unwrap();
    let start = u32::from_be_bytes(whole[24..28].try_into().unwrap());
    o.relocs[0][0].add = 200 - start as i32;
    let x = executable(&[o], &Link::default()).unwrap();
    assert_eq!(x[(start - BASE) as usize..][..4], [0x10, 0x3c, 0, 200]);
}

#[test]
fn mistakes_are_said() {
    let says = |objects: &[Object], what: &str| {
        let e = executable(objects, &Link::default()).unwrap_err().msg;
        assert!(e.contains(what), "{e}");
    };
    says(&[system(false), caller(), callee()], "undefined symbol 'c_work'");
    says(&[system(false), caller(), callee(), work(), work()], "'c_work' defined twice");
    says(&[caller(), callee(), work(), system(false), object_of(&[at("_start")], &["_start"])], "'_start' defined twice");
    says(&[callee()], "undefined symbol 'write'");
    says(&[object_of(&[at("f"), i("rts", None, &[])], &["f"])], "no '_start'");
    // Each field that is too small for what has to go in: `_start` with one instruction, then
    // 40000 bytes, then `t` in the text and `v` in the data.
    let far = |first: Item| {
        let start = object_of(&[at("_start"), first, Item::Bytes(vec![0; 40000])], &["_start"]);
        let mut other = object_of(&[at("t")], &["t"]);
        variable(&mut other, "v", Sect::Data, &[0; 4]);
        [start, other]
    };
    says(&far(i("move", B, &[Arg::ImmSym("v".into(), 0), d(0)])), "'v' does not fit in 8 bits");
    says(&far(i("move", W, &[Arg::ImmSym("v".into(), 0x10000), d(0)])), "'v' does not fit in 16 bits");
    says(&far(i("bsr", B, &[to("t")])), "'t' does not fit in 8 bits");
    says(&far(i("bsr", W, &[to("t")])), "'t' does not fit in 16 bits");
    // A relocation or a symbol outside its section, and the same name twice in one object.
    let mut o = caller();
    o.relocs[0][0].at = o.text.len() as u32 - 2;
    assert!(object(&o).unwrap_err().msg.contains("outside .text"));
    let mut o = caller();
    o.symbols.push(o.symbols[0].clone());
    assert!(object(&o).unwrap_err().msg.contains("twice"));
}

#[test]
fn readelf_takes_the_files() {
    if !there(READELF) {
        return;
    }
    let dir = work_dir("readelf");
    write_objects(&dir, &[("a.o", &caller()), ("b.o", &callee()), ("s.o", &system(true))]);
    program(&dir.join("x"), &executable(&[system(true), caller(), callee(), work()], &Link::default()).unwrap());
    for f in ["a.o", "b.o", "s.o", "x"] {
        quiet(Command::new(READELF).arg("-aW").arg(dir.join(f)));
        quiet(Command::new("/usr/bin/m68k-linux-gnu-objdump").args(["-dr"]).arg(dir.join(f)));
    }
    let r = quiet(Command::new(READELF).arg("-rW").arg(dir.join("a.o")));
    for k in ["R_68K_32 ", "R_68K_16 ", "R_68K_PC32", "R_68K_PC16", "R_68K_PC8 "] {
        assert!(r.contains(k), "{k}:\n{r}");
    }
    if netbsd(&dir, "for f in a.o b.o s.o x; do $p-readelf -a $f >$f.txt 2>&1; $p-objdump -dr $f >/dev/null; $p-nm $f >/dev/null; ! grep -i -e warning -e error: $f.txt; done").is_some() {
        println!("the tools of 1.6.2 take them too");
    }
}

#[test]
fn ours_and_the_one_of_ld_behave_alike() {
    if !there(QEMU) {
        return;
    }
    let dir = work_dir("alike");
    let all = [system(false), caller(), callee(), work()];
    program(&dir.join("ours"), &executable(&all, &Link::default()).unwrap());
    assert_eq!(runs(&dir.join("ours")), said());
    if !there(LD) {
        return;
    }
    write_objects(&dir, &[("s.o", &all[0]), ("a.o", &all[1]), ("b.o", &all[2]), ("w.o", &all[3])]);
    // Low enough for the 16-bit address.
    quiet(Command::new(LD).current_dir(&dir).args(["-Ttext-segment=0x2000", "-o", "theirs", "s.o", "a.o", "b.o", "w.o"]));
    assert_eq!(runs(&dir.join("theirs")), said());
}

/// A program for NetBSD, run with the calls of NetBSD imitated.
fn under_netbsd(image: &[u8]) -> (String, i32) {
    use ku::m68k::run::{Disk, End, World};
    let mut w = World::new(Disk::Memory(Default::default()), b"");
    match w.run(image, &["x"], &[]).unwrap() {
        End::Exit(n) => (String::from_utf8(w.out).unwrap(), n as i32),
        e => panic!("{e:?}"),
    }
}

#[test]
fn ours_runs_with_the_calls_of_netbsd() {
    if there(QEMU) {
        assert_eq!(under_netbsd(&executable(&[system(true), caller(), callee(), work()], &Link::default()).unwrap()), said());
    }
}

#[test]
fn a_program_with_c_of_gcc_runs() {
    let dir = work_dir("with-c");
    let (linux, bsd) = (system(false), system(true));
    write_objects(&dir, &[("linux.o", &linux), ("netbsd.o", &bsd), ("a.o", &caller()), ("b.o", &callee()), ("w.o", &work())]);
    std::fs::write(dir.join("c.c"), C).unwrap();
    std::fs::write(dir.join("note.s"), NOTE).unwrap();
    // GCC 2.95.3 and ld 2.11.2 of NetBSD 1.6.2.
    let built = netbsd(&dir, "$p-gcc -O2 -Wall -ffreestanding -nostdinc -c -o c.o c.c\n\
        $p-ld -static -o linux-c linux.o a.o b.o c.o\n\
        $p-as -o note.o note.s\n\
        $p-ld -static -o netbsd-ld netbsd.o a.o b.o w.o note.o\n");
    if built.is_none() {
        return;
    }
    if there(QEMU) {
        assert_eq!(runs(&dir.join("linux-c")), said());
        if there(LD) {
            quiet(Command::new(LD).current_dir(&dir).args(["-Ttext-segment=0x2000", "-o", "linux-c2", "linux.o", "a.o", "b.o", "c.o"]));
            assert_eq!(runs(&dir.join("linux-c2")), said());
        }
        assert_eq!(under_netbsd(&std::fs::read(dir.join("netbsd-ld")).unwrap()), said());
    }
    // With crt0 and libc of the release: a program as `cc` would make it.
    let comp = setting("KU_NB_COMP", "src/nano68k/build/netbsd/bin162/comp.tgz");
    if !there(comp.to_str().unwrap()) {
        return;
    }
    std::fs::create_dir(dir.join("comp")).unwrap();
    quiet(Command::new("tar").arg("xzf").arg(&comp).arg("-C").arg(dir.join("comp")).args(["./usr/include", "./usr/lib/crt0.o", "./usr/lib/crtbegin.o", "./usr/lib/crtend.o", "./usr/lib/libc.a"]));
    std::os::unix::fs::symlink("m68k", dir.join("comp/usr/include/machine")).unwrap();
    netbsd(&dir, "l=comp/usr/lib\n\
        $p-gcc -O2 -Wall -DHOSTED -nostdinc -isystem comp/usr/include -c -o hosted.o c.c\n\
        $p-ld -static -o netbsd-libc $l/crt0.o $l/crtbegin.o a.o b.o hosted.o $l/libc.a $l/crtend.o\n\
        $p-readelf -l netbsd-libc >/dev/null");
    if there(QEMU) {
        let (text, status) = said();
        assert_eq!(under_netbsd(&std::fs::read(dir.join("netbsd-libc")).unwrap()), (format!("printf 308\n{text}"), status));
    }
    if let Some(out) = std::env::var_os("KU_M68K_OUT") {
        let out = PathBuf::from(out);
        std::fs::create_dir_all(&out).unwrap();
        program(&out.join("netbsd-ours"), &executable(&[bsd, caller(), callee(), work()], &Link::default()).unwrap());
        for f in ["netbsd-ld", "netbsd-libc"] {
            std::fs::copy(dir.join(f), out.join(f)).unwrap();
        }
        let (text, status) = said();
        std::fs::write(out.join("expected-ours-and-ld"), format!("{text}exit status {status}\n")).unwrap();
        std::fs::write(out.join("expected-libc"), format!("printf 308\n{text}exit status {status}\n")).unwrap();
    }
}
