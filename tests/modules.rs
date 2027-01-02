//! Several files, their public parts, and projects.
use ku::codegen::{Inline, Options};
use ku::modules::{self, Module, Places};
use ku::project::{self, Project};
use std::fs;
use std::path::{Path, PathBuf};

/// Files in a folder of their own; the first one is the program.
fn load(name: &str, files: &[(&str, &str)]) -> Result<Vec<Module>, String> {
    let dir = std::env::temp_dir().join(format!("ku-{}-{name}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    for (n, t) in files {
        fs::write(dir.join(format!("{n}.ku")), t).unwrap()
    }
    let r = modules::load("main.ku", files[0].1, &Places { dirs: vec![dir.clone()], target: project::TARGETS[0].files, ..Default::default() }).map_err(|e| e.to_string());
    fs::remove_dir_all(&dir).unwrap();
    r
}
fn run(name: &str, files: &[(&str, &str)]) -> u16 {
    let m = load(name, files).unwrap();
    let p = ku::check(&m).unwrap_or_else(|e| panic!("{e}"));
    let i = ku::link::build(&p, &Options::default(), &project::TARGETS[0]).unwrap();
    ku::run::call(&i, &mut ku::run::load(&i), "f", &[]).unwrap().ret
}
fn refused(name: &str, files: &[(&str, &str)], why: &str) {
    let e = load(name, files).and_then(|m| ku::check(&m).map(|_| ()).map_err(|e| e.to_string())).expect_err("accepted");
    assert!(e.contains(why), "{e}")
}
const SHAPE: &str = "
const SIDES = 4
pub const MAX: u16 = 100
pub struct Point { x: u16, y: u16 }
pub struct Two<T> { a: T, b: T }
pub enum Shape { Dot, Line(u16), Box(Point, u8) }
pub var seen: u16
pub let table: [2]fn(u16) -> u16 = [half, twice]
fn half(n: u16) -> u16 { return n / 2 }
pub fn twice(n: u16) -> u16 { return n * 2 }
pub fn at(x: u16) -> Point { return Point(x, SIDES) }
pub fn size(s: &Shape) -> u16 { seen += 1
 match s.* { Dot => return 0, Line(n) => return n, Box(p, n) => return p.x + u16(n) } }
";
#[test]
fn names_of_other_files() {
    let t = |n: &str, b: &str, want: u16| assert_eq!(run(n, &[("main", &format!("use shape\nfn f() -> u16 {{ {b} }}")), ("shape", SHAPE)]), want, "{b}");
    t("a", "return shape.twice(shape.MAX) + shape.seen", 200);
    t("b", "let p = shape.at(3)\n return p.x * 10 + p.y", 34);
    t("c", "let p: shape.Point = shape.Point(5, 6)\n let shape.Point(a, b) = p\n return a * 10 + b", 56);
    t("d", "var s = shape.Shape.Line(7)\n let a = shape.size(&s)\n s = shape.Shape.Box(shape.at(1), 2)\n return (a * 10 + shape.size(&s)) * 10 + shape.seen", 732);
    t("e", "let s = shape.Shape.Box(shape.at(9), 2)\n match s { Dot => return 0, shape.Shape.Line(n) => return n, shape.Shape.Box(p, n) => return p.x * 10 + u16(n) }", 92);
    t("g", "let w: shape.Two<u16> = shape.Two(3, 4)\n return w.a * w.b", 12);
    t("h", "return shape.table[0](10) * 100 + shape.table[1](10)", 520);
    t("i", "let g = shape.twice\n return g(4)", 8);
    // A variable hides a file; the same names in two files do not meet.
    t("j", "let shape = 5\n return shape + 1", 6);
    t("k", "return half(9) + shape.twice(1) }\nfn half(n: u16) -> u16 { return n", 11);
    assert_eq!(run("l", &[("main", "use a\nuse b\nfn f() -> u16 { return a.n() * 10 + b.n() }"), ("a", "use b\npub fn n() -> u16 { return b.n() + 1 }"), ("b", "pub fn n() -> u16 { return 3 }")]), 43);
}
#[test]
fn what_a_file_keeps_to_itself() {
    let t = |n: &str, b: &str, why: &str| refused(n, &[("main", &format!("use shape\nfn f() {{ {b} }}")), ("shape", SHAPE)], why);
    t("m", "shape.half(3)", "'half' in shape.ku is not pub");
    t("n", "let x = shape.SIDES", "'SIDES' in shape.ku is not pub");
    t("o", "shape.third(3)", "shape.ku has no 'third'");
    t("p", "let x = shape", "is a file");
    t("q", "let x = Dot", "'Dot' is not defined");
    t("r", "let x = other.y", "'other' is not defined");
    refused("s", &[("main", "use nothing\nfn f() {}")], "main.ku:1: there is no nothing.ku");
    refused("t", &[("main", "use a\nfn f() {}"), ("a", "use b\nfn x() {}"), ("b", "use a\nfn y() {}")], "circle: a -> b -> a");
    refused("u", &[("main", "use a\nfn f() {}"), ("a", "struct P { a: u8 }\npub fn g(p: *P) {}")], "'g' is pub, but its type mentions 'P', which is not");
    refused("v", &[("main", "use a\nfn a() {}"), ("a", "")], "is the name of a file used here");
    refused("w", &[("main", "fn f() {}\nuse a"), ("a", "")], "'use' comes before");
    // Mistakes name the file they are in.
    refused("x", &[("main", "use a\nfn f() {}"), ("a", "\n\nfn g() { let x: u8 = 300 }")], "a.ku:3: 300 does not fit in u8");
}
#[test]
fn owned_values_of_another_file() {
    let file = "
pub own struct File { id: u8 } drop close
pub fn open(n: u8) -> File { return File(n) }
pub fn id(f: &File) -> u8 { return f.id }
pub fn close(f: File) { let File(n) = f }
";
    let t = |b: &str, why: &str| {
        let main = format!("use file\n{b}");
        refused("own", &[("main", &main), ("file", file)], why)
    };
    assert_eq!(run("y", &[("main", "use file\nfn f() -> u16 { let a = file.open(6)\n let n = file.id(&a)\n file.close(a)\n return u16(n) }"), ("file", file)]), 6);
    t("fn f() { file.close(file.File(3)) }", "only the file that defines file.File can make one");
    t("fn f(a: file.File) { let file.File(n) = a }", "can take one apart");
    t("fn f(a: &file.File) -> u8 { return a.id }", "can look into one");
    t("fn f(a: &file.File) { a.id = 7 }", "can look into one");
    assert_eq!(run("z", &[("main", "use file\nfn g(a: file.File) { }\nfn f() -> u16 { g(file.open(6))\n return 1 }"), ("file", file)]), 1);
    t("var g: file.File", "out of nothing");
    t("var g: [3]file.File", "out of nothing");
    t("enum E { A(file.File), B }\nvar g: E", "out of nothing");
}
fn example(n: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("examples").join(n)
}
#[test]
fn projects() {
    let o = Options::default();
    let p = Project::find(&example("notes/src")).unwrap();
    let i = p.build(&o).unwrap();
    assert_eq!(ku::run::machine(&i, 1_000_000).unwrap().0, b"5 bytes, 3 slots free\n");
    // Only what main reaches is in the image.
    let i = p.build(&Options { inline: Inline::Off, ..o.clone() }).unwrap();
    assert!(i.syms.contains_key("ring.take") && !i.syms.contains_key("file.test_slots") && !i.syms.contains_key("con.puthex"));
    let names = |n: &str| Project::open(&example(n)).unwrap().test(&o).unwrap().into_iter().map(|t| (t.0, t.1)).collect::<Vec<_>>();
    assert_eq!(names("notes"), [("file.test_slots".to_string(), true), ("full.ku: test_fifth_file".into(), true)]);
    assert_eq!(names("words"), [("lex.ku: test_tokens".to_string(), true)]);
    let w = Project::open(&example("words")).unwrap().build(&o).unwrap();
    assert_eq!(ku::run::machine(&w, 1_000_000).unwrap().0, b"sum 2\na 1\nb 2\n");
    assert_eq!(names("ring"), [("test_order".to_string(), true), ("test_full".into(), true)]);
    // A new one builds, runs and passes its test; a failing test says so.
    let d = std::env::temp_dir().join(format!("ku-new-{}", std::process::id()));
    let _ = fs::remove_dir_all(&d);
    project::new(&d, &project::TARGETS[0]).unwrap();
    assert!(project::new(&d, &project::TARGETS[0]).unwrap_err().contains("is there already"));
    let p = Project::open(&d).unwrap();
    assert_eq!(ku::run::machine(&p.build(&o).unwrap(), 1_000_000).unwrap().0, b"Hello from ku: 42\n");
    assert!(p.test(&o).unwrap()[0].1);
    let main = fs::read_to_string(d.join("src/main.ku")).unwrap();
    fs::write(d.join("src/main.ku"), main.replace("== 42", "== 43")).unwrap();
    assert!(!p.test(&o).unwrap()[0].1);
    fs::remove_dir_all(&d).unwrap();
}
#[test]
fn settings() {
    let s = project::settings("# a comment\nname = \"a-b\"\n\n[deps]\nring = \"../ring\"   # near\n").unwrap();
    assert_eq!((s.name.as_str(), s.target.as_str(), s.deps.len()), ("a-b", "multicomp", 1));
    for (t, why) in [("target = \"x\"", "name = "), ("name = x", "line 1"), ("name = \"x\"\ncolour = \"y\"", "'colour' is not a setting"), ("name = \"a/b\"", "more than letters"), ("name = \"x\"\n[bin]", "only [deps]")] {
        assert!(project::settings(t).unwrap_err().contains(why), "{t}")
    }
}
/// A file can be translated with nothing but the public parts of the files it uses:
/// the code of its functions is the same, name for name, as in the whole program. Only
/// inlining across files needs the bodies.
#[test]
fn public_parts_are_enough() {
    let p = Places { dirs: vec![example("notes/src"), example("ring/src")], target: project::TARGETS[0].files, ..Default::default() };
    let all = modules::load("main.ku", &fs::read_to_string(example("notes/src/main.ku")).unwrap(), &p).unwrap();
    let code = |m: &[Module]| {
        let p = ku::check(m).unwrap();
        // Everything is kept: there is no main to start from.
        let roots: Vec<String> = p.funcs.iter().map(|f| f.name.clone()).collect();
        let i = ku::link::build_for(&p, &Options { inline: Inline::Off, ..Options::default() }, &ku::link::Start { target: &project::TARGETS[0], code: ku::project::STOP, roots: &roots }).unwrap();
        // Text without addresses, by function; strings have numbers that depend on the whole.
        let mut v: Vec<(String, Vec<String>)> = Vec::new();
        for (_, b, t) in &i.listing {
            if b.is_empty() && t.ends_with(':') && roots.contains(&t.trim_end_matches(':').to_string()) {
                v.push((t.clone(), vec![]))
            } else if let Some(l) = v.last_mut() {
                l.1.push(if t.contains("str.") { "a string".into() } else {
                    // How far away a routine is depends on the whole.
                    t.replace("lbsr ", "bsr  ")
                })
            }
        }
        v
    };
    let whole = code(&all);
    for me in 0..all.len() {
        let part: Vec<Module> = all.iter().enumerate().map(|(n, m)| if n == me { m.clone() } else { modules::public(m) }).collect();
        let mine = code(&part);
        let mut n = 0;
        for t in &all[me].items {
            let ku::ast::Item::Func(f) = &t.item else { continue };
            let full = if all[me].name.is_empty() { format!("{}:", f.name) } else { format!("{}.{}:", all[me].name, f.name) };
            let get = |v: &[(String, Vec<String>)]| v.iter().find(|x| x.0 == full).unwrap().1.clone();
            // The last function is followed by constants, which differ.
            let cut = |mut v: Vec<String>| {
                if let Some(k) = v.iter().position(|l| ["__", "const.", "range."].iter().any(|n| l.starts_with(n))) { v.truncate(k) }
                v
            };
            assert_eq!(cut(get(&mine)), cut(get(&whole)), "{full}");
            n += 1
        }
        assert!(n > 0)
    }
}
/// What comes with ku, all of it. In the programs that use it nobody looks at what is not used: so this has to.
#[test]
fn all_that_comes_with_ku_is_right() {
    let home = Path::new(env!("CARGO_MANIFEST_DIR"));
    for t in project::TARGETS {
        let dirs = vec![home.join("lib"), home.join("targets").join(t.name)];
        let files: Vec<String> = dirs.iter().flat_map(|d| fs::read_dir(d).unwrap()).filter_map(|e| e.unwrap().file_name().to_str()?.strip_suffix(".ku").map(String::from)).collect();
        assert!(files.len() > 5);
        let src = files.iter().map(|f| format!("use {f}\n")).collect::<String>() + "fn main() { }\n";
        // As files of the program: then all counts.
        let m = modules::load("all.ku", &src, &Places { dirs, target: t.files, ..Default::default() }).unwrap_or_else(|e| panic!("{e}"));
        assert_eq!(m.len(), files.len() + 1);
        ku::check(&m).unwrap_or_else(|e| panic!("{e}"));
    }
}
/// Every program of this repository but the compiler itself, which `selfhost` builds, and what the proof before this
/// one tried, which has the library of that time: also those that no other
/// test runs by itself, as they need a machine for it.
#[test]
fn every_program_here_compiles() {
    fn walk(d: &Path, out: &mut Vec<PathBuf>) {
        for e in fs::read_dir(d).unwrap() {
            let p = e.unwrap().path();
            let n = p.file_name().unwrap().to_string_lossy();
            if p.is_dir() {
                if !n.starts_with('.') && !(p.ends_with("verify/lean") || p.ends_with("verify/found")) && n != "target" && n != "build" && (n != "self" || d != Path::new(env!("CARGO_MANIFEST_DIR"))) { walk(&p, out) }
            } else if n.ends_with(".ku") {
                out.push(p.clone())
            }
        }
    }
    let mut all = vec![];
    walk(Path::new(env!("CARGO_MANIFEST_DIR")), &mut all);
    let (mut many, mut bad) = (0, vec![]);
    for p in all {
        let src = fs::read_to_string(&p).unwrap();
        if !src.lines().any(|l| l.starts_with("fn main(") || l.starts_with("pub fn main(")) { continue }
        many += 1;
        let dir = p.parent().unwrap().to_path_buf();
        if let Some(top) = dir.parent()
            && top.join("ku.toml").exists()
        {
            if let Err(e) = Project::open(top).and_then(|p| p.check(&Default::default())) { bad.push(format!("{}: {e}", p.display())) }
            continue;
        }
        // One of the two has what it uses.
        let r = ["multicomp", "fuzix"].map(|t| {
            let t = project::target(t).unwrap();
            modules::load(p.file_name().unwrap().to_str().unwrap(), &src, &Places { dirs: vec![dir.clone()], target: t.files, ..Default::default() }).and_then(|m| ku::check(&m))
        });
        if let [Err(_), Err(e)] = r { bad.push(format!("{}: {e}", p.display())) }
    }
    assert!(many > 40, "only {many} programs");
    assert!(bad.is_empty(), "{}", bad.join("\n"))
}
