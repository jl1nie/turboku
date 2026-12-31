//! The compiler written in ku (self/), running on the imitated FUZIX, stage by stage: its
//! programs do what those of the compiler written in Rust do.
use ku::codegen::{Inline, Options};
use ku::fuzix::{Disk, World};
use ku::link::Image;
use ku::project::{self, Project};
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::sync::OnceLock;
#[path = "common/device.rs"]
mod device;
#[path = "common/rules.rs"]
mod rules;
#[path = "common/programs.rs"]
mod programs;
#[path = "common/long.rs"]
mod long;
#[path = "common/limits.rs"]
mod limits;
#[path = "common/stack.rs"]
mod stack;
#[path = "common/closures.rs"]
mod closures;
#[path = "common/owned.rs"]
mod owned;
#[path = "common/collections.rs"]
mod collections;
#[path = "common/chains.rs"]
mod chains;
#[path = "common/options.rs"]
mod options;
#[path = "common/lives.rs"]
mod lives;
#[path = "common/ranges.rs"]
mod ranges;
#[path = "common/touch.rs"]
mod touch;
#[path = "common/views.rs"]
mod views;
#[path = "common/nodes.rs"]
mod nodes;
#[path = "common/marks.rs"]
mod marks;

fn home() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}
fn small() -> Options {
    Options { inline: Inline::Small, size: 30.0, ..Options::default() }
}
/// What is written in assembly.
fn texts() -> std::collections::HashMap<String, std::rc::Rc<str>> {
    ku::parts::ours().into_iter().collect()
}
/// From source files to the file between the stages, and from there to a program.
/// `opt` makes programs level and may be left out.
struct Stages {
    cache: Image,
    lex: Image,
    decl: Image,
    parse: Image,
    borrow: Image,
    lower: Image,
    opt: Image,
    gen1: Image,
    /// In place of `gen` at -O2.
    gen2: Image,
    link: Image,
    list: Image,
}
/// The compiler, and the files it needs.
fn compiler() -> &'static (Stages, BTreeMap<String, Vec<u8>>) {
    static C: OnceLock<(Stages, BTreeMap<String, Vec<u8>>)> = OnceLock::new();
    C.get_or_init(|| {
        let stage = |n: &str| Image::fuzix(Project::open(&home().join("self").join(n)).unwrap().build(&small()).unwrap().code);
        let mut d = BTreeMap::new();
        for f in ["self/lib", "targets/fuzix", "lib"] {
            for e in std::fs::read_dir(home().join(f)).unwrap() {
                let p = e.unwrap().path();
                if p.extension().is_some_and(|e| e == "ku") {
                    d.insert(format!("lib/{}", p.file_name().unwrap().to_str().unwrap()), std::fs::read(&p).unwrap());
                }
            }
        }
        d.insert("lib/parts".into(), ku::parts::file(&texts().into_iter().collect::<Vec<_>>()));
        (Stages { lex: stage("lex"), decl: stage("decl"), parse: stage("parse"), borrow: stage("borrow"), lower: stage("lower"), opt: stage("opt"), gen1: stage("gen"), gen2: stage("gen2"), link: stage("link"), cache: stage("cache"), list: stage("list") }, d)
    })
}
fn step(i: &Image, d: BTreeMap<String, Vec<u8>>, args: &[&str]) -> Result<BTreeMap<String, Vec<u8>>, String> {
    step_said(i, d, args).map(|r| r.0)
}
fn step_said(i: &Image, d: BTreeMap<String, Vec<u8>>, args: &[&str]) -> Result<(BTreeMap<String, Vec<u8>>, String), String> {
    let mut w = World::new(Disk::Memory(d), b"");
    // Only stages that say where are watched.
    w.fences = true;
    let e = w.run(i, None, args, 8_000_000_000).map_err(|e| format!("{}: {e}", args[0]))?;
    let Disk::Memory(d) = w.disk else { unreachable!() };
    let said = String::from_utf8_lossy(&e.said).into_owned();
    if e.b != 0 { Err(said) } else { Ok((d, said)) }
}
/// What the stages look for on the way: ku-list shows the mistakes, and ku-decl looks how large ku-parse
/// and ku-borrow are, whose memory lies behind them.
fn beside(c: &Stages, d: &mut BTreeMap<String, Vec<u8>>, folder: &str) {
    for (n, i) in [("ku-list", &c.list), ("ku-parse", &c.parse), ("ku-borrow", &c.borrow)] { d.insert(format!("{folder}{n}"), i.code.clone()); }
}
/// Compile files with a compiler for FUZIX: the program, or what it says.
fn with(c: &Stages, files: &[(&str, &str)], level: u8) -> Result<Image, String> {
    with_tree(c, files, level).map(|r| r.0)
}
fn with_tree(c: &Stages, files: &[(&str, &str)], level: u8) -> Result<(Image, Vec<u8>), String> {
    with_free(c, files, level).map(|r| (r.0, r.1))
}
/// Also how many bytes each stage had left when it was shortest.
fn with_free(c: &Stages, files: &[(&str, &str)], level: u8) -> Result<(Image, Vec<u8>, Vec<(&'static str, usize)>), String> {
    let mut d = compiler().1.clone();
    let mut parts = texts();
    for (n, t) in files {
        let Some(m) = n.strip_suffix(".s") else {
            d.insert(format!("src/{n}.ku"), t.as_bytes().to_vec());
            continue;
        };
        for l in t.lines().filter_map(|l| l.split_once(':')).filter(|l| l.0.starts_with(|c: char| c.is_ascii_alphabetic())) {
            parts.insert(format!("{m}.{}", l.0), ku::modules::part(t, l.0).unwrap().into());
        }
    }
    if parts.len() > texts().len() { d.insert("lib/parts".into(), ku::parts::file(&parts.into_iter().collect::<Vec<_>>())); }
    let mut free = vec![];
    let mut stage = |i: &Image, d, args: &[&'static str]| {
        let (d, said) = step_said(i, d, args)?;
        free.push((args[0], said.split(' ').next().unwrap().parse().map_err(|_| said.clone())?));
        Ok::<_, String>(d)
    };
    beside(c, &mut d, "");
    let (d, said) = step_said(&c.lex, d, &["ku-lex", "out.j", files[0].0, "src", "lib"])?;
    let first = said.split(' ').next().unwrap().parse().map_err(|_| said.clone())?;
    let d = stage(&c.decl, d, &["ku-decl", "out.j", "out.k0", "out.k"])?;
    let d = stage(&c.parse, d, &["ku-parse", "out.k0", "out.j", "out.kr", "out.k"])?;
    let d = stage(&c.borrow, d, &["ku-borrow", "out.kr", "out.j", "out.k0", "out.k"])?;
    let d = stage(&c.lower, d, &["ku-lower", "out.k0", "out.k"])?;
    let (d, k) = if level > 0 { (stage(&c.opt, d, &["ku-opt", "out.k", "out.k3"])?, "out.k3") } else { (d, "out.k") };
    let d = if level > 1 { stage(&c.gen2, d, &["ku-gen2", k, "out"])? } else { stage(&c.gen1, d, &["ku-gen", k, "out"])? };
    free.push(("ku-lex", first));
    let mut d = step(&c.link, d, &["ku-link", "out", "lib/parts"])?;
    assert!(!d.contains_key("out.t") && !d.contains_key("out.r") && !d.contains_key("out.s"));
    Ok((Image::fuzix(d.remove("out").unwrap()), d.remove("out.k").unwrap(), free))
}
/// Looks at everything in `main` and what it uses, as with -c, and makes no program.
fn all_of_it(c: &Stages, files: &[(&str, &str)]) -> Result<(), String> {
    let mut d = compiler().1.clone();
    for (n, t) in files { d.insert(format!("src/{n}.ku"), t.as_bytes().to_vec()); }
    beside(c, &mut d, "");
    let d = step(&c.lex, d, &["ku-lex", "out.j", "main", "src", "lib"])?;
    let d = step(&c.decl, d, &["ku-decl", "out.j", "out.k0", "out.k"])?;
    let d = step(&c.parse, d, &["ku-parse", "out.k0", "out.j", "out.kr", "out.k", "-c"])?;
    let d = step(&c.borrow, d, &["ku-borrow", "out.kr", "out.j", "out.k0", "out.k"])?;
    step(&c.lower, d, &["ku-lower", "out.k0", "out.k"]).map(|_| ())
}
fn rust(files: &[(String, String)], o: &Options, k: usize) -> Result<Image, String> {
    let t = project::target("fuzix").unwrap();
    let dir = std::env::temp_dir().join(format!("ku-both-{}-{k}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    for (n, t) in &files[1..] { std::fs::write(dir.join(if n.ends_with(".s") { n.clone() } else { format!("{n}.ku") }), t).unwrap() }
    let name = |e: ku::Error| {
        let e = e.in_file("main.ku");
        let f = e.file.as_ref().unwrap().rsplit('/').next().unwrap().to_string();
        format!("{f}:{}: {}", e.line, e.msg)
    };
    let p = ku::modules::load("main.ku", &files[0].1, &ku::modules::Places { dirs: vec![dir.clone()], target: t.files, ..Default::default() }).and_then(|m| ku::check(&m)).map_err(name);
    std::fs::remove_dir_all(&dir).unwrap();
    if std::env::var("ONLYCHECK").is_ok() { return p.and_then(|_| Err("ok".into())) }
    ku::link::build(&p?, o, t).map_err(|e| e.to_string())
}
fn show(r: std::thread::Result<Result<(u8, String), String>>) -> String {
    match r {
        Err(_) => "PANIC of the compiler".into(),
        Ok(Ok((n, s))) => format!("runs: {s:?} [{n}]"),
        Ok(Err(e)) => format!("says: {}", e.trim_end().replace('\n', " | ")),
    }
}
#[test]
fn both() {
    let text = std::fs::read_to_string(std::env::var("PROBE").unwrap()).unwrap();
    let mut cases: Vec<(String, Vec<(String, String)>)> = vec![];
    for l in text.lines() {
        if let Some(n) = l.strip_prefix("### ") { cases.push((n.into(), vec![("main".into(), String::new())])) }
        else if let Some(n) = l.strip_prefix("@ ") { cases.last_mut().unwrap().1.push((n.into(), String::new())) }
        else { let t = &mut cases.last_mut().unwrap().1.last_mut().unwrap().1; *t += l; *t += "\n" }
    }
    let alone = std::env::var("RUSTONLY").is_ok();
    if !alone { compiler(); }
    let next = std::sync::atomic::AtomicUsize::new(0);
    let out = std::sync::Mutex::new(vec![String::new(); cases.len()]);
    std::panic::set_hook(Box::new(|_| {}));
    std::thread::scope(|s| { for _ in 0..4 { s.spawn(|| {
        while let Some((name, files)) = { let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed); cases.get(i).map(|c| { NOW.with(|n| n.set(i)); c }) } {
            let i = NOW.with(|n| n.get());
            let f: Vec<_> = files.iter().map(|(n, t)| (&**n, &**t)).collect();
            let mut rs = vec![];
            let quick = std::env::var("QUICK").is_ok();
            for (w, o) in [("rust", Options::default()), ("rust plain", Options { search: false, inline: Inline::Off, ..Options::default() })] {
                if quick && w == "rust plain" && rs.last().is_some_and(|r: &(&str, String)| r.1.starts_with("says")) { continue }
                rs.push((w, show(std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| run(&rust(files, &o, i)?, &["x"]))))));
            }
            if !alone { for (w, l) in [("ku -O0", 0), ("ku -O2", 2)] {
                if quick && l == 2 && rs.last().is_some_and(|r| r.1.starts_with("says")) { continue }
                rs.push((w, show(std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| run(&with(&compiler().0, &f, l)?, &["x"]))))));
            } }
            if !quick && !alone && f.iter().all(|x| !x.0.ends_with(".s")) { rs.push(("ku -c", show(std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| all_of_it(&compiler().0, &f).map(|_| (0, "ok".into()))))))); }
            let mut t = format!("### {name}\n");
            let mut last = String::new();
            for (w, r) in rs { if w == "ku -c" && r.starts_with("runs") { continue } if r == last { t = t.trim_end().to_string() + &format!("  (= {w})\n") } else { t += &format!("  {w:10} {r}\n") } last = r; }
            out.lock().unwrap()[i] = t
        }
    }); } });
    for t in out.into_inner().unwrap() { print!("{t}") }
}
thread_local! { static NOW: std::cell::Cell<usize> = const { std::cell::Cell::new(0) } }
fn run(i: &Image, args: &[&str]) -> Result<(u8, String), String> {
    World::default().run(i, None, args, 60_000_000).map(|e| (e.b, String::from_utf8_lossy(&e.said).into_owned())).map_err(|e| format!("RUN: {e}"))
}

/// For each switch in ku::cnt: how many programs notice that it is off. MAX: enough of one.
#[test]
fn kills() {
    use std::sync::{Mutex, atomic::{AtomicUsize, Ordering::Relaxed}};
    let max: usize = std::env::var("MAX").ok().and_then(|m| m.parse().ok()).unwrap_or(20);
    let mut cases: Vec<(String, Vec<(String, String)>)> = vec![];
    for f in std::env::var("PROBE").unwrap().split(' ') {
        for l in std::fs::read_to_string(f).unwrap().lines() {
            if let Some(n) = l.strip_prefix("### ") { cases.push((n.into(), vec![("main".into(), String::new())])) }
            else if let Some(n) = l.strip_prefix("@ ") { cases.last_mut().unwrap().1.push((n.into(), String::new())) }
            else if let Some(c) = cases.last_mut() { let t = &mut c.1.last_mut().unwrap().1; *t += l; *t += "\n" }
        }
    }
    let new = || (0..100).map(|_| AtomicUsize::new(0)).collect::<Vec<_>>();
    let (up, kill, seen, tried) = (new(), new(), new(), new());
    let next = AtomicUsize::new(0);
    let no = AtomicUsize::new(0);
    let names: Mutex<Vec<Vec<usize>>> = Mutex::new(vec![vec![]; 100]);
    std::panic::set_hook(Box::new(|_| {}));
    let plain = Options { search: false, inline: Inline::Off, ..Options::default() };
    let outcome = |files: &[(String, String)], i: usize, n: u32, o: &Options| {
        ku::cnt::set(n);
        show(std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| run(&rust(files, o, i)?, &["x"]))))
    };
    let empty = vec![("main".to_string(), "fn main() { print(\"x {1}\") }\n".to_string())];
    ku::cnt::set(0);
    let _ = only(&empty, 9999999);
    let lib = ku::cnt::many();
    std::thread::scope(|s| { for _ in 0..4 { s.spawn(|| while let Some((i, (_, files))) = { let i = next.fetch_add(1, Relaxed); cases.get(i).map(|c| (i, c)) } {
        let refused = |n: u32| { ku::cnt::set(n); let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| only(files, i))); r.unwrap_or(true) };
        let was = refused(0);
        let ups: Vec<u32> = if was { ku::cnt::many().into_iter().filter(|(k, n)| *k < 80 && lib.get(k).is_none_or(|l| n > l)).map(|k| k.0).collect() } else {
            if !files[0].1.contains('[') || (80..87).all(|k| tried[k].load(Relaxed) >= max * 20) { continue }
            let _ = outcome(files, i, 0, &plain);
            ku::cnt::up().into_iter().filter(|k| *k >= 80).collect()
        };
        if was { no.fetch_add(1, Relaxed); }
        for k in ups {
            up[k as usize].fetch_add(1, Relaxed);
            if kill[k as usize].load(Relaxed) >= max { continue }
            tried[k as usize].fetch_add(1, Relaxed);
            if was {
                if refused(k) { continue }
                kill[k as usize].fetch_add(1, Relaxed);
                names.lock().unwrap()[k as usize].push(i);
                let (a, b) = (outcome(files, i, k, &Options::default()), outcome(files, i, k, &plain));
                if a != b || a.starts_with("says: RUN") || a.contains('\u{fffd}') || a.contains("\\u{fffd}") { seen[k as usize].fetch_add(1, Relaxed); }
            } else if tried[k as usize].load(Relaxed) < max * 20 && outcome(files, i, k, &plain) != outcome(files, i, 0, &plain) {
                kill[k as usize].fetch_add(1, Relaxed);
                seen[k as usize].fetch_add(1, Relaxed);
                names.lock().unwrap()[k as usize].push(i)
            }
        }
    }); } });
    println!("ALL {} {}", cases.len(), no.load(Relaxed));
    let names = names.into_inner().unwrap();
    for k in 1..90 { println!("KILL {k} {} {} {} {} | {}", up[k].load(Relaxed), tried[k].load(Relaxed), kill[k].load(Relaxed), seen[k].load(Relaxed), names[k].iter().take(3).map(|i| cases[*i].0.clone()).collect::<Vec<_>>().join(" ; ")) }
}
fn only(files: &[(String, String)], k: usize) -> bool {
    let t = project::target("fuzix").unwrap();
    let dir = std::env::temp_dir().join(format!("ku-kill-{}-{k}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    for (n, t) in &files[1..] { std::fs::write(dir.join(if n.ends_with(".s") { n.clone() } else { format!("{n}.ku") }), t).unwrap() }
    let p = ku::modules::load("main.ku", &files[0].1, &ku::modules::Places { dirs: vec![dir.clone()], target: t.files, ..Default::default() }).and_then(|m| ku::check(&m));
    std::fs::remove_dir_all(&dir).unwrap();
    p.is_err()
}

/// All that a file of the library has, as rows.
#[test]
fn library() {
    use ku::ast::*;
    fn ex(e: &Expr, n: &mut usize) {
        if let EK::Unsafe(_) = &e.k { *n += 1 }
        // the text of the tree is enough to find what is used
    }
    let _ = ex;
    for f in std::env::var("FILES").unwrap().split(' ') {
        let src = std::fs::read_to_string(f).unwrap();
        let lines: Vec<&str> = src.lines().collect();
        let t = ku::parser::parse(ku::lexer::lex(&src).unwrap()).unwrap();
        for i in &t.1 {
            let p = if i.public { "pub" } else { "-" };
            let sig = |l: u32| lines[l as usize - 1].split(" {").next().unwrap().trim().to_string();
            match &i.item {
                Item::Func(g) => { let d = format!("{:?}", g.body); println!("ROW {f}|{p}|fn|{}|{}|{}|{}|{}|{}", g.name, if g.bare { "unsafe fn" } else { "" }, d.matches("Unsafe(").count(), g.never, g.text.is_some() || g.body.is_empty() && lines[g.line as usize - 1].contains("extern"), sig(g.line)) }
                Item::Struct { name, own, drop, next, room, line, .. } => println!("ROW {f}|{p}|struct|{name}|{}|drop={:?} next={:?} from/new={:?}|{}", if *own { "own" } else { "" }, drop.as_ref().map(|x| &x.0), next.as_ref().map(|x| &x.0), room.as_ref().map(|x| &x.0), lines[*line as usize - 1]),
                Item::Enum { name, line, .. } => println!("ROW {f}|{p}|enum|{name}|||{}", lines[*line as usize - 1]),
                Item::Global { name, line, .. } => println!("ROW {f}|{p}|global|{name}|||{}", lines[*line as usize - 1]),
                Item::Const { name, line, .. } => println!("ROW {f}|{p}|const|{name}|||{}", lines[*line as usize - 1]),
            }
        }
    }
}
