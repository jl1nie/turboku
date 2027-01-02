//! What a change of the compilers changes: the version from before and the present one at work on the
//! same sources. The programs should be the same, byte for byte, when a change is not about the code
//! that is made; and there are the sizes of the compiler, its cycles, the free memory of every stage
//! and how much goes into one function.
//!   KU_BEFORE=main cargo test --release --test before -- --ignored --nocapture
//! KU_BEFORE is a commit, a tag or a branch (main), KU_THREADS says how many at a time (4), and with
//! KU_LIMITS=0 it does not look for how much goes in. All it writes is in target/before.
use ku::fuzix::{Disk, Turn, World};
use ku::link::Image;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
#[path = "common/limits.rs"]
mod limits;
#[path = "common/owned.rs"]
#[allow(dead_code)]
mod owned;

type Files = BTreeMap<String, Vec<u8>>;
/// The programs of the compiler, the longest work first.
const NAMES: [&str; 15] = ["lower", "parse", "decl", "gen2", "opt", "tku", "gen", "borrow", "tree", "list", "lex", "pack", "cache", "link", "ku"];
const MOST: u64 = 60_000_000_000;
fn threads() -> usize { std::env::var("KU_THREADS").ok().and_then(|v| v.parse().ok()).unwrap_or(4) }
/// Each of them, some at a time, in the order they came in.
fn each<A: Sync, B: Send>(l: &[A], f: impl Fn(&A) -> B + Sync) -> Vec<B> {
    let (next, made) = (AtomicUsize::new(0), Mutex::new(BTreeMap::new()));
    std::thread::scope(|s| for _ in 0..threads() {
        s.spawn(|| while let Some((k, a)) = { let k = next.fetch_add(1, Relaxed); l.get(k).map(|a| (k, a)) } {
            let b = f(a);
            made.lock().unwrap().insert(k, b);
        });
    });
    made.into_inner().unwrap().into_values().collect()
}
fn add(d: &mut Files, p: &Path, n: &str) {
    for e in std::fs::read_dir(p).unwrap_or_else(|e| panic!("{}: {e}", p.display())) {
        let e = e.unwrap();
        let f = e.file_name().into_string().unwrap();
        if f == "build" { continue }
        let to = format!("{n}/{f}");
        if e.path().is_dir() { add(d, &e.path(), &to) } else { d.insert(to, std::fs::read(e.path()).unwrap()); }
    }
}
fn done(c: &mut Command) -> String {
    let o = c.output().unwrap_or_else(|e| panic!("{c:?}: {e}"));
    assert!(o.status.success(), "{c:?}: {}", String::from_utf8_lossy(&o.stderr));
    String::from_utf8(o.stdout).unwrap().trim().to_string()
}

/// One version of the compilers: where its sources are, and the one written in Rust.
struct Version { home: PathBuf, rust: PathBuf }
/// The one from before, taken out of git and built.
fn before(at: &Path, name: &str) -> Version {
    let here = Path::new(env!("CARGO_MANIFEST_DIR"));
    let git = |a: &[&str]| done(Command::new("git").current_dir(here).args(a));
    let id = git(&["rev-parse", "--verify", &format!("{name}^{{commit}}")]);
    eprintln!("before is {}", git(&["log", "-1", "--format=%h %s", &id]));
    let home = at.join(&id);
    if !home.join("Cargo.toml").exists() {
        std::fs::create_dir_all(&home).unwrap();
        done(Command::new("git").current_dir(here).env("GIT_INDEX_FILE", home.join("index")).arg("--work-tree").arg(&home).args(["checkout", &id, "--", "."]));
    }
    let made = at.join("rust");
    done(Command::new(env!("CARGO")).current_dir(&home).env("CARGO_TARGET_DIR", &made).args(["build", "--release", "--bin", "ku"]));
    let rust = home.join("ku-of-then");
    std::fs::copy(made.join("release/ku").with_extension(std::env::consts::EXE_EXTENSION), &rust).unwrap();
    Version { home, rust }
}

/// What a set of stages has made of a program, or what it says; the cycles; and of each stage its
/// cycles and the bytes it had left when it was shortest.
struct Made { code: Result<Vec<u8>, String>, cycles: u64, stages: Vec<(String, u64, Option<usize>)> }
fn stages(set: &Files, src: &Files, what: &str, level: u8, measure: bool) -> Made {
    let mut d = src.clone();
    d.extend(set.iter().map(|(n, b)| (format!("kit/{n}"), b.clone())));
    let mut w = World::new(Disk::Memory(d), b"");
    if measure { w.turns = Some(vec![]) }
    let r = w.run(&Image::fuzix(set["ku"].clone()), None, &["ku", &format!("-O{level}"), "-L", "kit", what], MOST);
    let turns: Vec<Turn> = w.turns.take().unwrap_or_default();
    let Disk::Memory(mut d) = w.disk else { unreachable!() };
    let end = r.as_ref().map_or(0, |e| e.cycles);
    let n = what.rsplit('/').next().unwrap();
    let to = match n.strip_suffix(".ku") { Some(_) => what[..what.len() - 3].into(), None if n == "tku" || n == "ku" => format!("{what}/build/{n}"), None => format!("{what}/build/ku-{n}") };
    let code = match &r {
        Ok(e) if e.b == 0 => Ok(d.remove(&to).unwrap_or_else(|| panic!("no {to}: {}", String::from_utf8_lossy(&e.said)))),
        Ok(e) => Err(String::from_utf8_lossy(&e.said).trim().to_string()),
        Err(e) => Err(format!("goes wrong: {e}")),
    };
    let stages = turns.iter().enumerate().map(|(k, t)| {
        // Without the arguments behind --, a stage says how much it had left.
        let args: Vec<&str> = t.args.iter().map(|a| a.as_str()).take_while(|a| *a != "--").collect();
        let said = World::new(Disk::Memory(t.disk.clone()), b"").run(&Image::fuzix(t.disk[&t.name].clone()), None, &args, MOST).map(|e| String::from_utf8_lossy(&e.said).into_owned());
        let left = said.ok().and_then(|s| s.split(' ').next()?.trim().parse().ok());
        (t.name.rsplit('/').next().unwrap().to_string(), turns.get(k + 1).map_or(end, |n| n.from) - t.from, left)
    }).collect();
    Made { code, cycles: end, stages }
}
/// All programs of the compiler and tku, by a set.
fn all(set: &Files, src: &Files, level: u8, measure: bool) -> Vec<Made> {
    each(&NAMES, |n| stages(set, src, &if *n == "tku" { n.to_string() } else { format!("self/{n}") }, level, measure))
}
fn file(n: &str) -> String { if n == "tku" || n == "ku" { n.into() } else { format!("ku-{n}") } }
/// The set that a set makes with -O2: with this one people work.
fn next(set: &Files, src: &Files) -> Files {
    let mut to = set.clone();
    for (n, m) in NAMES.iter().zip(all(set, src, 2, false)) { to.insert(file(n), m.code.unwrap_or_else(|e| panic!("{n}: {e}"))); }
    to
}
fn million(n: u64) -> String { format!("{:.1} M", n as f64 / 1e6) }
fn change(a: u64, b: u64) -> String { format!("{:+.2} %", (b as f64 / a as f64 - 1.0) * 100.0) }
/// The cycles and the free memory of every stage, and which program was the one with least.
fn by_stage(l: &[Made], count: &[bool]) -> BTreeMap<String, (u64, usize, &'static str)> {
    let mut by = BTreeMap::new();
    for ((n, m), _) in NAMES.iter().zip(l).zip(count).filter(|x| *x.1) {
        for (s, c, left) in &m.stages {
            let e = by.entry(s.clone()).or_insert((0, usize::MAX, ""));
            e.0 += c;
            if let Some(l) = left && *l < e.1 { (e.1, e.2) = (*l, n) }
        }
    }
    by
}
fn left(n: usize) -> String { if n == usize::MAX { "?".into() } else { n.to_string() } }

#[test]
#[ignore]
fn before_and_now() {
    let at = Path::new(env!("CARGO_MANIFEST_DIR")).join("target/before");
    std::fs::create_dir_all(&at).unwrap();
    let old = before(&at, &std::env::var("KU_BEFORE").unwrap_or("main".into()));
    let new = Version { home: env!("CARGO_MANIFEST_DIR").into(), rust: env!("CARGO_BIN_EXE_ku").into() };
    let (mut odd, mut worse) = (vec![], vec![]);

    // ---- the compiler written in Rust, on the sources from before ----
    let mut work: Vec<(String, PathBuf)> = NAMES.iter().map(|n| (n.to_string(), if *n == "tku" { old.home.join("tku") } else { old.home.join("self").join(n) })).collect();
    for d in ["examples", "tests"] {
        for e in std::fs::read_dir(old.home.join(d)).unwrap() {
            let p = e.unwrap().path();
            if p.extension().is_some_and(|e| e == "ku") { work.push((format!("{d}/{}", p.file_name().unwrap().to_str().unwrap()), p)) }
        }
    }
    let tries: Vec<_> = work.iter().flat_map(|w| ["--size", "--plain", ""].map(|o| (w, o))).filter(|(w, o)| *o == "--size" || w.0.ends_with(".ku")).collect();
    let rust = each(&tries, |((n, p), o)| {
        let [a, b] = [&old, &new].map(|v| {
            let to = at.join(format!("{}{o}-{}", n.replace('/', "-"), if std::ptr::eq(v, &old) { "before" } else { "now" }));
            let mut c = Command::new(&v.rust);
            c.args(["build", "--target", "fuzix", "-o"]).arg(&to).args((!o.is_empty()).then_some(o));
            if p.is_dir() { c.current_dir(p) } else { c.arg(p) };
            let r = c.output().unwrap();
            let made = if r.status.success() { Ok(std::fs::read(&to).unwrap()) } else { Err(String::from_utf8_lossy(&r.stderr).into_owned()) };
            std::fs::remove_file(&to).ok();
            made
        });
        (a == b, a.map(|a| a.len()), b.map(|b| b.len()))
    });
    println!("\nThe Rust version, the compiler and tku from before with --size, and {} other programs also with --plain and as they are: {} of {} are the same", work.len() - NAMES.len(), rust.iter().filter(|r| r.0).count(), rust.len());
    for (((n, _), o), (same, a, b)) in tries.iter().zip(&rust) {
        if !same { odd.push(format!("Rust {o} {n}: {a:?} bytes, now {b:?}")) }
    }

    // ---- the one written in ku ----
    let sources = |v: &Version| { let mut d = Files::new(); add(&mut d, &v.home.join("self"), "self"); add(&mut d, &v.home.join("tku"), "tku"); add(&mut d, &v.home.join("examples"), "examples"); d };
    let src = [sources(&old), sources(&new)];
    let kits: Vec<Files> = each(&[&old, &new], |v| {
        let to = at.join(if std::ptr::eq(*v, &old) { "kit-before" } else { "kit-now" });
        if to.exists() { std::fs::remove_dir_all(&to).unwrap() }
        done(Command::new(&v.rust).arg("kit").arg(&to));
        let mut d = Files::new();
        add(&mut d, &to, "");
        d.into_iter().map(|(n, b)| (n[1..].to_string(), b)).collect()
    });
    let sets = [next(&kits[0], &src[0]), next(&kits[1], &src[1])];
    // Both on the sources from before, and the present one on its own too.
    let same_sources = NAMES.iter().all(|n| { let p = if *n == "tku" { "tku/".to_string() } else { "self/".to_string() }; src[0].iter().filter(|f| f.0.starts_with(&p)).eq(src[1].iter().filter(|f| f.0.starts_with(&p))) });
    let [a, b] = [&sets[0], &sets[1]].map(|s| all(s, &src[0], 2, true));
    let own = (!same_sources).then(|| all(&sets[1], &src[1], 2, true));
    let [a0, b0] = [&sets[0], &sets[1]].map(|s| all(s, &src[0], 0, false));
    let examples: Vec<&String> = src[0].keys().filter(|n| n.starts_with("examples/") && n.ends_with(".ku") && n.matches('/').count() == 1).collect();
    let [ae, be] = [&sets[0], &sets[1]].map(|s| each(&examples, |n| { let d = [("m.ku".to_string(), src[0][*n].clone())].into(); stages(s, &d, "m.ku", 2, false) }));
    let mut same = 0;
    let mut look = |what: &str, n: &str, a: &Made, b: &Made| {
        let len = |m: &Made| match &m.code { Ok(c) => format!("{} bytes", c.len()), Err(e) => e.lines().next().unwrap_or("").to_string() };
        if a.code == b.code { same += 1 } else { odd.push(format!("ku {what} {n}: {}, now {}", len(a), len(b))) }
    };
    for (k, n) in NAMES.iter().enumerate() { look("-O2", n, &a[k], &b[k]); look("-O0", n, &a0[k], &b0[k]) }
    for (k, n) in examples.iter().enumerate() { look("-O2", n, &ae[k], &be[k]) }
    println!("The ku version, the compiler and tku from before with -O0 and -O2, and {} examples with -O2: {same} of {} are the same", examples.len(), NAMES.len() * 2 + examples.len());
    for o in &odd { println!("  another program: {o}") }

    println!("\nSize of the compiler as it makes itself with -O2 (the sources of each)");
    let mut sums = [0, 0];
    for n in NAMES {
        let [x, y] = [0, 1].map(|k| { let l = sets[k][&file(n)].len(); sums[k] += l; l });
        println!("  {:10} {x:7} {y:7}  {:+}", file(n), y as i64 - x as i64)
    }
    println!("  {:10} {:7} {:7}  {:+}", "all", sums[0], sums[1], sums[1] as i64 - sums[0] as i64);

    // What one of them does not take cannot be compared.
    let both: Vec<bool> = a.iter().zip(&b).map(|(a, b)| a.code.is_ok() && b.code.is_ok()).collect();
    let cycles = |l: &[Made], count: &[bool]| l.iter().zip(count).filter(|x| *x.1).map(|m| m.0.cycles).sum::<u64>();
    println!("\nWhile they compile {} programs of the compiler and tku from before with -O2: cycles, and the bytes each stage had left when it was shortest", both.iter().filter(|b| **b).count());
    let every = [true; NAMES.len()];
    let (x, y, z) = (by_stage(&a, &both), by_stage(&b, &both), own.as_ref().map(|o| by_stage(o, &every)));
    println!("  {:10} {:>11} {:>11} {:>9}   {:>14} {:>14}{}", "", "before", "now", "", "before", "now", if own.is_some() { "   now, all of its own sources" } else { "" });
    for (s, (c, l, n)) in &x {
        let Some((d, m, o)) = y.get(s) else { println!("  {s}: not there now"); continue };
        let more = z.as_ref().and_then(|z| z.get(s));
        println!("  {s:10} {:>11} {:>11} {:>9}   {:>14} {:>14}{}", million(*c), million(*d), change(*c, *d), format!("{} ({n})", left(*l)), format!("{} ({o})", left(*m)), more.map_or(String::new(), |(_, l, n)| format!("   {} ({n})", left(*l))));
        let (now, of) = [Some((*m, *o)), more.map(|m| (m.1, m.2))].into_iter().flatten().min().unwrap();
        if now < 4096 && now < *l { worse.push(format!("only {now} bytes left in {s} for {of}")) }
    }
    println!("  {:10} {:>11} {:>11} {:>9}{}", "all", million(cycles(&a, &both)), million(cycles(&b, &both)), change(cycles(&a, &both), cycles(&b, &both)), own.as_ref().map_or(String::new(), |o| format!("   {} for all of its own sources", million(cycles(o, &every)))));

    if std::env::var("KU_LIMITS").as_deref() != Ok("0") {
        println!("\nHow many go into one function, with -O0 and with -O2");
        let ways = limits::ways();
        let tries: Vec<_> = ways.iter().flat_map(|w| [0, 2].map(|l| (w, l))).collect();
        let r = each(&tries, |(w, level)| [0, 1].map(|k| {
            let goes = |n: usize| {
                let mut d = Files::new();
                d.insert("m.ku".into(), w.program(n).into_bytes());
                match stages(&sets[k], &d, "m.ku", *level, false).code {
                    Ok(_) => Ok(()),
                    Err(e) if e.starts_with("goes wrong") => Err(Some(e)),
                    Err(_) => Err(None),
                }
            };
            let (mut yes, mut no, mut bad) = (0, 8, None);
            let mut go = |n: usize| goes(n).map_err(|e| if e.is_some() { bad = e.map(|e| format!("{n}: {e}")) }).is_ok();
            while no < 1000 && go(no) { (yes, no) = (no, no * 2) }
            while no - yes > 1 { let n = (yes + no) / 2; if go(n) { yes = n } else { no = n } }
            (yes, bad)
        }));
        for (w, r) in ways.iter().zip(r.chunks(2)) {
            let show = |r: &[(usize, Option<String>); 2]| format!("{:4} {:4} {:6}", r[0].0, r[1].0, if r[0].0 == r[1].0 { String::new() } else { format!("{:+}", r[1].0 as i64 - r[0].0 as i64) });
            println!("  {:44} {}  {}", w.name, show(&r[0]), show(&r[1]));
            for (l, r) in [0, 2].iter().zip(r) {
                if let Some(e) = &r[1].1 { worse.push(format!("-O{l}, {}: {e}", w.name)) }
                if r[1].0 < w.least[l / 2] { worse.push(format!("-O{l}, {}: only {}", w.name, r[1].0)) }
            }
        }
    }
    println!();
    for w in &worse { println!("Worse than before: {w}") }
    println!("{}", if odd.is_empty() { "All programs are the same." } else { "Some programs are others, see above. That is as it should be only if the change is about them." });
    assert!(worse.is_empty())
}
