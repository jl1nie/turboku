//! Whole programs made by chance, compiled by both compilers with every setting: they have to do
//! what LANGUAGE.md says (`common/meaning.rs` works it out without a compiler), an index outside
//! has to stop them where it is, and what one compiler refuses the other refuses too.
//!
//! The tests take the same few programs every time. To look for more:
//!   KU_COMPARE=5000 KU_SEED=100000 cargo test --release --test compare
//! KU_THREADS says how many at a time (3), KU_KEEP a folder for what was found, cut down.
use ku::codegen::{Inline, Options, Range};
use ku::fuzix::{Disk, World};
use ku::link::Image;
use ku::project::{self, Project};
use std::collections::BTreeMap;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::sync::{Mutex, OnceLock};
#[path = "common/programs.rs"]
#[allow(dead_code)]
mod programs;
mod common {
    pub mod bend;
    pub mod held;
    pub mod make;
    #[allow(dead_code)]
    pub mod marks;
    pub mod meaning;
    pub mod near;
    pub mod shrink;
    pub mod tree;
}
use common::bend::bend;
use common::held::{self, Want};
use common::make::{self, Kind};
use common::meaning::{self, Did, End};
use common::near;
use common::shrink;
use common::tree::Prog;

type Files = BTreeMap<String, Vec<u8>>;
fn home() -> PathBuf { PathBuf::from(env!("CARGO_MANIFEST_DIR")) }
fn fuzix() -> &'static project::Target { project::target("fuzix").unwrap() }
fn env(n: &str, d: u64) -> u64 { std::env::var(n).ok().and_then(|v| v.parse().ok()).unwrap_or(d) }

// ---- the two compilers ----
fn settings() -> [(&'static str, Options); 7] {
    // Not as long as the search may go on by itself; what it finds is as good a test.
    let o = || Options { effort: 10_000, ..Options::default() };
    [("standard", o()), ("--plain", Options { search: false, ..o() }), ("--size", Options { size: 30.0, ..o() }), ("--no-inline", Options { inline: Inline::Off, ..o() }), ("--small-inline", Options { inline: Inline::Small, ..o() }), ("--all-inline", Options { inline: Inline::All, ..o() }), ("--no-range-checks", Options { range: Range::None, ..o() })]
}
const LEVELS: [&str; 3] = ["ku -O0", "ku -O1", "ku -O2"];
/// The stages of the one written in ku, and the files that it needs.
fn stages() -> &'static (BTreeMap<&'static str, Vec<u8>>, Files) {
    static C: OnceLock<(BTreeMap<&'static str, Vec<u8>>, Files)> = OnceLock::new();
    C.get_or_init(|| {
        let small = || Options { inline: Inline::Off, size: 30.0, ..Options::default() };
        let s = std::thread::scope(|s| {
            let l = ["lex", "decl", "parse", "tree", "borrow", "lower", "opt", "gen", "gen2", "link", "list"].map(|n| (n, s.spawn(move || Project::open(&home().join("self").join(n)).unwrap().build(&small()).unwrap().code)));
            l.into_iter().map(|(n, t)| (n, t.join().unwrap())).collect()
        });
        let mut d = Files::new();
        for f in ["self/lib", "targets/fuzix", "lib"] {
            for e in std::fs::read_dir(home().join(f)).unwrap() {
                let p = e.unwrap().path();
                if p.extension().is_some_and(|e| e == "ku") { d.insert(format!("lib/{}", p.file_name().unwrap().to_str().unwrap()), std::fs::read(&p).unwrap()); }
            }
        }
        d.insert("lib/parts".into(), ku::parts::file(&ku::parts::ours()));
        (s, d)
    })
}
fn step(n: &str, d: Files, args: &[&str]) -> Result<Files, String> {
    let mut w = World::new(Disk::Memory(d), b"");
    let e = w.run(&Image::fuzix(stages().0[n].clone()), None, args, 8_000_000_000).map_err(|e| format!("THE STAGE {n}: {e}"))?;
    let Disk::Memory(d) = w.disk else { unreachable!() };
    let said = String::from_utf8_lossy(&e.said).into_owned();
    // A mistake gives 1; this is one of the stage itself.
    if e.b == 255 { return Err(format!("THE STAGE {n}: {said}")) }
    if e.b != 0 { Err(said) } else { Ok(d) }
}
/// As far as the tree that all levels start from; with `all`, only to look for mistakes.
fn tree(src: &str, all: bool) -> Result<Files, String> {
    let mut d = stages().1.clone();
    d.insert("src/main.ku".into(), src.into());
    for n in ["list", "parse", "tree"] { d.insert(format!("ku-{n}"), stages().0[n].clone()); }
    let d = step("lex", d, &["ku-lex", "out.j", "main", "src", "lib"])?;
    let d = step("decl", d, &["ku-decl", "out.j", "out.k0", "out.k"])?;
    let d = step("parse", d, if all { &["ku-parse", "out.k0", "out.j", "out.kr", "out.k", "-c"] } else { &["ku-parse", "out.k0", "out.j", "out.kr", "out.k"] })?;
    let d = step("tree", d, &["ku-tree", "out.kr", "out.j", "out.k0", "out.k"])?;
    let d = step("borrow", d, &["ku-borrow", "out.kr", "out.j", "out.k0", "out.k"])?;
    step("lower", d, &["ku-lower", "out.k0", "out.k"])
}
fn level(d: &Files, level: usize) -> Result<Image, String> {
    let d = d.clone();
    let (d, k) = if level > 0 { (step("opt", d, &["ku-opt", "out.k", "out.k3"])?, "out.k3") } else { (d, "out.k") };
    let d = if level > 1 { step("gen2", d, &["ku-gen2", k, "out"])? } else { step("gen", d, &["ku-gen", k, "out"])? };
    Ok(Image::fuzix(step("link", d, &["ku-link", "out", "lib/parts"])?.remove("out").unwrap()))
}
fn run(i: &Image) -> Result<(u8, String), String> {
    World::default().run(i, None, &["x"], 200_000_000).map(|e| (e.b, String::from_utf8_lossy(&e.said).into_owned()))
}
/// What the ku version has less room for; it says so and makes nothing.
fn large(e: &str) -> bool { ["too many", "out of memory", "stack overflow", "too large", "too long"].iter().any(|t| e.contains(t)) }

// ---- what they do ----
/// A difference: whose it is, and what kind.
#[derive(Clone, Debug, PartialEq)]
struct Odd { who: &'static str, what: String, more: String }
/// Without names and numbers, so that the same mistake in another program is the same.
fn plain(e: &str) -> String {
    let e = e.lines().next().unwrap_or("");
    let e = e.strip_prefix("main.ku:").and_then(|e| e.split_once(": ")).map_or(e, |e| e.1);
    let mut inside = false;
    e.chars().filter(|c| { if *c == '\'' { inside = !inside } !inside && !c.is_ascii_digit() }).collect()
}
fn judge(who: &'static str, d: &Did, got: Result<(u8, String), String>) -> Option<Odd> {
    let odd = |what: &str, more: String| Some(Odd { who, what: what.into(), more });
    let (b, said) = match got { Ok(r) => r, Err(e) => return odd(&format!("the program goes wrong: {}", plain(e.split('$').next().unwrap())), e) };
    let stop = match d.end { End::Range(_) => "index out of range at $", End::Panic(_) => "main.ku:", _ => "" };
    let want = format!("{}{stop}", d.said);
    let (fine, more) = if stop.is_empty() { (b == 0 && said == want, "") } else { (b == 255 && said.starts_with(&want) && said.len() < want.len() + 12, " and stops") };
    if fine { return None }
    let more = format!("[{b}] {said:?}\nand not {want:?}{more}");
    if said.contains("index out of range") && !matches!(d.end, End::Range(_)) { return odd("stops at an index that is inside", more) }
    if matches!(d.end, End::Range(_)) && said.len() >= d.said.len() && !said.contains("index out of range") { return odd("goes on behind an index outside", more) }
    odd("another answer", more)
}
thread_local! { static WHY: std::cell::RefCell<Option<String>> = const { std::cell::RefCell::new(None) } }
/// A mistake of the compiler itself is one that it did not mean to tell.
fn whole<X>(f: impl FnOnce() -> Result<X, String>) -> Result<X, String> {
    WHY.with(|w| w.replace(Some(String::new())));
    let r = catch_unwind(AssertUnwindSafe(f));
    let why = WHY.with(|w| w.take()).unwrap();
    r.unwrap_or_else(|_| Err(format!("THE COMPILER panics: {why}")))
}
fn check(src: &str, range: Range) -> Result<ku::ir::Program, ku::Error> {
    ku::modules::load("main.ku", src, &ku::modules::Places { target: fuzix().files, ..Default::default() }).and_then(|m| ku::check_with(&m, range))
}
fn rust(src: &str, o: &Options) -> Result<Image, String> {
    whole(|| check(src, o.range).and_then(|p| ku::link::build(&p, o, fuzix())).map_err(|e| e.to_string()))
}
fn front(src: &str) -> Result<(), String> {
    whole(|| check(src, Range::Open).map(|_| ()).map_err(|e| std::iter::once(&e).chain(&e.more).map(|e| format!("main.ku:{}: {}\n", e.line, e.msg)).collect()))
}
/// The lines of the mistakes, and the text of the first.
fn mistakes(e: &str) -> (Vec<u32>, &str) {
    let l: Vec<_> = e.lines().filter_map(|e| e.strip_prefix("main.ku:")?.split_once(": ")).filter_map(|(n, t)| Some((n.parse().ok()?, t))).collect();
    (l.iter().map(|l| l.0).collect(), l.first().map_or(e, |l| l.1))
}
/// Where a text does not even read as a program, each goes on in its own way.
fn unread(e: &str) -> bool {
    ["expected end of statement", "expected an expression", "expected fn, var", "expected a name", "expected '", "unexpected character", "there is no fn main", "string not closed", "behind the : of"].iter().any(|t| e.contains(t))
}
enum Seen { Same, Refused, Large(String), Odd(Odd) }
/// Whether both say the same about a text.
fn verdict(src: &str) -> Seen {
    let mine = front(src);
    let theirs = tree(src, true).map(|_| ());
    match (mine, theirs) {
        (Ok(()), Ok(())) => Seen::Same,
        (_, Err(e)) if large(&e) => Seen::Large(plain(&e)),
        (Err(e), Ok(())) => Seen::Odd(Odd { who: "only Rust refuses", what: plain(&e), more: e }),
        (Ok(()), Err(e)) => Seen::Odd(Odd { who: "only ku refuses", what: plain(&e), more: e }),
        (Err(a), Err(b)) => {
            // Which of several is told first may differ.
            let ((n, s), (k, t)) = (mistakes(&a), mistakes(&b));
            if n.iter().any(|n| k.contains(n)) || unread(s) || unread(t) { return Seen::Refused }
            Seen::Odd(Odd { who: "another line", what: format!("{} / {}", plain(s), plain(t)), more: format!("Rust: {a}ku: {b}") })
        }
    }
}
/// Which settings one program is tried with: they take turns, or it is all of them.
fn turns(k: u64) -> Vec<&'static str> {
    let l: Vec<_> = settings().iter().map(|s| s.0).collect();
    if let Ok(w) = std::env::var("KU_WITH") { return l.into_iter().chain(LEVELS).filter(|l| w == "all" || w.split(',').any(|w| w == *l)).collect() }
    vec!["--plain", [l[0], l[2], l[3], l[4], l[5], l[6]][k as usize % 6], LEVELS[k as usize / 6 % 2], LEVELS[2]]
}
/// What a program does with these settings.
fn differences(p: &Prog, with: &[&str]) -> (Seen, Did) {
    let (src, d) = (p.text(), meaning::run(p));
    if let End::Bad(e) = &d.end { return (Seen::Odd(Odd { who: "the test", what: "makes no sense".into(), more: e.clone() }), d) }
    if matches!(d.end, End::Long(_) | End::Deep) { return (Seen::Large("it takes too long".into()), d) }
    if d.zero { return (Seen::Large("a division by 0".into()), d) }
    // In a file that begins with unsafe nothing stops an index outside, and nobody knows what comes then.
    let open = !p.nodes.is_empty() && matches!(d.end, End::Range(_));
    if with.is_empty() || open || front(&src).is_err() { return (verdict(&src), d) }
    for (n, o) in settings() {
        if !with.contains(&n) || o.range == Range::None && matches!(d.end, End::Range(_)) { continue }
        let i = match rust(&src, &o) { Ok(i) => i, Err(e) => return (Seen::Odd(Odd { who: n, what: plain(&e), more: e }), d) };
        if let Some(o) = judge(n, &d, run(&i)) { return (Seen::Odd(o), d) }
    }
    if !with.iter().any(|w| LEVELS.contains(w)) { return (Seen::Same, d) }
    let t = match tree(&src, false) {
        Ok(t) => t,
        Err(e) if large(&e) => return (Seen::Large(plain(&e)), d),
        Err(e) => return (Seen::Odd(Odd { who: "only ku refuses", what: plain(&e), more: e }), d),
    };
    let mut seen = Seen::Same;
    for (l, n) in LEVELS.iter().enumerate() {
        if !with.contains(n) { continue }
        match level(&t, l) {
            Ok(i) => if let Some(o) = judge(n, &d, run(&i)) { return (Seen::Odd(o), d) },
            Err(e) if large(&e) => seen = Seen::Large(plain(&e)),
            Err(e) => return (Seen::Odd(Odd { who: n, what: plain(&e), more: e }), d),
        }
    }
    (seen, d)
}
/// The same again with less of the program?
fn still(q: &Prog, odd: &Odd) -> bool {
    let with = if settings().iter().any(|s| s.0 == odd.who) || LEVELS.contains(&odd.who) { vec![odd.who] } else { vec![] };
    if !with.is_empty() && front(&q.text()).is_err() { return false }
    matches!(differences(q, &with).0, Seen::Odd(o) if (o.who, &o.what) == (odd.who, &odd.what))
}

// ---- many of them ----
struct Found { seed: u64, odd: Odd, src: String }
struct Sum { known: u64, same: u64, stopped: u64, refused: u64, large: BTreeMap<String, u64>, found: Vec<Found> }
/// Differences that are known and wait for somebody: they are counted, and no more.
const KNOWN: &[(&str, &str)] = &[
    // How much is known before anything runs.
    ("only ku refuses", "the index is outside the array"),
    ("only ku refuses", "this number does not fit in its type"),
    // The ku version takes `let a: [2]u8` without a value.
    ("another line", "let needs a value"),
    // It also lends a number to be changed to two at a time, where a closure is one of them.
    ("only Rust refuses", "' changes, but a value on its way from line  is used later, by which it is changed"),
];
/// How many of a kind are cut down, and how many seconds one may take.
const EACH: u64 = 1;
const LONG: u64 = 90;
fn quiet() {
    std::panic::set_hook(Box::new(|i| WHY.with(|w| match &mut *w.borrow_mut() {
        Some(w) => *w = format!("{} {}", i.location().map_or("", |l| l.file().rsplit('/').next().unwrap()), i.payload().downcast_ref::<&str>().copied().or(i.payload().downcast_ref::<String>().map(|s| s.as_str())).unwrap_or("")),
        None => eprintln!("{i}"),
    })))
}
fn many(name: &str, count: u64, look: &(dyn Fn(u64) -> (Seen, bool, String) + Sync), cut: &(dyn Fn(u64, &Odd) -> String + Sync)) -> Sum {
    let (count, first) = (env("KU_COMPARE", count), env("KU_SEED", 1));
    stages();
    // One of the compiler is told as what it is.
    quiet();
    let next = AtomicU64::new(first);
    let sum = Mutex::new(Sum { known: 0, same: 0, stopped: 0, refused: 0, large: BTreeMap::new(), found: vec![] });
    std::thread::scope(|s| {
        for _ in 0..env("KU_THREADS", 3) {
            s.spawn(|| loop {
                let k = next.fetch_add(1, Relaxed);
                if k >= first + count { break }
                let (seen, stopped, src) = look(k);
                let mut l = sum.lock().unwrap();
                match seen {
                    Seen::Same => { l.same += 1; l.stopped += stopped as u64 }
                    Seen::Refused => { l.refused += 1; if std::env::var("KU_WHY").is_ok() { eprintln!("{name} {k} refused: {}", front(&src).err().unwrap_or_default().lines().next().unwrap_or("")) } }
                    Seen::Large(e) => *l.large.entry(e).or_default() += 1,
                    Seen::Odd(o) if KNOWN.iter().any(|(who, what)| o.who == *who && o.what.starts_with(what)) => { l.known += 1; if std::env::var("KU_WHY").is_ok() { eprintln!("{name} {k} known: {}: {}", o.who, o.what) } }
                    Seen::Odd(odd) => {
                        let before = l.found.iter().filter(|f| (f.odd.who, &f.odd.what) == (odd.who, &odd.what)).count() as u64;
                        l.found.push(Found { seed: k, odd: odd.clone(), src });
                        drop(l);
                        eprintln!("{name} {k}: {}: {}", odd.who, odd.what);
                        if before < env("KU_EACH", EACH) {
                            let src = cut(k, &odd);
                            if let Ok(d) = std::env::var("KU_KEEP") {
                                std::fs::create_dir_all(&d).unwrap();
                                std::fs::write(format!("{d}/{name}-{k}.ku"), format!("{src}// {}: {}\n// {}\n", odd.who, odd.what, odd.more.replace('\n', "\n// "))).unwrap()
                            }
                            sum.lock().unwrap().found.iter_mut().find(|f| f.seed == k).unwrap().src = src
                        }
                    }
                }
            });
        }
    });
    let mut r = sum.into_inner().unwrap();
    r.found.sort_by_key(|f| (f.src.len(), f.seed));
    eprintln!("{name}: {} the same ({} of them stop at an index or an assert), {} refused by both, {} too large {:?}, {} known, {} differ", r.same, r.stopped, r.refused, r.large.values().sum::<u64>(), r.large, r.known, r.found.len());
    let mut shown: Vec<(&str, &str)> = vec![];
    for f in &r.found {
        if shown.contains(&(f.odd.who, &f.odd.what)) { continue }
        shown.push((f.odd.who, &f.odd.what));
        eprintln!("\n==== {name} {}: {}: {}\n{}\n----\n{}", f.seed, f.odd.who, f.odd.what, f.odd.more, f.src)
    }
    r
}
fn kind(k: u64) -> Kind { Kind { owner: k % 4 == 1, nodes: k % 4 == 3, careless: 0, outside: if k % 4 == 3 { 0 } else { 10 } } }
/// The answers with every setting, and where an index outside stops them.
#[test]
fn answers() {
    let r = many("answers", 45, &|k| {
        let p = make::program(k, kind(k));
        let (seen, d) = differences(&p, &turns(k));
        (seen, matches!(d.end, End::Range(_) | End::Panic(_)), p.text())
    }, &|k, odd| {
        let p = make::program(k, kind(k));
        let start = std::time::Instant::now();
        shrink::shrink(&p, &mut |q| start.elapsed().as_secs() < env("KU_CUT", LONG) && still(q, odd)).text()
    });
    assert!(r.found.is_empty(), "{} programs differ", r.found.len());
}
/// The same program with other numbers in place of the marks.
fn put(i: &Image, given: &[u16; 6]) -> Option<Image> {
    let mark: Vec<u8> = near::MARK.iter().flat_map(|n| (*n as u16).to_be_bytes()).collect();
    let at: Vec<usize> = i.code.windows(12).enumerate().filter(|w| w.1 == mark).map(|w| w.0).collect();
    let [at] = at[..] else { return None };
    let mut code = i.code.clone();
    code[at..at + 12].copy_from_slice(&given.iter().flat_map(|n| n.to_be_bytes()).collect::<Vec<_>>());
    Some(Image::fuzix(code))
}
/// Runs of a program: each index outside that some numbers lead to, and some that end.
fn runs(p: &Prog, pool: &[i64], k: u64) -> Vec<([u16; 6], Did)> {
    let mut r = programs::Rng(k.wrapping_mul(0xA076_1D64_78BD_642F) | 1);
    let mut seen = BTreeMap::<u32, u32>::new();
    let mut out = vec![];
    for _ in 0..env("KU_GIVEN", 300) {
        let g = near::given(&mut r, pool, p.funs.len() - 1);
        let d = meaning::run_for(&near::with(p, &g), 5000);
        if d.zero { continue }
        let id = match d.end { End::Range(n) | End::Panic(n) => n, End::Fine => 0, End::Bad(_) => u32::MAX, _ => continue };
        let n = seen.entry(id).or_default();
        *n += 1;
        if *n <= if id == 0 { 4 } else { 2 } && d.said.len() < 4000 { out.push((g, d)) }
    }
    out
}
fn all_runs(k: u64) -> (Seen, bool, String) {
    let (p, pool) = near::program(k);
    let src = p.text();
    if front(&src).is_err() { return (verdict(&src), false, src) }
    let runs = runs(&p, &pool, k);
    let stops = runs.iter().any(|r| r.1.end != End::Fine);
    let with = turns(k);
    let look = |n: &'static str, i: Image, checks: bool| runs.iter().find_map(|(g, d)| {
        if !checks && matches!(d.end, End::Range(_)) { return None }
        let i = put(&i, g).expect("the marks are there once");
        judge(n, d, run(&i)).map(|o| (Seen::Odd(o), true, near::with(&p, g).text()))
    });
    for (n, o) in settings() {
        if !with.contains(&n) { continue }
        match rust(&src, &o) { Ok(i) => if let Some(o) = look(n, i, o.range != Range::None) { return o }, Err(e) => return (Seen::Odd(Odd { who: n, what: plain(&e), more: e }), true, src) }
    }
    if !with.iter().any(|w| LEVELS.contains(w)) { return (Seen::Same, stops, src) }
    let t = match tree(&src, false) { Ok(t) => t, Err(e) if large(&e) => return (Seen::Large(plain(&e)), false, src), Err(e) => return (Seen::Odd(Odd { who: "only ku refuses", what: plain(&e), more: e }), true, src) };
    for (l, n) in LEVELS.iter().enumerate() {
        if !with.contains(n) { continue }
        match level(&t, l) { Ok(i) => if let Some(o) = look(n, i, true) { return o }, Err(e) if large(&e) => return (Seen::Large(plain(&e)), false, src), Err(e) => return (Seen::Odd(Odd { who: n, what: plain(&e), more: e }), true, src) }
    }
    (Seen::Same, stops, src)
}
/// Small functions full of indexes, each run with many numbers: whatever is outside with some of
/// them stops the program there, also where a compiler thinks to know better.
#[test]
fn indexes() {
    let r = many("indexes", 45, &all_runs, &|k, odd| {
        let start = std::time::Instant::now();
        let (p, pool) = near::program(k);
        let Some(q) = runs(&p, &pool, k).into_iter().map(|(g, _)| near::with(&p, &g)).find(|q| still(q, odd)) else { return p.text() };
        shrink::shrink(&q, &mut |q| start.elapsed().as_secs() < env("KU_CUT", LONG) && still(q, odd)).text()
    });
    assert!(r.found.is_empty(), "{} programs differ", r.found.len());
}
/// Programs that are broken a little, or not, or that overlook what is viewed: both compilers
/// take the same ones, and see the first mistake in the same line.
#[test]
fn verdicts() {
    let make = |k: u64| {
        let p = make::program(k, Kind { careless: if k % 3 == 0 { 60 } else { 0 }, ..kind(k / 2) }).text();
        if k % 3 == 0 { p } else { bend(&p, k) }
    };
    let r = many("verdicts", 40, &|k| { let s = make(k); (verdict(&s), false, s) }, &|k, odd| {
        let start = std::time::Instant::now();
        shrink::lines(&make(k), &mut |s| start.elapsed().as_secs() < env("KU_CUT", LONG) && matches!(verdict(s), Seen::Odd(o) if (o.who, &o.what) == (odd.who, &odd.what)))
    });
    assert!(r.found.is_empty(), "{} programs differ", r.found.len());
}
/// Programs in which nodes or arrays go before the end: both compilers say the same about them, and
/// refuse all that use a slice of an array that is gone.
fn went(name: &str, make: &(dyn Fn(u64) -> (String, Want) + Sync)) {
    let look = |src: &str, want: Want| match verdict(src) {
        Seen::Same if want == Want::Refused => Seen::Odd(Odd { who: "both take", what: "an array that is gone".into(), more: String::new() }),
        // For another reason they may.
        Seen::Refused if want == Want::Taken && front(src).is_err_and(|e| e.contains("' is gone where '")) => Seen::Odd(Odd { who: "both refuse", what: "what is right".into(), more: front(src).err().unwrap() }),
        // A program has several mistakes, and only of one that is about a mark is it clear which comes first.
        Seen::Odd(o) if o.who == "another line" && !o.what.starts_with("' gives back") => Seen::Refused,
        s => s,
    };
    let r = many(name, 40, &|k| { let (s, w) = make(k); (look(&s, w), false, s) }, &|k, odd| {
        let start = std::time::Instant::now();
        let src = make(k).0;
        // What is right is not known of a shorter one.
        if odd.who.starts_with("both") { return src }
        shrink::lines(&src, &mut |s| start.elapsed().as_secs() < env("KU_CUT", LONG) && matches!(verdict(s), Seen::Odd(o) if (o.who, &o.what) == (odd.who, &odd.what)))
    });
    assert!(r.found.is_empty(), "{} programs differ", r.found.len());
}
#[test]
fn nodes_that_went() { went("nodes", &|k| (held::marks(k), Want::Either)) }
#[test]
fn arrays_that_went() { went("arrays", &held::views) }
/// What becomes of the files in KU_FILE with every setting.
#[test]
#[ignore]
fn a_file() {
    quiet();
    for f in std::env::var("KU_FILE").expect("KU_FILE").split_whitespace() {
        let src = std::fs::read_to_string(f).unwrap();
        println!("== {f}\nku -c              {:?}", tree(&src, true).map(|_| ()));
        let show = |n: &str, i: Result<Image, String>| println!("{n:18} {:?}", i.and_then(|i| run(&i)));
        for (n, o) in settings() { show(n, rust(&src, &o)) }
        match tree(&src, false) {
            Err(e) => println!("ku                 {e:?}"),
            Ok(d) => for (l, n) in LEVELS.iter().enumerate() { show(n, level(&d, l)) }
        }
    }
}
