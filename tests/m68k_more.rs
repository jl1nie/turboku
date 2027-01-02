//! More programs of ku on the m68k, in QEMU: those with known answers from the other tests, and
//! programs made by chance, which have to say there what they say on the 6809 or what LANGUAGE.md
//! says (`common/meaning.rs`).
//!   KU_M68K=2000 KU_SEED=1000 cargo test --release --test m68k_more
#![allow(dead_code)]
use ku::codegen::{Inline, Options};
use ku::{fuzix, project};
#[path = "common/chains.rs"]
mod chains;
#[path = "common/closures.rs"]
mod closures;
#[path = "common/collections.rs"]
mod collections;
#[path = "common/lives.rs"]
mod lives;
#[path = "common/long.rs"]
mod long;
#[path = "common/m68k.rs"]
mod m68k;
#[path = "common/options.rs"]
mod options;
#[path = "common/owned.rs"]
mod owned;
#[path = "common/programs.rs"]
mod programs;
#[path = "common/ranges.rs"]
mod ranges;
mod common {
    pub mod make;
    pub mod marks;
    pub mod meaning;
    pub mod near;
    pub mod nodes;
    pub mod tree;
}
use common::{make, marks, meaning, near, nodes};

/// A program and what comes out; the 6809 says it where that is not known.
struct Job { name: String, files: Vec<(String, String)>, want: Option<(u8, String)> }
fn job(name: impl Into<String>, src: String, want: Option<(u8, String)>) -> Job {
    Job { name: name.into(), files: vec![("main".into(), src)], want }
}
/// A program whose f gives a number.
fn gives(name: impl Into<String>, src: &str, want: u32) -> Job {
    job(name, format!("use con\n{src}\nfn main() {{ print(\"{{f()}}\") }}\n"), Some((0, want.to_string())))
}
fn env(n: &str, d: u64) -> u64 { std::env::var(n).ok().and_then(|v| v.parse().ok()).unwrap_or(d) }
fn seeds(most: u64) -> std::ops::Range<u64> {
    let from = env("KU_SEED", 1);
    from..from + env("KU_M68K", most)
}
fn on_6809(src: &str) -> Result<(u8, String), String> {
    let t = project::target("fuzix").unwrap();
    let i = ku::compile_for(src, &Options { inline: Inline::Off, search: false, ..Options::default() }, t).map_err(|e| e.to_string())?;
    fuzix::World::default().run(&i, None, &["x"], 60_000_000).map(|e| (e.b, String::from_utf8_lossy(&e.said).into_owned()))
}
/// Where an index was outside is another address there.
fn plain(r: Result<(u8, String), String>) -> Result<(u8, String), String> {
    r.map(|(n, t)| (n, match t.split_once("index out of range at $") { Some((a, _)) => format!("{a}index out of range"), None => t }))
}
fn all(mut jobs: Vec<Job>) {
    // KU_PART=3/10: only the third of ten parts.
    if let Some((k, n)) = std::env::var("KU_PART").ok().and_then(|v| v.split_once('/').map(|(k, n)| (k.parse::<usize>().unwrap(), n.parse::<usize>().unwrap()))) {
        jobs = jobs.into_iter().enumerate().filter(|j| j.0 % n == k - 1).map(|j| j.1).collect()
    }
    if !ku::m68k::run::available() {
        println!("no qemu-m68k: nothing is tested");
        return;
    }
    let bad: Vec<(usize, String)> = m68k::each(&jobs, |j| {
        let want = match &j.want {
            Some(w) => Ok(w.clone()),
            None => on_6809(&j.files[0].1),
        };
        // One that the 6809 does not take, or that does not end there, says nothing here.
        if want.is_err() { return None }
        let got = m68k::says(&j.files, &["x"]);
        // Some tests still have a few programs of the language as it was.
        if j.files.len() == 1 && let Err(e) = &got && ku::front_for(&j.files[0].1, project::target("fuzix").unwrap()).is_err_and(|f| e.ends_with(&format!(":{}: {}", f.line, f.msg))) {
            return None
        }
        let (want, got) = (plain(want), plain(got));
        (want != got).then(|| (j.files[0].1.len(), format!("{}\n  wanted {want:?}\n  got    {got:?}\n{}", j.name, j.files[0].1)))
    }).into_iter().flatten().collect();
    println!("{} programs", jobs.len());
    assert!(jobs.len() > 9, "too few to say anything");
    let Some((_, first)) = bad.iter().min_by_key(|b| b.0) else { return };
    if std::env::var("KU_SHOW").is_ok() { bad.iter().for_each(|b| println!("{}\n", b.1.lines().take(3).collect::<Vec<_>>().join("\n"))) }
    let names: Vec<&str> = bad.iter().map(|b| b.1.lines().next().unwrap()).collect();
    panic!("{} of {}: {}\n{first}", bad.len(), jobs.len(), names.join(", "))
}
#[test]
fn known_answers() {
    let mut l = vec![];
    for (pre, c) in [collections::SLICES, collections::TRAVEL, collections::LISTS, collections::ITERATORS, collections::GIVEN] {
        for (b, want) in c { l.push(gives(*b, &format!("{}{pre}fn f() -> u16 {{ {b} }}", collections::PRE), *want as u32)) }
    }
    for (b, want) in chains::cases() { l.push(gives(b, &chains::with("", &format!("fn f() -> u16 {{ {b} }}")), want as u32)) }
    for (b, want) in owned::WORK { l.push(gives(*b, &format!("{}fn f() -> u16 {{ {{ {b} }}\n return log }}", owned::PRE), *want as u32)) }
    for (b, want) in owned::PLACES { l.push(gives(*b, &format!("{}{}fn f() -> u16 {{ {b}\n return log }}", owned::PRE, owned::PUT), *want as u32)) }
    for (name, b, want) in marks::RIGHT { l.push(job(*name, format!("{}{b}{}", marks::HEAD, marks::MAIN), Some((0, want.to_string())))) }
    for (name, b, want) in nodes::RUNS {
        // Where an address counts with 4 bytes: 8, 8, 12, 14, 2 and 6.
        let want = match *name { "sizes" => continue, "values first" => 4, _ => *want as u32 };
        let mut j = gives(*name, &format!("{}{b}", nodes::TREE), want);
        j.files.push(("room".into(), nodes::ROOM.into()));
        l.push(j)
    }
    for (name, src, want) in options::samples() {
        // It writes the size of an address.
        let want = if name == "missing" { want.replace("same2299", "same4299") } else { want };
        let (t, n) = want.trim_end().rsplit_once('[').unwrap();
        l.push(job(name, src, Some((n.trim_end_matches(']').parse().unwrap(), t.into()))))
    }
    for (b, want) in ranges::GONE { l.push(job(*b, ranges::small(b), Some((*want, String::new())))) }
    for b in ranges::STOP { l.push(job(*b, ranges::small(b), Some((255, "index out of range at $".into())))) }
    all(l)
}
#[test]
fn made_by_chance() {
    let mut l = vec![];
    for k in seeds(40) {
        let (s, w) = collections::program(k);
        l.push(gives(format!("collections {k}"), &s, w as u32));
        let (s, w) = chains::program(k, "");
        l.push(gives(format!("chains {k}"), &s, w as u32));
        if let Some((b, w)) = closures::body(k) { l.push(gives(format!("closures {k}"), &format!("{CLOSURES}fn f() -> u16 {{ {b} }}"), w as u32)) }
        let (s, w) = long::program(LONG, k);
        l.push(job(format!("long {k}"), format!("use con\n{s}\nfn main() {{ f()\n print(\"{{g}}\") }}"), Some((0, w.to_string()))));
        for (n, (s, w)) in [("failing", options::failing(k)), ("texts", options::texts(k))] { l.push(job(format!("{n} {k}"), s, Some((0, w)))) }
        l.push(job(format!("lives {k}"), lives::program(k), None));
        l.push(job(format!("ranges {k}"), ranges::program(k), None));
        l.push(job(format!("calling {k}"), ranges::calling(k), None));
        l.push(job(format!("flights {k}"), options::flights(k), None));
        let (s, params) = programs::program(k);
        let call = |v: u32| params.iter().map(|t| format!("{t}({v})")).collect::<Vec<_>>().join(", ");
        let calls: String = [3, 77, 40000].iter().enumerate().map(|(n, v)| format!("    setup({n})\n    show(u16(test({})))\n    all()\n", call(*v))).collect();
        l.push(job(format!("programs {k}"), format!("use con\n{s}{}fn main() {{\n{calls}}}\n", programs::REST), None));
    }
    all(l)
}
#[test]
fn whole_programs() {
    let mut l = vec![];
    for k in seeds(80) {
        // Every second one has values with owners or nodes in it; some indexes are outside.
        let p = make::program(k, make::Kind { owner: k % 2 == 1, nodes: k % 3 == 1, careless: 0, outside: if k % 4 == 0 { 10 } else { 0 } });
        for (n, p) in [("make", p), ("near", near::program(k).0)] {
            let d = meaning::run(&p);
            let want = match d.end {
                meaning::End::Fine => Some((0, d.said.clone())),
                meaning::End::Range(_) => Some((255, format!("{}index out of range at $", d.said))),
                _ => continue,
            };
            // `make` and `near` still write some of what the language was before it had `ref` and blocks
            // that are only values: what the compiler for the 6809 does not take says nothing here.
            if ku::front_for(&p.text(), project::target("fuzix").unwrap()).is_err() { continue }
            l.push(job(format!("{n} {k}"), p.text(), want))
        }
    }
    all(l)
}
const CLOSURES: &str = "struct P { a: u16, b: u16, c: u16 }\nfn inc(x: u16) -> u16 { return x + 1 }\nfn dbl(x: u16) -> u16 { return x + x }\nlet table: [2]fn(u16) -> u16 = [inc, dbl]\nfn times(n: u16, f: &fn(u16)) { for i in 0..n { f(i) } }\nfn on(n: u16, f: &fn(u16)) { times(n, &f) }\nfn map(x: u16, f: &fn(u16) -> u16) -> u16 { return f(f(x)) }\n";
const LONG: &str = "
struct S { n: u8, v: u32, w: i32 }
var g: u32
var h: i32
var arr: [4]u32
var s: S
fn id(x: u32) -> u32 { return x }
fn mix(x: u32, k: u16, y: i32) -> u32 { return (x ^ u32(k)) + u32(y) }
fn neg(x: i32) -> i32 { return -x }
fn bump(x: &mut u32) -> u32 { x.* += 3
 return x.* }
fn bh(x: i32, y: i32) -> i32 { if x < y { return x }
 return y }
fn opt(x: u32) -> Option<u32> { if x & 1 == 0 { return None }
 return Some(x) }
fn or(o: Option<u32>, d: u32) -> u32 { match o { Some(v) => return v, None => return d } }
fn each(f: &fn(u32) -> u32, x: u32) -> u32 { return f(f(x)) }
";
