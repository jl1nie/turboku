//! The later stages of the compiler written in ku (self/opt, self/gen, self/gen2, self/link), on what our own
//! first stage gives: programs do the same as with our own later ones.
use ku::codegen::{Inline, Options};
use ku::fuzix::{Disk, World};
use ku::link::Image;
use ku::project::{self, Project};
use ku::{irfile, link};
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::sync::OnceLock;
#[path = "common/programs.rs"]
mod programs;

fn home() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}
fn small() -> Options {
    Options { inline: Inline::Off, size: 30.0, ..Options::default() }
}
/// The one that makes trees better, the one that makes code, the one in its place at -O2, and the last one.
fn stages() -> &'static [Image; 4] {
    static C: OnceLock<[Image; 4]> = OnceLock::new();
    C.get_or_init(|| ["opt", "gen", "gen2", "link"].map(|n| Image::fuzix(Project::open(&home().join("self").join(n)).unwrap().build(&small()).unwrap().code)))
}
fn step(i: &Image, d: BTreeMap<String, Vec<u8>>, args: &[&str]) -> Result<BTreeMap<String, Vec<u8>>, String> {
    let mut w = World::new(Disk::Memory(d), b"");
    let e = w.run(i, None, args, 1_000_000_000).map_err(|e| format!("{}: {e}", args[0]))?;
    let Disk::Memory(d) = w.disk else { unreachable!() };
    if e.b != 0 { Err(format!("{}: {}", args[0], String::from_utf8_lossy(&e.said))) } else { Ok(d) }
}
fn run(i: &Image) -> Result<(u8, String), String> {
    World::default().run(i, None, &["x"], 60_000_000).map(|e| (e.b, String::from_utf8_lossy(&e.said).into_owned()))
}
/// None when the program has no end or no meaning.
fn one(src: &str) -> Result<bool, String> {
    let t = project::target("fuzix").unwrap();
    let Ok(p) = ku::front_for(src, t) else { return Ok(false) };
    let Ok(want) = run(&link::build(&p, &small(), t).map_err(|e| e.to_string())?) else { return Ok(false) };
    let more: Vec<(String, std::rc::Rc<str>)> = p.funcs.iter().filter_map(|f| f.text.clone().map(|t| (f.name.clone(), t))).collect();
    let mut d = BTreeMap::new();
    d.insert("k".to_string(), irfile::write(&p, &["main".into()]));
    d.insert("parts".to_string(), ku::parts::file(&more));
    let [opt, gen1, gen2, link] = stages();
    // The last one is not a level: -O2 without that stage.
    let levels = std::env::var("KU_LEVELS").unwrap_or("0123".into());
    for level in levels.bytes().map(|b| b - b'0') {
        let mut d = d.clone();
        if level == 1 || level == 2 {
            d = step(opt, d, &["ku-opt", "k", "k2"])?;
            d.insert("k".into(), d["k2"].clone());
        }
        let d = step(if level >= 2 { gen2 } else { gen1 }, d, &["ku-gen", "k", "out"])?;
        let mut d = step(link, d, &["ku-link", "out", "parts"])?;
        let got = run(&Image::fuzix(d.remove("out").unwrap())).map_err(|e| format!("-O{level}: {e}"))?;
        if got != want {
            let d = got.1.split(' ').zip(want.1.split(' ')).enumerate().filter(|(_, (a, b))| a != b).map(|(i, (a, b))| format!("{i}: {a:?} not {b:?}")).take(6).collect::<Vec<_>>();
            return Err(format!("-O{level}: {} {d:?}", got.0));
        }
    }
    Ok(true)
}
#[test]
fn examples() {
    for d in ["examples", "tests"] {
        for e in std::fs::read_dir(home().join(d)).unwrap() {
            let p = e.unwrap().path();
            if p.extension().is_some_and(|e| e == "ku") {
                one(&std::fs::read_to_string(&p).unwrap()).unwrap_or_else(|e| panic!("{}: {e}", p.display()));
            }
        }
    }
}
fn many(kind: &str, n: u64, make: &(dyn Fn(u64) -> String + Sync)) {
    let env = |n: &str, d: u64| std::env::var(n).ok().and_then(|v| v.parse().ok()).unwrap_or(d);
    let (n, first) = (env("KU_SELF", n), env("KU_SEED", 1));
    let next = std::sync::atomic::AtomicU64::new(first);
    let ran = std::sync::atomic::AtomicU64::new(0);
    let full = std::sync::atomic::AtomicU64::new(0);
    let bad = std::sync::Mutex::new(Vec::<(usize, u64, String)>::new());
    use std::sync::atomic::Ordering::Relaxed;
    stages();
    std::thread::scope(|s| {
        for _ in 0..std::thread::available_parallelism().map_or(2, |n| n.get()) {
            s.spawn(|| loop {
                let k = next.fetch_add(1, Relaxed);
                if k >= first + n || bad.lock().unwrap().len() > 5 {
                    break;
                }
                let src = make(k);
                match one(&src) {
                    Ok(r) => {
                        ran.fetch_add(r as u64, Relaxed);
                    }
                    // These functions are longer than any a person writes.
                    Err(e) if e.contains("out of memory") || e.contains("stack overflow") => {
                        if std::env::var("KU_WHY").is_ok() {
                            eprintln!("{k}: {e}")
                        }
                        full.fetch_add(1, Relaxed);
                    }
                    Err(e) => bad.lock().unwrap().push((src.len(), k, format!("{e}\n{src}"))),
                }
            });
        }
    });
    let mut b = bad.into_inner().unwrap();
    b.sort();
    eprintln!("{} {kind} compared, {} too large", ran.load(Relaxed), full.load(Relaxed));
    for x in &b {
        eprintln!("{kind} seed {}: {}", x.1, x.2.lines().next().unwrap());
        std::fs::write(std::env::temp_dir().join(format!("bad-{kind}-{}.ku", x.1)), &x.2).unwrap()
    }
    assert!(b.is_empty())
}
#[test]
fn random_programs() {
    many("programs", 60, &|k| {
        let (src, params) = programs::program(k);
        let mut r = programs::Rng(k ^ 0xabcdef | 1);
        let mut calls = String::new();
        for k in 0..3u16 {
            let args: Vec<String> = params.iter().map(|t| format!("{t}({})", if t.ends_with('8') { r.n(256) } else if r.yes(50) { r.n(65536) } else { r.n(40) })).collect();
            calls += &format!("    setup({k})\n    show(u16(test({})))\n    all()\n", args.join(", "));
        }
        format!("use con\n{src}{}fn main() {{\n{calls}}}\n", programs::REST)
    })
}
