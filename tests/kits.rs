//! Two sets of stages at work on the same sources, for when the ku version does not read its own sources yet:
//! the size of each, its cycles and the bytes it had left when it was shortest.
//!   ku kit A; (the other version) kit B
//!   KU_KITS="A B" KU_IN=sources KU_WORK="opt gen2" cargo test --release --test kits -- --nocapture
//! `ku kit` writes the stages before it makes the library ahead, so it is no matter if that fails.
use ku::fuzix::{Disk, World};
use ku::link::Image;
use std::collections::BTreeMap;
use std::path::Path;

type Files = BTreeMap<String, Vec<u8>>;
const STEPS: [(&str, &[&str]); 7] = [
    ("lex", &["ku-lex", "out.j", "main", "src", "lib"]),
    ("decl", &["ku-decl", "out.j", "out.k0", "out.k"]),
    ("parse", &["ku-parse", "out.k0", "out.j", "out.kr", "out.k"]),
    ("borrow", &["ku-borrow", "out.kr", "out.j", "out.k0", "out.k"]),
    ("lower", &["ku-lower", "out.k0", "out.k"]),
    ("opt", &["ku-opt", "out.k", "out.k3"]),
    ("gen2", &["ku-gen2", "out.k3", "out"]),
];
fn add(d: &mut Files, from: &Path, to: &str) {
    for e in std::fs::read_dir(from).unwrap_or_else(|e| panic!("{}: {e}", from.display())) {
        let p = e.unwrap().path();
        if p.extension().is_some_and(|e| e == "ku") {
            d.insert(format!("{to}/{}", p.file_name().unwrap().to_str().unwrap()), std::fs::read(&p).unwrap());
        }
    }
}
/// The program, or who stopped and what it said; the cycles and the bytes left of each stage.
fn run(kit: &Path, mut d: Files) -> (Result<Vec<u8>, String>, Vec<(u64, usize)>) {
    let code = |n: &str| std::fs::read(kit.join(format!("ku-{n}"))).unwrap();
    for n in ["list", "parse", "borrow"] {
        d.insert(format!("ku-{n}"), code(n));
    }
    let mut all = vec![];
    for (n, args) in STEPS {
        let mut w = World::new(Disk::Memory(d), b"");
        let e = w.run(&Image::fuzix(code(n)), None, args, 8_000_000_000).unwrap_or_else(|e| panic!("{n}: {e}"));
        let said = String::from_utf8_lossy(&e.said).into_owned();
        if e.b != 0 {
            return (Err(format!("{n}: {}", said.trim())), all);
        }
        all.push((e.cycles, said.split(' ').next().and_then(|s| s.trim().parse().ok()).unwrap_or(0)));
        let Disk::Memory(x) = w.disk else { unreachable!() };
        d = x
    }
    // What gen2 writes: the code, and what is to be linked.
    (Ok(["out.r", "out.s", "out.t"].iter().flat_map(|n| d.remove(*n).unwrap()).collect()), all)
}
#[test]
fn two_sets() {
    let Ok(kits) = std::env::var("KU_KITS") else { return };
    let kits: Vec<&Path> = kits.split(' ').map(Path::new).collect();
    let [a, b] = kits[..] else { panic!("two of them") };
    let home = std::env::var("KU_IN").unwrap();
    let home = Path::new(&home);
    for n in STEPS.iter().map(|s| s.0).chain(["list"]) {
        let [x, y] = [a, b].map(|k| std::fs::metadata(k.join(format!("ku-{n}"))).unwrap().len() as i64);
        println!("{n:7} {x:6} {y:6} {:+}", y - x)
    }
    let work = std::env::var("KU_WORK").unwrap_or("opt gen2 lower parse borrow decl list tku".into());
    std::thread::scope(|s| {
        for n in work.split(' ') {
            s.spawn(move || {
                let mut d = Files::new();
                _ = ["self/lib", "targets/fuzix", "lib"].map(|f| add(&mut d, &home.join(f), "lib"));
                let own = match n {
                    "tku" => vec!["tku/src".to_string()],
                    "parse" | "decl" | "borrow" => vec!["self/common/src".into(), "self/front/src".into(), format!("self/{n}/src")],
                    _ => vec!["self/common/src".into(), format!("self/{n}/src")],
                };
                own.iter().for_each(|f| add(&mut d, &home.join(f), "src"));
                let [(p, x), (q, y)] = [a, b].map(|k| run(k, d.clone()));
                let mut out = format!("{n}: {}\n", match (&p, &q) {
                    (Ok(p), Ok(q)) if p == q => "the same program".to_string(),
                    (Ok(p), Ok(q)) => format!("{} bytes, now {}", p.len(), q.len()),
                    _ => format!("{:?} {:?}", p.as_ref().err(), q.as_ref().err()),
                });
                for ((s, x), y) in STEPS.iter().zip(&x).zip(&y) {
                    out += &format!("  {:7} {:>11} {:>11} {:+.1} %   {:5} {:5} {:+}\n", s.0, x.0, y.0, (y.0 as f64 / x.0 as f64 - 1.0) * 100.0, x.1, y.1, y.1 as i64 - x.1 as i64)
                }
                println!("{out}")
            });
        }
    })
}
