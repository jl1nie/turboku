//! ku-fuzz-stages PROGRAMS [check]: the same as `ku-fuzz` (rust/src/main.rs), but the compiler is the one written in ku (self/), stage by
//! stage on the imitated FUZIX. `check`: only up to what is asked about owners and views. The stages are made by the Rust version
//! first, which takes a while, and are kept beside this program as long as self/ is the same.
//! The numbers are written to the console in place of `Told`, as nobody outside sees the memory there.
use ku::codegen::{Inline, Options};
use ku::fuzix::{Disk, World};
use ku::link::Image;
use ku::project::Project;
use std::collections::BTreeMap;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::io::Write;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

type Files = BTreeMap<String, Vec<u8>>;
const NAMES: [&str; 10] = ["lex", "decl", "parse", "tree", "borrow", "lower", "opt", "gen2", "link", "list"];
/// Each stage with what it gets; those behind `borrow` make code.
const STEPS: [(&str, &[&str]); 9] = [
    ("lex", &["ku-lex", "out.j", "main", "src", "lib"]),
    ("decl", &["ku-decl", "out.j", "out.k0", "out.k"]),
    ("parse", &["ku-parse", "out.k0", "out.j", "out.kr", "out.k"]),
    ("tree", &["ku-tree", "out.kr", "out.j", "out.k0", "out.k"]),
    ("borrow", &["ku-borrow", "out.kr", "out.j", "out.k0", "out.k"]),
    ("lower", &["ku-lower", "out.k0", "out.k"]),
    ("opt", &["ku-opt", "out.k", "out.k3"]),
    ("gen2", &["ku-gen2", "out.k3", "out"]),
    ("link", &["ku-link", "out", "lib/parts"]),
];
fn all(dir: &Path, out: &mut Vec<PathBuf>) {
    for e in std::fs::read_dir(dir).unwrap() {
        let p = e.unwrap().path();
        if p.is_dir() { all(&p, out) } else { out.push(p) }
    }
}
/// The stages, and the files that are there for each program.
fn stages() -> (BTreeMap<&'static str, Vec<u8>>, Files) {
    let home = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..");
    let (mut from, mut h) = (vec![], DefaultHasher::new());
    ["self", "lib", "targets/fuzix", "src"].iter().for_each(|d| all(&home.join(d), &mut from));
    from.sort();
    from.iter().for_each(|f| std::fs::read(f).unwrap().hash(&mut h));
    let kept = std::env::current_exe().unwrap().with_file_name(format!("stages-{:x}", h.finish()));
    if !kept.is_dir() {
        let new = kept.with_extension(format!("{}", std::process::id()));
        std::fs::create_dir_all(&new).unwrap();
        std::thread::scope(|s| {
            for n in NAMES {
                let (home, new) = (&home, &new);
                s.spawn(move || {
                    let o = Options { inline: Inline::Small, size: 30.0, ..Options::default() };
                    let p = Project::open(&home.join("self").join(n)).unwrap_or_else(|e| panic!("{n}: {e}")).build(&o).unwrap_or_else(|e| panic!("{n}: {e}"));
                    std::fs::write(new.join(n), p.code).unwrap()
                });
            }
        });
        _ = std::fs::rename(&new, &kept)
    }
    let s: BTreeMap<_, _> = NAMES.into_iter().map(|n| (n, std::fs::read(kept.join(n)).unwrap())).collect();
    let mut d = Files::new();
    for f in ["self/lib", "targets/fuzix", "lib"] {
        for p in std::fs::read_dir(home.join(f)).unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|e| e == "ku")) {
            d.insert(format!("lib/{}", p.file_name().unwrap().to_str().unwrap()), std::fs::read(&p).unwrap());
        }
    }
    d.insert("lib/parts".into(), ku::parts::file(&ku::parts::ours().into_iter().collect::<Vec<_>>()));
    for n in ["list", "parse", "tree"] {
        d.insert(format!("ku-{n}"), s[n].clone());
    }
    (s, d)
}
fn one(s: &BTreeMap<&str, Vec<u8>>, d: &Files, src: &str, runs: bool) -> (String, String) {
    let to_console = src.replace(" Told[Many] = n\n Many += 1\n", " con.putn(u16(n))\n con.putc(' ')\n");
    let mut d = d.clone();
    d.insert("src/main.ku".into(), (if to_console == src { src.to_string() } else { format!("use con\n{to_console}") }).into_bytes());
    for (n, args) in &STEPS[..if runs { STEPS.len() } else { 5 }] {
        let mut w = World::new(Disk::Memory(d), b"");
        let e = match w.run(&Image::fuzix(s[n].clone()), None, args, 8_000_000_000) {
            Ok(e) => e,
            Err(e) => return (format!("CRASH in {n}: {e}"), "-".into()),
        };
        if std::env::var("SHOW").is_ok_and(|x| x == "1" && *n == "tree" || x == *n) { eprintln!("{}", String::from_utf8_lossy(&e.said)) }
        if e.b != 0 {
            return (String::from_utf8_lossy(&e.said).trim().to_string(), "-".into());
        }
        let Disk::Memory(x) = w.disk else { unreachable!() };
        d = x
    }
    if !runs {
        return ("takes".into(), "-".into());
    }
    let does = match World::default().run(&Image::fuzix(d.remove("out").unwrap()), None, &["x"], 60_000_000) {
        Err(e) if e.contains("cycles") => "no end".into(),
        Err(e) => format!("CRASH {e}"),
        Ok(e) if e.b != 0 => "stop".into(),
        Ok(e) => format!("done {}", String::from_utf8_lossy(&e.said).trim()).trim().to_string(),
    };
    ("takes".into(), does)
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let (s, d) = stages();
    let text = std::fs::read_to_string(&a[1]).unwrap();
    let runs = a.get(2).is_none_or(|x| x != "check");
    let cases: Vec<(&str, &str)> = text.split("### ").skip(1).map(|c| c.split_once('\n').unwrap()).collect();
    std::panic::set_hook(Box::new(|_| {}));
    let next = AtomicUsize::new(0);
    let out = std::sync::Mutex::new(vec![String::new(); cases.len()]);
    let jobs = std::env::var("JOBS").ok().and_then(|j| j.parse().ok()).unwrap_or(4);
    std::thread::scope(|t| {
        for _ in 0..jobs {
            std::thread::Builder::new().stack_size(64 << 20).spawn_scoped(t, || {
                while let Some((i, (n, src))) = { let i = next.fetch_add(1, Ordering::Relaxed); cases.get(i).map(|c| (i, c)) } {
                    let (v, r) = catch_unwind(AssertUnwindSafe(|| one(&s, &d, src, runs))).unwrap_or(("PANIC".into(), "-".into()));
                    out.lock().unwrap()[i] = format!("{n}\t{}\t{}\n", v.replace('\n', " | ").replace('\t', " "), r.replace('\n', "\\n"))
                }
            }).unwrap();
        }
    });
    std::io::stdout().write_all(out.into_inner().unwrap().concat().as_bytes()).unwrap()
}
