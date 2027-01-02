//! The eight rules of the Rust version and the same rules as they are proven (verify/core): what the core refuses,
//! this does not take. Asks Lean, so only with `KU_LEAN`, the folder that has bin/lean 4.37.1 in it; see
//! verify/core/compare.sh.
//!
//! With `KU_WHY` it also counts why: what the Rust version says where only that refuses, and what the core has not.
//! `KU_CASES`: files with programs, each behind a line `### name`, instead of the examples of tests/rules.
#[path = "common/rules.rs"]
mod rules;
use ku::modules::Places;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

struct Case {
    name: String,
    files: Vec<(String, String)>,
}
fn cases() -> Vec<Case> {
    let Ok(all) = std::env::var("KU_CASES") else {
        return rules::all().into_iter().map(|c| Case { name: c.place, files: c.files }).collect();
    };
    let mut out = vec![];
    for f in all.split_whitespace() {
        let text = std::fs::read_to_string(f).unwrap();
        // What stands before the first one belongs to all of them.
        let (head, rest) = text.split_once("### ").unwrap();
        for c in rest.split("\n### ") {
            let (name, src) = c.split_once('\n').unwrap();
            let mut parts = src.split("\n@ ");
            let mut files = vec![("main".to_string(), format!("{head}{}", parts.next().unwrap()))];
            files.extend(parts.map(|p| p.split_once('\n').unwrap()).map(|(n, s)| (n.trim().to_string(), s.to_string())));
            out.push(Case { name: format!("{}:{}", Path::new(f).file_name().unwrap().display(), name.replace('\t', " ")), files })
        }
    }
    out
}
/// What the Rust version says and the trees of the program.
fn trees(c: &Case, dir: &Path) -> String {
    std::fs::create_dir_all(dir).unwrap();
    for (n, s) in &c.files[1..] {
        std::fs::write(dir.join(format!("{n}.ku")), s).unwrap()
    }
    let places = Places { dirs: vec![dir.to_path_buf()], target: ku::project::target("fuzix").unwrap().files, root: dir.to_path_buf() };
    let r = ku::modules::load("main.ku", &c.files[0].1, &places).map(|m| ku::trees(&m));
    std::fs::remove_dir_all(dir).unwrap();
    let (said, text) = match r {
        Ok((Ok(_), t)) => ("=".to_string(), t),
        Ok((Err(e), t)) => (format!("! {e}"), t),
        Err(e) => (format!("! {e}"), String::new()),
    };
    format!("### {}\n{}\n{text}", c.name, said.replace(['\n', '\t'], " | "))
}
fn run(c: &mut Command) -> String {
    let o = c.output().unwrap_or_else(|e| panic!("{c:?}: {e}"));
    assert!(o.status.success(), "{c:?}: {}", String::from_utf8_lossy(&o.stderr));
    String::from_utf8(o.stdout).unwrap()
}
/// A mistake without what is only so in this program.
fn kind(t: &str) -> String {
    let mut out = String::new();
    for (n, p) in t.split(" | ").next().unwrap().split('\'').enumerate() {
        out += if n % 2 == 1 { "N" } else { p.trim_start_matches(|c: char| c.is_ascii_digit()) }
    }
    out.chars().map(|c| if c.is_ascii_digit() { '0' } else { c }).collect::<String>().replace("00", "0").replace("00", "0").chars().take(110).collect()
}
// DEBUG
#[test]
fn says() {
    let Ok(to) = std::env::var("KU_SAY") else { return };
    let (all, next) = (cases(), AtomicUsize::new(0));
    let out = Mutex::new(vec![String::new(); all.len()]);
    std::thread::scope(|s| {
        for k in 0..4 {
            let (all, next, out, to) = (&all, &next, &out, &to);
            std::thread::Builder::new().stack_size(256 << 20).spawn_scoped(s, move || loop {
                let n = next.fetch_add(1, Ordering::Relaxed);
                let Some(c) = all.get(n) else { break };
                let t = trees(c, &PathBuf::from(format!("{to}.d{k}")));
                let l = t.lines().nth(1).unwrap().to_string();
                out.lock().unwrap()[n] = format!("{}\t{l}", c.name);
            }).unwrap();
        }
    });
    std::fs::write(to, out.into_inner().unwrap().join("\n")).unwrap()
}
#[test]
fn what_the_core_says() {
    let Ok(lean) = std::env::var("KU_LEAN") else { return eprintln!("without KU_LEAN nobody asks the core") };
    let core = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("verify/core");
    let built = std::env::var("KU_CORE").map_or_else(|_| core.join("out"), PathBuf::from);
    let at = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("core-{}", std::process::id()));
    std::fs::create_dir_all(&at).unwrap();
    let (all, next, sums) = (cases(), AtomicUsize::new(0), Mutex::new((BTreeMap::new(), vec![], BTreeMap::new())));
    // In parts, as Lean has one thread.
    let parts: Vec<&[Case]> = all.chunks(500).collect();
    std::thread::scope(|s| {
        for _ in 0..std::thread::available_parallelism().map_or(4, |n| n.get()) {
            std::thread::Builder::new().stack_size(256 << 20).spawn_scoped(s, || loop {
                let n = next.fetch_add(1, Ordering::Relaxed);
                let Some(part) = parts.get(n) else { break };
                let (dump, programs) = (at.join(format!("{n}.trees")), at.join(format!("{n}.core")));
                std::fs::write(&dump, part.iter().map(|c| trees(c, &at.join(format!("{n}")))).collect::<String>()).unwrap();
                run(Command::new("python3").arg(core.join("examples/tocore.py")).args([&dump, &programs]));
                let path = format!("{lean}/lib/lean:{}", built.display());
                let said = run(Command::new(format!("{lean}/bin/lean")).env("LEAN_PATH", path).arg("--run").arg(core.join("KuCore/Read.lean")).arg(&programs).arg("judge"));
                let mut sums = sums.lock().unwrap();
                for l in said.lines() {
                    let l: Vec<&str> = l.split('\t').collect();
                    let [name, rust, core, ..] = l[..] else { panic!("{l:?}") };
                    let core = core.split([' ', ':']).next().unwrap();
                    // Who stopped before the rules says nothing of them.
                    let rust = if rust == "=" { "takes" } else if rust.ends_with("(without the tree of a function)") { "stops before" } else { "refuses" };
                    *sums.0.entry((rust, core.to_string())).or_insert(0) += 1;
                    let why = match (rust, &*core) {
                        ("refuses", "takes") => Some(l[1]),
                        (_, "outside" | "unread") => Some(l[2]),
                        _ => None,
                    };
                    if let Some(w) = why {
                        sums.2.entry(format!("{rust}, {core}: {}", kind(w))).or_insert((0, name.to_string())).0 += 1
                    }
                    if rust == "takes" && core == "refuses" {
                        sums.1.push(name.to_string())
                    }
                }
            }).unwrap();
        }
    });
    std::fs::remove_dir_all(&at).unwrap();
    let (sums, wrong, why) = sums.into_inner().unwrap();
    for ((rust, core), n) in &sums {
        println!("{n:7} the Rust version {rust}, the core {core}")
    }
    if std::env::var("KU_WHY").is_ok() {
        for (w, (n, first)) in &why {
            println!("{n:7} {w}   ({first})")
        }
    }
    assert!(wrong.is_empty(), "the core refuses these:\n{}", wrong.join("\n"))
}
