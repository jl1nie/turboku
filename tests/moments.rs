//! Whether the machine reads what the rules of safety think it reads, at the same moment (src/safe/order.rs). The rules look
//! at a row of events, the machine code comes from the tree on another way: where the two are not in step, a rule is right
//! about something that does not happen.
use ku::modules::{Places, load};
use ku::project::{self, Project};
use std::path::{Path, PathBuf};
#[path = "common/programs.rs"]
mod programs;
#[path = "common/rules.rs"]
mod rules;

fn said(src: &str) -> (bool, Vec<String>) {
    let m = load("main.ku", src, &Places { target: project::target("fuzix").unwrap().files, ..Default::default() });
    let (r, l) = ku::order(|| m.and_then(|m| ku::check(&m)));
    (r.is_ok(), l)
}
/// All at once, on as many threads as there are.
fn each<T: Sync>(all: &[T], f: impl Fn(&T) -> Option<(String, Vec<String>)> + Sync) -> usize {
    let (next, many) = (std::sync::atomic::AtomicUsize::new(0), std::sync::atomic::AtomicUsize::new(0));
    let bad = std::sync::Mutex::new(vec![]);
    let one = std::sync::atomic::Ordering::Relaxed;
    std::thread::scope(|s| {
        for _ in 0..4 {
            std::thread::Builder::new().stack_size(64 << 20).spawn_scoped(s, || {
                while let Some(x) = all.get(next.fetch_add(1, one)) {
                    let Some((name, l)) = f(x) else { continue };
                    many.fetch_add(1, one);
                    if !l.is_empty() {
                        bad.lock().unwrap().push(format!("{name}: {}", l.join("\n    ")))
                    }
                }
            }).unwrap();
        }
    });
    let bad = bad.into_inner().unwrap();
    assert!(bad.is_empty(), "{} of {}:\n{}", bad.len(), all.len(), bad.join("\n"));
    many.into_inner()
}
fn walk(d: &Path, all: &mut Vec<PathBuf>) {
    for e in std::fs::read_dir(d).unwrap().map(|e| e.unwrap().path()) {
        if e.is_dir() {
            if !["target", ".git", "proofs"].iter().any(|n| e.ends_with(n)) { walk(&e, all) }
        } else if e.ends_with("ku.toml") || e.extension().is_some_and(|x| x == "ku") && !e.parent().unwrap().ends_with("src") {
            all.push(e)
        }
    }
}
/// Raw pointers, which the rules of safety leave to who writes `unsafe`. `call()[a..b]` through a pointer reads `a` and `b`
/// before the call, though LANGUAGE.md 7 says from left to right: to be mended. `pointer + call()` is right in the machine.
const POINTERS: &[&str] = &["mem.made: EARLY 'mem.n'", "room.all: EARLY 'event.count'", "names.text: EARLY what is behind 'n'", "lex.more: EARLY 'lex.at'"];
/// The compilers written in ku, the examples, the library, and the programs of the tests.
#[test]
fn what_is_here() {
    let mut all = vec![];
    walk(Path::new(env!("CARGO_MANIFEST_DIR")), &mut all);
    let many = each(&all, |p| {
        let dir = p.parent().unwrap().to_path_buf();
        let (ok, l) = if p.ends_with("ku.toml") {
            let (r, l) = ku::order(|| Project::open(&dir).and_then(|p| p.check(&Default::default())));
            (r.is_ok(), l)
        } else {
            let src = std::fs::read_to_string(p).unwrap();
            // One of the two has what it uses.
            let r = ["multicomp", "fuzix"].map(|t| {
                let at = Places { dirs: vec![dir.clone()], target: project::target(t).unwrap().files, ..Default::default() };
                ku::order(|| load(p.file_name().unwrap().to_str().unwrap(), &src, &at).and_then(|m| ku::check(&m)))
            });
            (r.iter().any(|r| r.0.is_ok()), r.into_iter().filter(|r| r.0.is_ok()).flat_map(|r| r.1).collect())
        };
        let l: Vec<String> = l.into_iter().filter(|l| !POINTERS.iter().any(|p| l.contains(p))).collect();
        ok.then(|| (p.display().to_string(), l))
    });
    assert!(many > 90, "{many} of {}", all.len())
}
#[test]
fn the_rules() {
    let all: Vec<_> = rules::all().into_iter().filter(|c| c.files.len() == 1).collect();
    let many = each(&all, |c| {
        let (ok, l) = said(&c.files[0].1);
        ok.then(|| (c.place.clone(), l))
    });
    assert!(many > 100, "{many} of {}", all.len())
}
#[test]
fn by_chance() {
    let n: u64 = std::env::var("KU_FUZZ").ok().and_then(|n| n.parse().ok()).unwrap_or(400);
    let all: Vec<u64> = (0..n).map(|k| k + 77_000).collect();
    each(&all, |seed| {
        let (ok, l) = said(&programs::program(*seed).0);
        ok.then(|| (format!("seed {seed}"), l))
    });
}
/// Those that are not in step yet. They are taken; when the events or the machine are mended this fails, and they go to
/// tests/rules.
#[test]
fn not_yet() {
    let t = include_str!("common/moments.txt");
    for c in t.split("\n### ").skip(1) {
        let (name, src) = c.split_once('\n').unwrap();
        let (ok, l) = said(src);
        let kind = name.split(' ').next().unwrap();
        assert!(ok && l.iter().any(|l| l.contains(&format!(": {kind} "))), "{name}: {ok} {l:?}")
    }
}
