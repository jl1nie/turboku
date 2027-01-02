//! That the programs for the 6809 stay as they are, byte for byte, when something else is changed.
//!   KU_SAME=file cargo test --release --test unchanged -- --nocapture
//! The first time it writes a line for each program into the file: a sum of the image, or its first
//! mistake. From then on it compares with that. Run it before the change, and again behind it.
use ku::codegen::{Inline, Options};
use ku::modules::{self, Places};
use ku::project::{self, Project};
use std::path::{Path, PathBuf};
#[path = "common/rules.rs"]
mod rules;

fn sum(b: &[u8]) -> u64 {
    b.iter().fold(0xcbf29ce484222325, |h, x| (h ^ *x as u64).wrapping_mul(0x100000001b3))
}
fn files(d: &Path, out: &mut Vec<PathBuf>) {
    let mut l: Vec<PathBuf> = std::fs::read_dir(d).unwrap().map(|e| e.unwrap().path()).collect();
    l.sort();
    for p in l {
        if p.join("ku.toml").exists() || p.extension().is_some_and(|e| e == "ku") { out.push(p) } else if p.is_dir() { files(&p, out) }
    }
}
#[test]
fn the_6809_gets_the_same() {
    let Ok(to) = std::env::var("KU_SAME") else { return };
    let small = Options { inline: Inline::Small, size: 30.0, ..Options::default() };
    let fuzix = project::target("fuzix").unwrap();
    let home = Path::new(env!("CARGO_MANIFEST_DIR"));
    let said = |r: Result<Vec<u8>, String>| match r {
        Ok(b) => format!("{} {:016x}", b.len(), sum(&b)),
        Err(e) => e.lines().next().unwrap_or("").replace(concat!(env!("CARGO_MANIFEST_DIR"), "/"), ""),
    };
    let mut jobs: Vec<(String, Box<dyn Fn() -> String + Send + Sync>)> = vec![];
    let mut all = vec![];
    for d in ["examples", "self", "tku", "tests"] {
        if home.join(d).join("ku.toml").exists() { all.push(home.join(d)) } else { files(&home.join(d), &mut all) }
    }
    for p in all {
        let small = small.clone();
        let n = p.strip_prefix(home).unwrap().display().to_string();
        jobs.push((n, Box::new(move || said(if p.is_dir() {
            Project::open(&p).and_then(|q| q.build(&small)).map(|i| i.code)
        } else {
            let src = std::fs::read_to_string(&p).unwrap();
            let places = Places { dirs: vec![p.parent().unwrap().into()], target: fuzix.files, ..Default::default() };
            modules::load("main.ku", &src, &places).and_then(|m| ku::check(&m)).and_then(|q| ku::link::build(&q, &small, fuzix)).map(|i| i.code).map_err(|e| e.to_string())
        }))));
    }
    for (k, c) in rules::all().into_iter().enumerate() {
        jobs.push((c.place.clone(), Box::new(move || {
            let dir = std::env::temp_dir().join(format!("ku-same-{}-{k}", std::process::id()));
            std::fs::create_dir_all(&dir).unwrap();
            for (n, t) in &c.files[1..] { std::fs::write(dir.join(format!("{n}.ku")), t).unwrap() }
            let p = modules::load("main.ku", &c.files[0].1, &Places { dirs: vec![dir.clone()], target: fuzix.files, ..Default::default() }).and_then(|m| ku::check(&m));
            std::fs::remove_dir_all(&dir).unwrap();
            said(p.and_then(|q| ku::link::build(&q, &Options::default(), fuzix)).map(|i| i.code).map_err(|e| e.to_string().replace(&dir.display().to_string(), "")))
        })));
    }
    let next = std::sync::atomic::AtomicUsize::new(0);
    let out = std::sync::Mutex::new(vec![String::new(); jobs.len()]);
    std::thread::scope(|s| for _ in 0..4 {
        s.spawn(|| while let Some((n, f)) = jobs.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) {
            let at = jobs.iter().position(|j| j.0 == *n).unwrap();
            let r = f();
            out.lock().unwrap()[at] = format!("{n}\t{r}");
        });
    });
    let out = out.into_inner().unwrap();
    let Ok(was) = std::fs::read_to_string(&to) else {
        std::fs::write(&to, out.join("\n") + "\n").unwrap();
        println!("{} programs written to {to}", out.len());
        return;
    };
    let was: std::collections::HashMap<&str, &str> = was.lines().filter_map(|l| l.split_once('\t')).collect();
    let bad: Vec<&String> = out.iter().filter(|l| { let (n, r) = l.split_once('\t').unwrap(); was.get(n).is_some_and(|w| *w != r) }).collect();
    println!("{} programs, {} known from before", out.len(), out.iter().filter(|l| was.contains_key(l.split_once('\t').unwrap().0)).count());
    assert!(bad.is_empty(), "{} are not as before:\n{}", bad.len(), bad.iter().take(20).map(|s| s.as_str()).collect::<Vec<_>>().join("\n"))
}
