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
/// The files of a program, read.
fn load(c: &Case, dir: &Path) -> ku::Res<Vec<ku::modules::Module>> {
    std::fs::create_dir_all(dir).unwrap();
    for (n, s) in &c.files[1..] {
        std::fs::write(dir.join(format!("{n}.ku")), s).unwrap()
    }
    let places = Places { dirs: vec![dir.to_path_buf()], target: ku::project::target("fuzix").unwrap().files, root: dir.to_path_buf(), ..Default::default() };
    let r = ku::modules::load("main.ku", &c.files[0].1, &places);
    std::fs::remove_dir_all(dir).unwrap();
    r
}
fn line(t: &str) -> String {
    t.replace(['\n', '\t'], " | ")
}
/// What the Rust version says and the trees of the program.
fn trees(c: &Case, dir: &Path) -> String {
    let (said, text) = match load(c, dir).map(|m| ku::trees(&m)) {
        Ok((Ok(_), t)) => ("=".to_string(), t),
        Ok((Err(e), t)) => (format!("! {e}"), t),
        Err(e) => (format!("! {e}"), String::new()),
    };
    format!("### {}\n{}\n{text}", c.name, line(&said))
}
/// What the rules say, and the program in the form they see.
fn judged(c: &Case, dir: &Path) -> String {
    let (said, form) = match load(c, dir) {
        Ok(m) => {
            let j = ku::judged(&m);
            let said = j.to_string();
            let form = j.core.unwrap_or_else(|e| format!("outside: {e}"));
            (said, if form.contains("( again ") { "outside: a type that leads to itself".into() } else { form })
        }
        Err(e) => (format!("stops {e}"), "outside: not read".into()),
    };
    format!("{}\t{}\t{form}\n", c.name, line(said.trim_end()))
}
fn run(c: &mut Command) -> String {
    let o = c.output().unwrap_or_else(|e| panic!("{c:?}: {e}"));
    assert!(o.status.success(), "{c:?}: {}", String::from_utf8_lossy(&o.stderr));
    String::from_utf8(o.stdout).unwrap()
}
/// How often each of these was, and where first.
fn tell(whys: &BTreeMap<String, (usize, &str)>) {
    if std::env::var("KU_WHY").is_ok() {
        for (w, (n, first)) in whys {
            println!("{n:7} {w}   ({first})")
        }
    }
}
/// A mistake without what is only so in this program.
fn kind(t: &str) -> String {
    let mut out = String::new();
    for (n, p) in t.split(" | ").next().unwrap().split('\'').enumerate() {
        out += if n % 2 == 1 { "N" } else { p.trim_start_matches(|c: char| c.is_ascii_digit()) }
    }
    out.chars().map(|c| if c.is_ascii_digit() { '0' } else { c }).collect::<String>().replace("00", "0").replace("00", "0").chars().take(110).collect()
}
/// Lean, with the core built, and a folder for what is between: `f` writes what Lean is to read of some programs; the
/// lines that it says of them, in their parts.
fn ask(all: &[Case], how: &str, f: impl Fn(&[Case], &Path) -> PathBuf + Sync) -> Option<Vec<[String; 3]>> {
    let Ok(lean) = std::env::var("KU_LEAN") else {
        eprintln!("without KU_LEAN nobody asks the core");
        return None;
    };
    let core = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("verify/core");
    let built = std::env::var("KU_CORE").map_or_else(|_| core.join("out"), PathBuf::from);
    let at = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("{how}-{}", std::process::id()));
    let (next, out) = (AtomicUsize::new(0), Mutex::new(vec![]));
    // In parts, as Lean has one thread.
    let parts: Vec<&[Case]> = all.chunks(500).collect();
    std::thread::scope(|s| {
        for _ in 0..std::thread::available_parallelism().map_or(4, |n| n.get()) {
            std::thread::Builder::new().stack_size(256 << 20).spawn_scoped(s, || loop {
                let n = next.fetch_add(1, Ordering::Relaxed);
                let Some(part) = parts.get(n) else { break };
                let dir = at.join(n.to_string());
                std::fs::create_dir_all(&dir).unwrap();
                let programs = f(part, &dir);
                let path = format!("{lean}/lib/lean:{}", built.display());
                let said = run(Command::new(format!("{lean}/bin/lean")).env("LEAN_PATH", path).arg("--run").arg(core.join("KuCore/Read.lean")).arg(&programs).arg(how));
                out.lock().unwrap().extend(said.lines().map(|l| {
                    let l: Vec<&str> = l.split('\t').collect();
                    [l[0].to_string(), l[1].to_string(), l[2].to_string()]
                }))
            }).unwrap();
        }
    });
    std::fs::remove_dir_all(&at).unwrap();
    Some(out.into_inner().unwrap())
}
/// The judgement in Rust (src/safe/judge.rs) is the one that is proven: both say the same of a program in the form that
/// the Rust version made of it.
#[test]
fn the_judge_is_the_core() {
    let Some(said) = ask(&cases(), "rules", |part, dir| {
        let to = dir.join("core");
        std::fs::write(&to, part.iter().map(|c| judged(c, &dir.join("files"))).collect::<String>()).unwrap();
        to
    }) else { return };
    let (mut sums, mut wrong, mut whys) = (BTreeMap::new(), vec![], BTreeMap::new());
    for [name, rust, core] in &said {
        let (r, c) = (rust.split(' ').next().unwrap(), core.split([' ', ':']).next().unwrap());
        *sums.entry((r, c)).or_insert(0) += 1;
        if c == "outside" {
            whys.entry(format!("{r}, {core}")).or_insert((0, name.as_str())).0 += 1
        } else if c != r {
            wrong.push(format!("{name}: {rust} / {core}"))
        }
    }
    for ((rust, core), n) in &sums {
        println!("{n:7} judge.rs {rust}, the core {core}")
    }
    tell(&whys);
    assert!(wrong.is_empty(), "{} are not the same:\n{}", wrong.len(), wrong[..wrong.len().min(40)].join("\n"))
}
/// The other way from the source to the core: `tocore.py` makes its own form of the trees.
#[test]
fn what_the_core_says() {
    let tocore = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("verify/core/examples/tocore.py");
    let Some(said) = ask(&cases(), "judge", |part, dir| {
        let (dump, programs) = (dir.join("trees"), dir.join("core"));
        std::fs::write(&dump, part.iter().map(|c| trees(c, &dir.join("files"))).collect::<String>()).unwrap();
        run(Command::new("python3").arg(&tocore).args([&dump, &programs]));
        programs
    }) else { return };
    let (mut sums, mut wrong, mut whys) = (BTreeMap::new(), vec![], BTreeMap::new());
    for [name, rust, core] in &said {
        let (said, outside) = (rust, core);
        let core = core.split([' ', ':']).next().unwrap();
        // Who stopped before the rules says nothing of them.
        let rust = if rust == "=" { "takes" } else if rust.ends_with("(without the tree of a function)") { "stops before" } else { "refuses" };
        *sums.entry((rust, core)).or_insert(0) += 1;
        let why = match (rust, core) {
            ("refuses", "takes") => Some(said),
            (_, "outside" | "unread") => Some(outside),
            _ => None,
        };
        if let Some(w) = why {
            whys.entry(format!("{rust}, {core}: {}", kind(w))).or_insert((0, name.as_str())).0 += 1
        }
        if rust == "takes" && core == "refuses" {
            // There it is the other form that is not right (see the head of the file).
            if !name.contains("30-other-form") { wrong.push(name.as_str()) }
        }
    }
    for ((rust, core), n) in &sums {
        println!("{n:7} the Rust version {rust}, the core {core}")
    }
    tell(&whys);
    assert!(wrong.is_empty(), "the core refuses these:\n{}", wrong.join("\n"))
}
