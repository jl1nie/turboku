//! Programs of ku on the m68k, in QEMU: what SPEC says, and the same answers as the 6809 gives.
//! QEMU_M68K_CPU=m68030 takes another processor than a 68040. Without QEMU nothing is tested here.
use ku::codegen::{Inline, Options};
use ku::fuzix;
use ku::modules::{self, Places};
use ku::project;
#[path = "common/m68k.rs"]
mod m68k;
#[path = "common/rules.rs"]
mod rules;

fn ready() -> bool {
    let yes = ku::m68k::run::available();
    if !yes { println!("no qemu-m68k: nothing is tested") }
    yes
}
/// The same on the 6809.
fn on_6809(files: &[(String, String)], args: &[&str]) -> Result<(u8, String), String> {
    let t = project::target("fuzix").unwrap();
    let dir = m68k::folder(files);
    let p = modules::load("main.ku", &files[0].1, &Places { dirs: dir.iter().cloned().collect(), target: t.files, ..Default::default() }).and_then(|m| ku::check(&m)).map_err(m68k::named);
    if let Some(d) = dir { std::fs::remove_dir_all(d).unwrap() }
    let i = ku::link::build(&p?, &Options { inline: Inline::Small, size: 30.0, ..Options::default() }, t).map_err(|e| e.to_string())?;
    fuzix::World::default().run(&i, None, args, 2_000_000_000).map(|e| (e.b, String::from_utf8_lossy(&e.said).into_owned()))
}
/// Programs that have no answer here, by a part of them, and why.
const ELSE: [(&str, &str); 1] = [("f(&b[2] as *u8, 65534)", "two bytes before a pointer is 4294967294 behind it here, and not 65534: that is in m68k/width.txt")];
#[test]
fn what_the_spec_says() {
    if !ready() { return }
    let wide = rules::from("tests/rules/m68k");
    let mut all = rules::all();
    all.retain(|c| !wide.iter().any(|w| w.files == c.files) && !ELSE.iter().any(|(part, _)| c.files[0].1.contains(part)));
    all.extend(wide);
    let bad: Vec<String> = m68k::each(&all, |c| rules::judge(c, &m68k::says(&c.files, &["x"]))).into_iter().flatten().collect();
    assert!(bad.is_empty(), "{} of {}\n{}", bad.len(), all.len(), bad.join("\n"))
}
/// The eight rules say the same of a program, whatever the processor.
#[test]
fn the_same_judgement() {
    // For both the files of FUZIX, with a name for what prints a `usize` of 4 bytes.
    let files: Vec<(&str, &str)> = project::target("fuzix").unwrap().files.iter().map(|(n, t)| (*n, if *n == "con" { &*format!("{t}pub fn putsize(n: usize) {{ putn(u16(n)) }}\n").leak() } else { t })).collect();
    let target: &'static [(&str, &str)] = files.leak();
    let home = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut all: Vec<(String, Vec<(String, String)>, Vec<std::path::PathBuf>)> = rules::all().into_iter().map(|c| (c.place, c.files, vec![])).collect();
    // The compiler written in ku.
    for d in std::fs::read_dir(home.join("self")).unwrap() {
        let d = d.unwrap().path();
        let Ok(src) = std::fs::read_to_string(d.join("src/main.ku")) else { continue };
        let set = ku::project::settings(&std::fs::read_to_string(d.join("ku.toml")).unwrap()).unwrap();
        let deps = set.deps.iter().map(|x| d.join(&x.1).join("src"));
        all.push((set.name, vec![("main".into(), src)], [d.join("src")].into_iter().chain(deps).collect()))
    }
    let bad: Vec<String> = m68k::each(&all, |(name, files, dirs)| {
        let dir = m68k::folder(files);
        let places = Places { dirs: dir.iter().chain(dirs).cloned().collect(), target, ..Default::default() };
        let said = modules::load("main.ku", &files[0].1, &places).ok().map(|m| [&ku::machine::M6809, &ku::machine::M68K].map(|k| ku::judged_for(&m, k).to_string().split("; convert one, like").next().unwrap().to_string()));
        if let Some(d) = dir { std::fs::remove_dir_all(d).unwrap() }
        let [a, b] = said?;
        // A number or a size that is too large there only.
        let size = ["does not fit", "larger than the address space", "is outside the slice"].iter().any(|w| a.contains(w));
        (a != b && !size).then(|| format!("{name}\n  6809 {}\n  m68k {}", a, b))
    }).into_iter().flatten().collect();
    println!("{} programs", all.len());
    assert!(bad.is_empty(), "{} of {}\n{}", bad.len(), all.len(), bad.join("\n"))
}
#[test]
fn the_examples() {
    if !ready() { return }
    let home = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let all: Vec<(&str, &[&str])> = vec![("examples/hello", &[]), ("examples/closures", &[]), ("examples/files", &[]), ("examples/copy", &[]), ("examples/reversi", &["2", "60"]), ("tests/beside", &[]), ("tests/bytes", &[]), ("tests/copies", &[]), ("tests/entries", &[]), ("tests/functions", &[]), ("tests/globals", &[]), ("tests/left_to_right", &[]), ("tests/tuples", &[]), ("tests/turns", &[]), ("tests/wide", &[]), ("tests/system", &[])];
    let bad: Vec<String> = m68k::each(&all, |(n, args)| {
        let f = [("main".to_string(), std::fs::read_to_string(home.join(format!("{n}.ku"))).unwrap())];
        let args: Vec<&str> = [n.rsplit('/').next().unwrap()].iter().chain(*args).copied().collect();
        let (a, b) = (on_6809(&f, &args), m68k::says(&f, &args));
        // How long it took, and where the error output is between the other lines.
        let plain = |r: &Result<(u8, String), String>| r.clone().map(|(n, t)| (n, { let mut l: Vec<String> = t.lines().filter(|l| !l.contains(" positions a second")).map(|l| l.into()).collect(); l.sort(); l }));
        (plain(&a) != plain(&b)).then(|| format!("{n}\n  6809 {a:?}\n  m68k {b:?}"))
    }).into_iter().flatten().collect();
    assert!(bad.is_empty(), "{}", bad.join("\n"))
}
