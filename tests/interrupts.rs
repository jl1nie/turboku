//! Programs with an `interrupt fn` (LANGUAGE.md 29), where an interrupt comes at every place where one can.
//! That the program and the interrupts do not disturb each other is seen in what comes out.
use ku::codegen::{Inline, Options};
use ku::link::{self, Image};
use ku::modules::{self, Places};
use ku::project;
#[path = "common/rules.rs"]
mod rules;
#[path = "common/interrupts.rs"]
mod interrupts;
use interrupts::{SHARED, When, busy, run};

fn sets() -> [Options; 4] {
    let small = Options { inline: Inline::Off, size: 30.0, ..Options::default() };
    [Options::default(), Options { search: false, ..Options::default() }, Options { inline: Inline::All, ..Options::default() }, small]
}
fn made(src: &str, o: &Options) -> Result<Image, String> {
    let t = project::target("multicomp").unwrap();
    let m = modules::load("main.ku", src, &Places { target: t.files, ..Default::default() }).map_err(|e| e.to_string())?;
    link::build(&ku::check_with(&m, o.range).map_err(|e| e.to_string())?, o, t).map_err(|e| e.to_string())
}
/// Each place once.
fn everywhere(name: &str, src: &str, wanted: impl Fn(&str) -> bool) {
    for (k, o) in sets().iter().enumerate() {
        let i = made(src, o).unwrap_or_else(|e| panic!("{name}: {e}"));
        let (_, _, all) = run(&i, When::Never, false).unwrap();
        for at in 0..all {
            let (said, came, _) = run(&i, When::At(at), false).unwrap_or_else(|e| panic!("{name}, set {k}, at {at}: {e}"));
            assert!(came == 1 && wanted(&said), "{name}, set {k}, at {at}: {came} came: {said}")
        }
        for n in [2, 3, 7] {
            let (said, came, _) = run(&i, When::Each(n), false).unwrap_or_else(|e| panic!("{name}, set {k}, each {n}: {e}"));
            assert!(came > 0 && wanted(&said), "{name}, set {k}, each {n}: {came} came: {said}")
        }
    }
}

/// What belongs together is never seen half written, from either side; nothing is lost, doubled or out of order; what has
/// an owner goes from one side to the other, and is closed once.
#[test]
fn what_is_shared() {
    for (name, src, wanted) in SHARED { everywhere(name, src, |s| s == wanted) }
}
/// Without the word nothing of this is allowed: this is what would happen. A number of two words in an ordinary variable
/// of `unsafe` memory is seen half written.
#[test]
fn what_it_is_for() {
    let i = made("
const N = 0x8000 as *u32
atomic var bad: u8
interrupt fn irq() { let n = unsafe { N.* }
    if n != 0 && n != 0xffffffff { bad += 1 } }
fn main() {
    unsafe { N.* = 0
        N.* = 0xffffffff }
    print(\"{atomic { bad }}\")
}
", &Options::default()).unwrap();
    let all = run(&i, When::Never, false).unwrap().2;
    assert!((0..all).any(|k| run(&i, When::At(k), false).unwrap().0 == "1"))
}
/// Programs that know nothing of interrupts do the same when they come all the time.
#[test]
fn nobody_notices() {
    let all: Vec<_> = rules::all().into_iter().filter(|c| matches!(c.want, rules::Want::Says(..)) && c.files.len() == 1 && !c.files[0].1.contains("irq")).collect();
    let next = std::sync::atomic::AtomicUsize::new(0);
    let (ran, bad) = (std::sync::atomic::AtomicUsize::new(0), std::sync::Mutex::new(vec![]));
    std::thread::scope(|s| {
        for _ in 0..std::thread::available_parallelism().map_or(4, |n| n.get()) {
            s.spawn(|| {
                while let Some(k) = Some(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) && let Some(c) = all.get(k) {
                    let src = &c.files[0].1;
                    let o = &sets()[k % 4];
                    // Some are for a system only.
                    if made(src, o).is_err() { continue }
                    let Ok((said, _, n)) = run(&made(&format!("{src}\ninterrupt fn irq() {{ }}"), o).unwrap(), When::Never, false) else { continue };
                    let with = busy(src, k);
                    let i = made(&with, o).unwrap_or_else(|e| panic!("{}: {e}\n{with}", c.place));
                    // Not too many where a program takes long.
                    for each in [3, 17].map(|e| (n / 5_000).max(e).min(n.max(1))) {
                        match run(&i, When::Each(each), k % 2 == 0) {
                            Ok((s, came, _)) if s == said && came > 0 => (),
                            r => bad.lock().unwrap().push(format!("{}, each {each}: {said:?}, but {r:?}", c.place)),
                        }
                    }
                    ran.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                }
            });
        }
    });
    let bad = bad.into_inner().unwrap();
    println!("{} programs", ran.load(std::sync::atomic::Ordering::Relaxed));
    assert!(bad.is_empty(), "{}\n{}", bad.len(), bad.join("\n"));
    assert!(ran.load(std::sync::atomic::Ordering::Relaxed) > 400)
}
/// Who never says a word of it gets the same code as before.
#[test]
fn no_cost_without() {
    let o = Options::default();
    let a = made("atomic var n: u16\nfn main() { atomic { n += 2 }\n print(\"{atomic { n }}\") }", &o).unwrap();
    let b = made("var n: u16\nfn main() { n += 2\n print(\"{n}\") }", &o).unwrap();
    assert_eq!(a.code, b.code)
}
/// A system takes the interrupts itself.
#[test]
fn not_under_a_system() {
    let t = project::target("fuzix").unwrap();
    let e = modules::load("main.ku", "interrupt fn irq() { }\nfn main() { }", &Places { target: t.files, ..Default::default() }).unwrap_err();
    assert!(e.line == 1 && e.msg.contains("the system takes them"), "{e}")
}
