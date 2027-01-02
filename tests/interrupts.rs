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
#[path = "common/kit.rs"]
mod kit;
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
/// The stack ends where an interrupt still has its room, also one that goes deep itself. The last two are made by the
/// version in ku.
#[test]
fn there_is_room_on_the_stack() {
    let src = |first: &str, n: u16| format!("use con\nvar big: [59300]u8\nvar before: [30]u8\natomic var t: u32\n{first}\nfn n() -> u16 {{ return 5 }}\nfn f(n: u16) -> u16 {{ var a: [7]u8\n a[usize(n) % 7] = u8(n)\n if n == 0 {{ return 7 }}\n return f(n - 1) + u16(a[usize(n) % 7] & 0) }}\nfn main() {{ big[usize(n())] = 1\n con.putn(f({n}))\n for b in &before {{ if b.* != 0 {{ con.write(\"broken\") }} }} }}\n");
    let wide = "interrupt fn add(n: u32) -> u32 { var l: [60]u8\n l[usize(n & 31)] = u8(n)\n return n / 7 + u32(l[usize(n & 31)]) }";
    let deep = "interrupt fn down(n: u16) -> u16 { if n == 0 { return 0 }\n return down(n - 1) + 1 }";
    for (what, first) in [
        ("irq", format!("{wide}\ninterrupt fn irq() {{ t += add(t) }}")),
        ("firq", format!("{wide}\ninterrupt fn firq() {{ t += add(t) }}")),
        ("both", format!("{wide}\ninterrupt fn irq() {{ t += 1 }}\ninterrupt fn firq() {{ t += add(t) }}")),
        ("a round of its own", format!("{deep}\ninterrupt fn irq() {{ t += u32(down(0)) }}")),
    ] {
        let in_ku = |n, level| {
            let mut i = kit::in_ku(&src(&first, n), level, project::target("multicomp").unwrap()).unwrap();
            for n in ["irq", "firq"] { if first.contains(&format!("interrupt fn {n}(")) { i.syms.insert(n.into(), 0); } }
            i
        };
        let all = sets().iter().map(|o| [20, 60000].map(|n| made(&src(&first, n), o).unwrap())).chain([0, 2].map(|l| [20, 60000].map(|n| in_ku(n, l)))).collect::<Vec<_>>();
        for (k, [few, many]) in all.into_iter().enumerate() {
            for n in [2, 3, 7] {
                // `stack overflow` ends it without giving the stack back.
                let end = |i: &Image| run(i, When::Each(n), what == "both").map_or_else(|e| e, |r| r.0);
                assert_eq!(end(&few), "7", "{what}, set {k}, each {n}");
                let m = end(&many);
                assert!(m.starts_with("the stack ends at"), "{what}, set {k}, each {n}: {m}");
            }
        }
    }
}
