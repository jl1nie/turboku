//! Programs with an `interrupt fn` (LANGUAGE.md 29), where an interrupt comes at every place where one can.
//! That the program and the interrupts do not disturb each other is seen in what comes out.
use ku::codegen::{Inline, Options};
use ku::link::{self, Image};
use ku::modules::{self, Places};
use ku::project;
use rs6809::{Cpu, Machine};
#[path = "common/rules.rs"]
mod rules;

fn sets() -> [Options; 4] {
    let small = Options { inline: Inline::Off, size: 30.0, ..Options::default() };
    [Options::default(), Options { search: false, ..Options::default() }, Options { inline: Inline::All, ..Options::default() }, small]
}
fn made(src: &str, o: &Options) -> Result<Image, String> {
    let t = project::target("multicomp").unwrap();
    let m = modules::load("main.ku", src, &Places { target: t.files, ..Default::default() }).map_err(|e| e.to_string())?;
    link::build(&ku::check_with(&m, o.range).map_err(|e| e.to_string())?, o, t).map_err(|e| e.to_string())
}
#[derive(Clone, Copy, PartialEq, Debug)]
enum When {
    Never,
    /// Once, when so many have run with interrupts on.
    At(u64),
    /// After so many again and again.
    Each(u64),
}
/// What it writes, how many interrupts came, and how many could have. `both`: a FIRQ comes right into each IRQ.
fn run(i: &Image, when: When, both: bool) -> Result<(String, u64, u64), String> {
    let null = std::fs::File::open("/dev/null").unwrap();
    let mut m = Machine::multicomp(&[0u8; 8192], null).unwrap();
    use rs6809::Bus;
    m.write(0xffde, 0x80);
    for (n, b) in i.code.iter().enumerate() {
        m.write(i.org + n as u16, *b)
    }
    let mut cpu = Cpu::default();
    (cpu.s, cpu.pc, cpu.cc) = (0xfe00, i.org, 0x50);
    let (irq, firq) = (i.syms.contains_key("irq"), i.syms.contains_key("firq"));
    let (mut n, mut came) = (0u64, 0);
    let mut left = 60_000_000u64;
    let mut low = cpu.s;
    while cpu.pc != i.syms["halt."] {
        // Inside of one the other bit is off too.
        if cpu.cc & 0x10 == 0 {
            if match when { When::Never => false, When::At(k) => k == n, When::Each(k) => n % k == k - 1 } {
                came += 1;
                let one = irq && (!firq || both || came % 2 == 0);
                cpu.interrupt(&mut m, one, firq && !one, false);
                // Right behind an IRQ a FIRQ still comes through.
                if both && one && firq {
                    cpu.interrupt(&mut m, false, true, false);
                }
            }
            n += 1
        }
        low = low.min(cpu.s);
        // See stack.rs.
        if cpu.s < i.syms["end."] { return Err(format!("the stack has run into the variables, pc ${:04x}", cpu.pc)) }
        cpu.step(&mut m).map_err(|e| e.to_string())?;
        left -= 1;
        if left == 0 {
            return Err(format!("no end, pc ${:04x}", cpu.pc));
        }
    }
    if cpu.s != 0xfe00 {
        return Err(format!("the stack ends at ${:04x}", cpu.s));
    }
    let used = 0xfe00 - low as i32;
    if i.stack.ask.is_empty() && used > i.stack.main { return Err(format!("{used} bytes of stack and not {}", i.stack.main)) }
    Ok((String::from_utf8_lossy(&m.serial(0).unwrap().tx).into_owned(), came, n))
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

/// Four bytes that belong together are never seen half written, from either side, and no step of a count is lost.
#[test]
fn what_belongs_together() {
    everywhere("together", "
enum Two { Small(u8), Large(u16, u16) }
struct All { a: u32, b: u32, c: Two }
atomic var all: All
atomic var bad: u8
atomic var came: u16
atomic var steps: u16
interrupt fn look(x: &All) -> bool {
    if x.a != x.b { return false }
    return match x.c { Small(n) => u32(n) == x.a, Large(p, q) => p == q && u32(p) == x.a }
}
interrupt fn set(x: &mut All, n: u16) {
    x.a = u32(n)
    x.b = u32(n)
    x.c = if n < 256 { Small(u8(n)) } else { Large(n, n) }
}
interrupt fn irq() {
    if !look(&all) { bad += 1 }
    came += 1
    steps += 1
    set(&mut all, came * 300)
}
fn main() {
    for i in 1..5 {
        atomic { set(&mut all, i * 70) }
        if !atomic { look(&all) } { atomic { bad += 1 } }
        atomic { steps += 1 }
    }
    if atomic { steps == came + 4 } && atomic { bad } == 0 { print(\"well\") } else { print(\"bad\") }
}
", |s| s == "well")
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
/// A text goes from the interrupt to the program through a list: nothing is lost, doubled or out of order.
#[test]
fn a_list_between() {
    everywhere("list", "
atomic var keys: [..4]u8
atomic var next: u8
interrupt fn irq() { if next < 6 && keys.push('a' + next) { next += 1 } }
fn take() -> Option<u8> { atomic {
    if keys.len == 0 { return None }
    let c = keys[0]
    for i in 1..keys.len { keys[i - 1] = keys[i] }
    let _ = keys.pop()
    return Some(c)
} }
fn main() {
    var want: u8 = 'a'
    for i in 0..9 { if let Some(c) = take() { if c != want { print(\"bad {c:c}\") }
        want += 1 } }
    print(\"{u8(0)}\")
}
", |s| s == "0")
}
/// What has an owner goes from one side to the other, and is closed once.
#[test]
fn owners() {
    everywhere("owners", "
own struct Key { n: u8 } drop close
atomic var open: u8
atomic var room: Option<Key>
interrupt fn close(k: Key) { let Key(_) = k
    atomic { open -= 1 } }
interrupt fn make(n: u8) -> Key { atomic { open += 1 }
    return Key(n) }
interrupt fn irq() { let old = replace(&mut room, Some(make(1))) }
fn main() {
    for i in 0..3 {
        let k = atomic { replace(&mut room, None) }
        let old = atomic { replace(&mut room, Some(make(2))) }
    }
    atomic { room = None
        if open != 0 { print(\"bad {open}\") } }
    print(\"end\")
}
", |s| s == "end")
}
const HANDLERS: [&str; 3] = [
    "interrupt fn irq() { busy$(3) }",
    "interrupt fn firq() { busy$(5) }",
    "interrupt fn irq() { busy$(3) } interrupt fn firq() { busy$(5) }",
];
/// It uses all registers and the routines for what the processor cannot do.
const BUSY: &str = "atomic var n$: u32 atomic var t$: [5]u16 interrupt fn busy$(k: u8) { atomic { n$ = n$ * 7 + u32(k) let i = u8(n$ % 5) t$[i] = t$[(i + 2) % 5] * 31 + u16(n$ / 9) % 77 } }";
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
                    let with = format!("{src}\n{}", format!("{BUSY}; {}", HANDLERS[k % 3]).replace(" interrupt fn", "; interrupt fn").replace(" atomic var", "; atomic var").replace(" let i", "; let i").replace(" t$[i] =", "; t$[i] =").replace('$', "_of_it"));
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
/// The stack ends where an interrupt still has its room, also one that goes deep itself.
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
        for (k, o) in sets().iter().enumerate() {
            let few = made(&src(&first, 20), o).unwrap();
            let many = made(&src(&first, 60000), o).unwrap();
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
