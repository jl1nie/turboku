//! ku-fuzz PROGRAMS [check | core]: for each program (`### NAME`, then its text) what the Rust compiler says, and what the program does,
//! with and without the search for better code: `NAME<tab>takes, or the mistakes<tab>done and the numbers that it told, or stop`.
//! `core`: instead of that, the program in the core's form, as the compiler has unfolded it for its judge.
//! It tells numbers by putting them into `Told`, `Many` of them (lang.py).
use ku::codegen::{Inline, Options};
use ku::link::Image;
use rs6809::{Bus, Cpu};
use std::io::Write;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::atomic::{AtomicUsize, Ordering};

/// Plain memory, and a console that is always ready.
struct Mem(Box<[u8; 65536]>);
impl Bus for Mem {
    fn read(&mut self, a: u16) -> u8 {
        if a == 0xffd0 { 2 } else { self.0[a as usize] }
    }
    fn write(&mut self, a: u16, v: u8) {
        self.0[a as usize] = v
    }
}
fn run(i: &Image, max: u64) -> String {
    let mut m = Mem(Box::new([0; 65536]));
    m.0[i.org as usize..i.org as usize + i.code.len()].copy_from_slice(&i.code);
    let mut cpu = Cpu::default();
    (cpu.s, cpu.pc, cpu.cc) = (0xfe00, i.org, 0x50);
    let mut top = 0;
    while cpu.pc != i.syms["halt."] {
        if cpu.pc == i.syms["main"] && top == 0 {
            top = cpu.s.wrapping_add(2)
        }
        if let Err(e) = cpu.step(&mut m) {
            return format!("CRASH {e}");
        }
        if cpu.cycles > max {
            return "no end".into();
        }
    }
    let at = |n: &str| i.syms.get(n).map(|a| *a as usize);
    // The numbers are at the end of a program that tells nothing, too.
    let told = match (at("Told"), at("Many")) {
        (Some(t), Some(n)) => m.0[t..t + m.0[n] as usize].iter().map(|n| format!(" {n}")).collect(),
        _ => String::new(),
    };
    // Who stops by a check or `panic` has not come back from `main`.
    if cpu.s == top { format!("done{told}") } else { "stop".into() }
}
fn core(src: &str) -> (String, String) {
    let places = ku::modules::Places { target: ku::project::TARGETS[0].files, ..Default::default() };
    let j = match ku::modules::load("", src, &places) {
        Ok(m) => ku::judged(&m),
        Err(e) => return (format!("outside: {e}"), "stops".into()),
    };
    (j.core.unwrap_or_else(|e| format!("outside: {e}")), if j.takes { "takes" } else if j.stops { "stops" } else { "refuses" }.into())
}
/// All mistakes of each function, not only its first one.
fn all(src: &str, t: &'static ku::project::Target) -> Option<String> {
    let m = ku::modules::load("", src, &ku::modules::Places { target: t.files, ..Default::default() }).ok()?;
    Some(ku::judged(&m).mistakes.iter().map(|e| e.to_string()).collect::<Vec<_>>().join("\n"))
}
fn one(src: &str, how: &str) -> (String, String) {
    if how == "core" {
        return core(src);
    }
    let runs = how != "check";
    let t = &ku::project::TARGETS[0];
    let p = match ku::front_for(src, t) {
        Ok(p) => p,
        Err(e) => return (all(src, t).unwrap_or(e.to_string()), "-".into()),
    };
    if !runs {
        return ("takes".into(), "-".into());
    }
    let go = |o: &Options| ku::link::build(&p, o, t).map_or_else(|e| format!("BUILD {e}"), |i| run(&i, 20_000_000));
    let (a, b) = (go(&Options::default()), go(&Options { search: false, inline: Inline::Off, ..Options::default() }));
    ("takes".into(), if a == b { a } else { format!("{a} BUT PLAIN {b}") })
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let text = std::fs::read_to_string(&a[1]).unwrap();
    let how = a.get(2).map_or("", |x| x);
    let cases: Vec<(&str, &str)> = text.split("### ").skip(1).map(|c| c.split_once('\n').unwrap()).collect();
    std::panic::set_hook(Box::new(|_| {}));
    let next = AtomicUsize::new(0);
    let all = std::sync::Mutex::new(vec![String::new(); cases.len()]);
    let jobs = std::env::var("JOBS").ok().and_then(|j| j.parse().ok()).unwrap_or(4);
    std::thread::scope(|s| {
        for _ in 0..jobs {
            std::thread::Builder::new().stack_size(64 << 20).spawn_scoped(s, || {
                while let Some((i, (n, t))) = { let i = next.fetch_add(1, Ordering::Relaxed); cases.get(i).map(|c| (i, c)) } {
                    let (v, r) = catch_unwind(AssertUnwindSafe(|| one(t, how))).unwrap_or(("PANIC".into(), "-".into()));
                    let l = format!("{n}\t{}\t{}\n", v.replace('\n', " | "), r.replace('\n', "\\n"));
                    all.lock().unwrap()[i] = l
                }
            }).unwrap();
        }
    });
    std::io::stdout().write_all(all.into_inner().unwrap().concat().as_bytes()).unwrap()
}
