//! The m68k: `ku-fuzz-68 PROGRAMS [check]` tells of each program what rust/src/main.rs tells, one line each.
//! The Rust compiler makes the program for NetBSD, and QEMU runs it; with KU_BY=ku the compiler written in ku, which
//! runs on the m68k itself, makes it. QEMU_M68K_CPU is the processor: m68040, or m68030.
//! `check`: only what the Rust compiler says for this width of `usize`; that needs no QEMU.
//! Needs a tree with src/m68k (the branch m68k-ku). The numbers are written to the console in place of `Told`.
use ku::codegen::Range;
use ku::m68k::{build, run};
use ku::machine::M68K;
use ku::modules::{self, Places};
use std::collections::BTreeMap;
use std::io::Write;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::atomic::{AtomicUsize, Ordering};
type Files = BTreeMap<String, Vec<u8>>;

/// The compiler in ku with all it needs, made once for each build of this program.
fn kit() -> Files {
    let exe = std::env::current_exe().unwrap();
    let at = std::fs::metadata(&exe).unwrap().modified().unwrap().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let dir = exe.with_file_name(format!("kit68-{at:x}"));
    if !dir.join("done").exists() {
        ku::kit68(&dir).unwrap();
        std::fs::write(dir.join("done"), "").unwrap()
    }
    let mut all = Files::new();
    for (d, n) in [(dir.clone(), ""), (dir.join("lib"), "lib/")] {
        for e in std::fs::read_dir(d).unwrap() {
            let p = e.unwrap().path();
            if p.is_file() { all.insert(format!("{n}{}", p.file_name().unwrap().to_str().unwrap()), std::fs::read(&p).unwrap()); }
        }
    }
    all
}
/// What it does: `done` and what it wrote, `stop`, or something else that is wrong.
fn ran(elf: &[u8]) -> String {
    let mut w = run::World::new(run::Disk::Memory(Default::default()), b"");
    match w.run(elf, &["a"], &[]) {
        Ok(run::End::Exit(0)) => format!("done {}", String::from_utf8_lossy(&w.out)).trim_end().to_string(),
        Ok(run::End::Exit(_)) => "stop".into(),
        Ok(run::End::Signal { signal, pc }) => format!("SIGNAL {signal} at {pc:#x}"),
        Err(e) => format!("NOT RUN {e}"),
    }
}
fn by_rust(src: &str, runs: bool) -> (String, String) {
    let t = ku::project::target("netbsd").unwrap();
    let mods = match modules::load(if runs { "main.ku" } else { "" }, src, &Places { target: t.files, ..Default::default() }) { Ok(m) => m, Err(e) => return (e.to_string(), "-".into()) };
    match ku::check_for(&mods, Range::Open, &M68K) {
        Err(e) => {
            // All mistakes, as for the 6809; what is no matter of the rules is only said here.
            let all = ku::judged_for(&mods, &M68K).mistakes.iter().map(|e| e.to_string()).collect::<Vec<_>>().join("\n");
            (if all.is_empty() { e.to_string() } else { all }, "-".into())
        }
        Ok(_) if !runs => ("takes".into(), "-".into()),
        Ok((p, code)) => ("takes".into(), build::build(&p, &code, t, "main").map_or_else(|e| format!("BUILD {e}"), |i| ran(&i.elf))),
    }
}
fn by_ku(src: &str, kit: &Files) -> (String, String) {
    let mut d = kit.clone();
    d.insert("main.ku".into(), src.as_bytes().to_vec());
    let mut w = run::World::new(run::Disk::Memory(d), b"");
    match w.run(&kit["ku"], &["/ku", "-L", ".", "-o", "out.x", "main.ku"], &[]) {
        Ok(run::End::Exit(0)) => match w.file("out.x") { Some(elf) => ("takes".into(), ran(&elf)), None => ("NOTHING MADE".into(), "-".into()) },
        Ok(run::End::Exit(_)) => (String::from_utf8_lossy(&[w.out, w.err].concat()).trim_end().to_string(), "-".into()),
        Ok(run::End::Signal { signal, pc }) => (format!("SIGNAL {signal} at {pc:#x} in the compiler"), "-".into()),
        Err(e) => (format!("NOT RUN {e}"), "-".into()),
    }
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let text = std::fs::read_to_string(&a[1]).unwrap();
    let runs = a.get(2).is_none_or(|x| x != "check");
    let kit = (std::env::var("KU_BY").is_ok_and(|v| v == "ku")).then(kit);
    if (runs || kit.is_some()) && !run::available() { eprintln!("QEMU's user mode is missing (qemu-m68k, or QEMU_M68K)"); std::process::exit(1) }
    let cases: Vec<(&str, String)> = text.split("### ").skip(1).map(|c| c.split_once('\n').unwrap()).map(|(n, t)| {
        // As it is, for `check`: the lines stay those of the 6809.
        if !runs && kit.is_none() { return (n, t.to_string()) }
        let c = t.replace(" Told[Many] = n\n Many += 1\n", " con.putn(u16(n))\n con.putc(' ')\n");
        (n, if c == t { c } else { format!("use con\n{c}") })
    }).collect();
    std::panic::set_hook(Box::new(|_| {}));
    let next = AtomicUsize::new(0);
    let all = std::sync::Mutex::new(vec![String::new(); cases.len()]);
    let jobs = std::env::var("JOBS").ok().and_then(|j| j.parse().ok()).unwrap_or(4);
    std::thread::scope(|s| {
        for _ in 0..jobs {
            std::thread::Builder::new().stack_size(64 << 20).spawn_scoped(s, || {
                while let Some((i, (n, t))) = { let i = next.fetch_add(1, Ordering::Relaxed); cases.get(i).map(|c| (i, c)) } {
                    let f = || match &kit { Some(k) => by_ku(t, k), None => by_rust(t, runs) };
                    let (v, r) = catch_unwind(AssertUnwindSafe(f)).unwrap_or(("PANIC".into(), "-".into()));
                    all.lock().unwrap()[i] = format!("{n}\t{}\t{}\n", v.replace('\n', " | "), r.replace('\n', "\\n"))
                }
            }).unwrap();
        }
    });
    std::io::stdout().write_all(all.into_inner().unwrap().concat().as_bytes()).unwrap()
}
