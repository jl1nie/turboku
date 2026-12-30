//! Random programs: the compiled code must do what the unoptimised tree means.
//! KU_FUZZ=count KU_SEED=first to search longer.
use ku::codegen::{Inline, Options};
#[path = "common/programs.rs"]
mod programs;
use programs::{Rng, program};

/// None when the program is fine or means nothing (say, it never ends).
fn try_one(seed: u64) -> Result<bool, String> {
    let (src, params) = program(seed);
    let ir = match ku::front(&src) {
        Ok(i) => i,
        Err(e) => return if e.msg.contains("fit") || e.msg.contains("differ") || e.msg.contains("expected") { if std::env::var("KU_SHOW").is_ok() { eprintln!("{e}: {}", src.lines().nth(e.line as usize - 1).unwrap_or("")) }; Ok(false) } else { Err(format!("{e}\n{src}")) },
    };
    let mut ran = false;
    for (k, o) in [Options { effort: 15_000, ..Options::default() }, Options { size: 30.0, effort: 10_000, ..Options::default() }, Options { search: false, ..Options::default() }, Options { inline: Inline::Off, effort: 10_000, ..Options::default() }, Options { inline: Inline::All, effort: 10_000, ..Options::default() }, Options { inline: Inline::Small, size: 30.0, effort: 10_000, ..Options::default() }].iter().enumerate() {
        let img = std::panic::catch_unwind(|| ku::compile(&src, o)).map_err(|_| format!("panic, options {k}\n{src}"))?.map_err(|e| format!("{e}\n{src}"))?;
        let mut r = Rng(seed ^ 0xabcdef | 1);
        for _ in 0..3 {
            let mut m = ku::run::load(&img);
            let (b, n) = (img.bss.0 as usize, img.bss.1 as usize);
            for x in &mut m.0[b..b + n] {
                *x = if r.yes(50) { r.n(256) as u8 } else { r.n(8) as u8 }
            }
            for (g, n) in [("ge", 4), ("gb", 3)] {
                let v = r.n(n) as u8;
                if let Some(a) = img.syms.get(g) {
                    m.0[*a as usize] = v
                }
            }
            let args: Vec<u16> = params.iter().map(|t| if t.ends_with('8') { r.n(256) as u16 } else if r.yes(50) { r.n(65536) as u16 } else { r.n(40) as u16 }).collect();
            let mut it = ku::interp::Interp::new(&ir, m.0.to_vec(), &img.syms);
            let f = ir.funcs.iter().position(|f| f.name == "test").unwrap();
            let a: Vec<i32> = args.iter().map(|a| *a as i32).collect();
            let want = match it.call(f, &a) {
                Ok(w) => w.0,
                Err(e) if e == "fuel" || e == "division by zero" => continue,
                Err(e) => return Err(format!("{e}\n{src}")),
            };
            ran = true;
            let got = ku::run::call(&img, &mut m, "test", &args).map_err(|e| format!("options {k} args {args:?}: {e}\n{src}\n{}", img.list()))?;
            if got.ret as i32 != want {
                return Err(format!("options {k} args {args:?}: result {} instead of {want}\n{src}", got.ret));
            }
            // Bytes a variant does not use may differ.
            for (g, used, size) in [("ge", [1, 2, 3, 3], 3), ("gb", [1, 4, 5, 5], 5)] {
                let Some(g) = img.syms.get(g) else { continue };
                let g = *g as usize;
                for m in [&mut m.0[..], &mut it.mem[..]] {
                    for k in used[(m[g] & 3) as usize]..size {
                        m[g + k] = 0
                    }
                }
            }
            if let Some(d) = (b..b + n).find(|a| m.0[*a] != it.mem[*a]) {
                let g = img.syms.iter().filter(|s| (s.1.to_owned() as usize) <= d && !s.0.contains('.') && s.0 != "bss.").max_by_key(|s| s.1).unwrap();
                return Err(format!("options {k} args {args:?}: {}+{} is {} instead of {}\n{src}", g.0, d - *g.1 as usize, m.0[d], it.mem[d]));
            }
        }
    }
    Ok(ran)
}
#[test]
fn random_programs() {
    let env = |n: &str, d: u64| std::env::var(n).ok().and_then(|v| v.parse().ok()).unwrap_or(d);
    let (n, first) = (env("KU_FUZZ", 120), env("KU_SEED", 1));
    let next = std::sync::atomic::AtomicU64::new(first);
    let ran = std::sync::atomic::AtomicU64::new(0);
    let bad = std::sync::Mutex::new(Vec::<(usize, u64, String)>::new());
    std::panic::set_hook(Box::new(|i| if !i.to_string().contains("random programs") { eprintln!("{i}") }));
    use std::sync::atomic::Ordering::Relaxed;
    std::thread::scope(|s| {
        for _ in 0..std::thread::available_parallelism().map_or(2, |n| n.get()) {
            s.spawn(|| loop {
                let k = next.fetch_add(1, Relaxed);
                if k >= first + n || bad.lock().unwrap().len() > 8 {
                    break;
                }
                let t = std::time::Instant::now();
                let r = try_one(k);
                if std::env::var("KU_SHOW").is_ok() {
                    eprintln!("seed {k}: {:?}", t.elapsed())
                }
                match r {
                    Ok(r) => {
                        ran.fetch_add(r as u64, Relaxed);
                    }
                    Err(e) => bad.lock().unwrap().push((e.len(), k, e)),
                }
            });
        }
    });
    let mut b = bad.into_inner().unwrap();
    b.sort();
    if let Some((_, k, e)) = b.first() {
        eprintln!("{} bad, shortest is seed {k}: {e}", b.len());
        panic!("random programs")
    }
    println!("{} programs compared", ran.load(Relaxed));
    assert!(ran.load(Relaxed) * 3 > n, "too few programs mean anything: {}", ran.load(Relaxed));
}
