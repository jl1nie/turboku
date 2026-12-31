//! Each program of PROBE (`### name`, then the text) compiled and run on the imitated FUZIX, with and without the search
//! for better code. Copied to tests/ of the compiler by setup.sh.
use ku::codegen::{Inline, Options};
use ku::fuzix::World;
use std::panic::{AssertUnwindSafe, catch_unwind};
#[test]
fn emu() {
    let t = std::fs::read_to_string(std::env::var("PROBE").unwrap()).unwrap();
    let cases: Vec<(&str, &str)> = t.split("### ").skip(1).map(|c| c.split_once('\n').unwrap()).collect();
    std::panic::set_hook(Box::new(|_| {}));
    let next = std::sync::atomic::AtomicUsize::new(0);
    let all = std::sync::Mutex::new(vec![String::new(); cases.len()]);
    let run = |src: &str, o: &Options| -> Result<String, String> {
        let f = ku::project::target("fuzix").unwrap();
        let p = ku::modules::load("main.ku", src, &ku::modules::Places { dirs: vec![], target: f.files, ..Default::default() })
            .and_then(|m| ku::check(&m)).map_err(|e| format!("says: {}: {}", e.line, e.msg))?;
        let i = ku::link::build(&p, o, f).map_err(|e| format!("says: {e}"))?;
        let e = World::default().run(&i, None, &["x"], 60_000_000).map_err(|e| format!("RUN: {e}"))?;
        Ok(format!("runs: {:?} [{}]", String::from_utf8_lossy(&e.said), e.b))
    };
    let show = |src: &str, o: &Options| match catch_unwind(AssertUnwindSafe(|| run(src, o))) { Ok(Ok(s)) | Ok(Err(s)) => s.replace('\n', " | "), Err(_) => "PANIC".into() };
    std::thread::scope(|s| { for _ in 0..4 { s.spawn(|| while let Some((i, (n, t))) = { let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed); cases.get(i).map(|c| (i, c)) } {
        let a = show(t, &Options::default());
        let b = if a.starts_with("says") { a.clone() } else { show(t, &Options { search: false, inline: Inline::Off, ..Options::default() }) };
        all.lock().unwrap()[i] = if a == b { format!("### {n}\n  rust {a}\n") } else { format!("### {n}\n  rust {a}\n  plain {b}\n") }
    }); } });
    print!("{}", all.into_inner().unwrap().concat())
}
