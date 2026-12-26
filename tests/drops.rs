//! What is still held where its variable ends is dropped there, once.
use ku::codegen::{Inline, Options};
use ku::fuzix::World;
use ku::project;
#[allow(dead_code)]
#[path = "common/options.rs"]
mod options;
#[allow(dead_code)]
#[path = "common/programs.rs"]
mod programs;

#[test]
fn random_drops() {
    let env = |n: &str, d: u64| std::env::var(n).ok().and_then(|v| v.parse().ok()).unwrap_or(d);
    let (n, first) = (env("KU_DROPS", 600), env("KU_SEED", 1));
    let next = std::sync::atomic::AtomicU64::new(first);
    let yes = std::sync::atomic::AtomicU64::new(0);
    let t = project::target("fuzix").unwrap();
    std::thread::scope(|s| {
        for _ in 0..8 {
            s.spawn(|| loop {
                let k = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if k >= first + n {
                    break;
                }
                let src = options::flights(k);
                if let Err(e) = ku::front_for(&src, t) {
                    if std::env::var("KU_WHY").is_ok() {
                        println!("{}", e.msg)
                    }
                    let known = ["was given away", "is given away", "may have no value"];
                    assert!(known.iter().any(|k| e.msg.contains(k)), "seed {k}: line {}: {}\n{src}", e.line, e.msg);
                    continue;
                }
                yes.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                let mut all: Vec<String> = vec![];
                for o in [Options::default(), Options { inline: Inline::Off, ..Options::default() }, Options { search: false, ..Options::default() }] {
                    let i = ku::compile_for(&src, &o, t).unwrap_or_else(|e| panic!("seed {k}: {e}\n{src}"));
                    let e = World::default().run(&i, None, &["x"], 60_000_000).unwrap_or_else(|e| panic!("seed {k}: {e}\n{src}"));
                    all.push(String::from_utf8_lossy(&e.said).into())
                }
                assert!(all[0].ends_with(" 0") && !all[0].contains("twice") && !all[0].contains("gone"), "seed {k}: {}\n{src}", all[0]);
                assert!(all.iter().all(|a| *a == all[0]), "seed {k}: {all:?}\n{src}")
            });
        }
    });
    let yes = yes.into_inner();
    println!("{yes} of {n} accepted");
    assert!(yes * 3 > n, "{yes} of {n}")
}
