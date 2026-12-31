//! What may be missing or fail, and texts with values in them.
use ku::codegen::{Inline, Options};
use ku::fuzix::World;
use ku::project;
#[path = "common/all.rs"]
mod all;
#[path = "common/options.rs"]
mod options;
#[allow(dead_code)]
#[path = "common/programs.rs"]
mod programs;

fn run(name: &str, src: &str) -> Vec<String> {
    let t = project::target("fuzix").unwrap();
    [Options::default(), Options { inline: Inline::Off, size: 30.0, ..Options::default() }, Options { search: false, ..Options::default() }]
        .iter()
        .map(|o| {
            let i = ku::compile_for(src, o, t).unwrap_or_else(|e| panic!("{name}: {e}\n{src}"));
            let e = World::default().run(&i, None, &["x"], 60_000_000).unwrap_or_else(|e| panic!("{name}: {e}\n{src}"));
            format!("{}[{}]\n", String::from_utf8_lossy(&e.said), e.b)
        })
        .collect()
}
#[test]
fn samples() {
    all::each(options::samples(), |(n, src, want)| {
        if std::env::var("KU_WANT").is_ok() {
            let p = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("tests/options/{n}.want"));
            std::fs::write(p, &run(&n, &src)[0]).unwrap();
            return;
        }
        for got in run(&n, &src) {
            assert_eq!(got, want, "{n}")
        }
    });
}
#[test]
fn mistakes() {
    all::each(options::WRONG, |(b, ret, why)| {
        let e = ku::front_for(&options::wrong(b, ret), project::target("fuzix").unwrap()).err().unwrap_or_else(|| panic!("accepted: {b}")).msg;
        assert!(e.contains(why), "{e}\n{b}")
    });
    all::each(options::RIGHT, |(b, ret)| {
        ku::front_for(&options::wrong(b, ret), &ku::project::TARGETS[0]).unwrap_or_else(|e| panic!("{e}\n{b}"));
    });
}
fn random(count: &str, many: u64, make: fn(u64) -> (String, String)) {
    let env = |n: &str, d: u64| std::env::var(n).ok().and_then(|v| v.parse().ok()).unwrap_or(d);
    let (n, first) = (env(count, many), env("KU_SEED", 1));
    let next = std::sync::atomic::AtomicU64::new(first);
    std::thread::scope(|s| {
        for _ in 0..4 {
            s.spawn(|| loop {
                let k = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if k >= first + n {
                    break;
                }
                let (src, want) = make(k);
                for got in run(&format!("seed {k}"), &src) {
                    assert_eq!(got, want.clone() + "[0]\n", "seed {k}\n{src}")
                }
            });
        }
    })
}
#[test]
fn random_failures() {
    random("KU_FAILS", 40, options::failing)
}
#[test]
fn random_texts() {
    random("KU_TEXTS", 40, options::texts)
}
