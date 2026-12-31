//! Chains of steps over ranges, arrays and slices, made into one loop.
use ku::codegen::{Inline, Options};
#[path = "common/all.rs"]
mod all;
#[path = "common/chains.rs"]
mod chains;
fn options() -> [Options; 6] {
    let quick = Options { effort: 15_000, ..Options::default() };
    [quick.clone(), Options { size: 30.0, ..quick.clone() }, Options { search: false, ..quick.clone() }, Options { inline: Inline::Off, ..quick.clone() }, Options { inline: Inline::All, ..quick.clone() }, Options { inline: Inline::Small, size: 30.0, ..quick }]
}
#[test]
fn chains_work() {
    let mut bad = vec![];
    for (b, want) in chains::cases() {
        let src = chains::with("", &format!("fn f() -> u16 {{ {b} }}"));
        for o in options() {
            let r = ku::compile(&src, &o).map_err(|e| e.to_string()).and_then(|i| ku::run::call(&i, &mut ku::run::load(&i), "f", &[]).map(|r| r.ret));
            if r != Ok(want) {
                bad.push(format!("{r:?} not {want}: {b}"));
                break;
            }
        }
    }
    assert!(bad.is_empty(), "{}", bad.join("\n\n"));
}
#[test]
fn mistakes() {
    all::each(chains::WRONG, |(b, why)| {
        let e = ku::front(&chains::with("", &format!("fn f() {{ {b} }}"))).err().unwrap_or_else(|| panic!("accepted: {b}")).msg;
        assert!(e.contains(why), "{e}\n{b}");
        println!("{e}")
    });
}
#[test]
fn random_chains() {
    let get = |k: &str, d: u64| std::env::var(k).ok().and_then(|v| v.parse().ok()).unwrap_or(d);
    let (from, count) = (get("KU_SEED", 1), get("KU_CHAINS", 150));
    let n = std::thread::available_parallelism().map_or(2, |n| n.get() as u64);
    std::thread::scope(|s| {
        for k in 0..n {
            s.spawn(move || for seed in (from + k..from + count).step_by(n as usize) {
                let (src, want) = chains::program(seed, "");
                for o in options() {
                    let i = ku::compile(&src, &o).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{src}"));
                    let got = ku::run::call(&i, &mut ku::run::load(&i), "f", &[]).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{src}")).ret;
                    assert!(got == want, "seed {seed}, search {}: {got} instead of {want}\n{}", o.search, &src[src.find("fn f()").unwrap()..]);
                }
            });
        }
    })
}
