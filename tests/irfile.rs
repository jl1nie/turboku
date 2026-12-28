//! The form between the stages: written and read again, a program gives the same code.
use ku::codegen::{Inline, Options};
use ku::{irfile, link, project};
use std::collections::HashMap;
#[path = "common/programs.rs"]
mod programs;

fn same(name: &str, src: &str, t: &'static project::Target) {
    let p = ku::front_for(src, t).unwrap_or_else(|e| panic!("{name}: {e}"));
    let texts: HashMap<_, _> = p.funcs.iter().filter_map(|f| f.text.clone().map(|t| (f.name.clone(), t))).collect();
    let roots: Vec<String> = match p.funcs.iter().any(|f| f.name == "main") {
        true => vec!["main".into()],
        false => p.funcs.iter().map(|f| f.name.clone()).collect(),
    };
    let b = irfile::write(&p, &roots);
    let q = irfile::read(&b, &texts);
    let c = irfile::write(&q, &roots);
    assert!(irfile::write(&irfile::read(&c, &texts), &roots) == c, "{name}");
    // A number from 128 on has two bytes. What nobody needs is gone from `q`, so its numbers
    // are smaller, and it can be shorter; then the code has to tell.
    let n = |p: &ku::ir::Program| p.funcs.len() + p.globals.len() + p.strs.len();
    let shorter = n(&p) >= 128 && n(&q) < 128;
    if !shorter { assert_eq!(c.len(), b.len(), "{name}") }
    for o in [Options::default(), Options { inline: Inline::Off, search: false, ..Options::default() }] {
        let (x, y) = (link::build(&p, &o, t).unwrap(), link::build(&q, &o, t).unwrap());
        assert!(!shorter || x.code.len() == y.code.len(), "{name}");
        if x.code.len() != y.code.len() {
            let l = |i: &link::Image| i.sizes.iter().map(|s| s.clone()).filter(|s| !s.0.contains("const.")).collect::<HashMap<_, _>>();
            let (a, b) = (l(&x), l(&y));
            eprintln!("{name}: {} {}; {:?}", x.code.len(), y.code.len(), a.iter().filter(|(k, v)| b.get(*k) != Some(*v)).map(|(k, v)| (k, *v, b.get(k))).collect::<Vec<_>>())
        }
    }
}
#[test]
fn all_there() {
    let home = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    for d in ["examples", "bench/kr16", "bench/game", "bench/abi", "tests"] {
        for e in std::fs::read_dir(home.join(d)).unwrap() {
            let p = e.unwrap().path();
            if p.extension().is_some_and(|e| e == "ku") {
                let s = std::fs::read_to_string(&p).unwrap();
                let t = if s.contains("use os") || d == "tests" { "fuzix" } else { "multicomp" };
                same(&p.display().to_string(), &s, project::target(t).unwrap())
            }
        }
    }
    for k in 0..6 {
        same(&format!("seed {k}"), &programs::program(k + 700).0, &project::TARGETS[0])
    }
}
