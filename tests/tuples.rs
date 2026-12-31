//! Tuples: values of a function together, their parts, and taking them apart.
use ku::codegen::{Inline, Options};
use ku::fuzix::World;
use ku::project;

fn said(src: &str) -> String {
    let mut all = vec![];
    for o in [Options::default(), Options { inline: Inline::Off, size: 30.0, ..Options::default() }] {
        let i = ku::compile_for(src, &o, project::target("fuzix").unwrap()).unwrap_or_else(|e| panic!("{e}\n{src}"));
        all.push(String::from_utf8(World::default().run(&i, None, &["x"], 10_000_000).unwrap().said).unwrap())
    }
    assert_eq!(all[0], all[1]);
    all.pop().unwrap()
}
fn wrong(body: &str) -> String {
    match ku::front(&format!("own struct F {{ n: u8 }} drop close\nfn open(n: u8) -> F {{ return F(n) }}\nfn close(f: F) {{ let F(_) = f }}\nfn main() {{\n{body}\n}}\n")) {
        Ok(_) => "fine".into(),
        Err(e) => e.msg,
    }
}
#[test]
fn values_together() {
    assert_eq!(said(include_str!("tuples.ku")), "123 4 8 1 43 4 9 707 1003 15 5 ");
    // Whoever has such a type of their own has tuples all the same.
    assert_eq!(said("struct T2 { a: u8 }\nenum T3 { A, B }\nstruct T4<T> { v: T }\nfn two() -> (u8, u8) { return (1, 2) }\nfn main() { let (a, b) = two()\n let c = (a, b, T2(3))\n let d = (1, 2, T3.B, T4(9))\n print(\"{a} {c.2.a} {d.3.v}\") }"), "1 3 9")
}
#[test]
fn owned_values() {
    assert_eq!(wrong("let (a, b) = (open(1), open(2))\nclose(b)\nclose(a)"), "fine");
    assert_eq!(wrong("let p = (open(1), 5)\nlet (a, _) = p\nclose(a)"), "fine");
    assert_eq!(wrong("let (a, b) = (open(1), open(2))\nclose(b)"), "fine");
    assert_eq!(wrong("let p = (open(1), 5)\nlet q = p\nlet (a, _) = p\nclose(a)"), "'p' was given away on line 6");
    assert_eq!(wrong("let (a, _b) = (open(1), open(2))\nclose(a)"), "fine");
}
#[test]
fn mistakes() {
    assert!(wrong("let (a, b, c) = (1, 2)").ends_with("with 2 names"));
    assert!(wrong("let (a, b) = 5").starts_with("only a struct or a tuple is taken apart like this"));
    assert_eq!(wrong("let x: (u8, u8) = (1, 300)"), "300 does not fit in u8");
    assert!(wrong("let x: (u8, u8) = (1, 2, 3)").starts_with("expected (u8, u8), found ("));
    assert!(wrong("let x: (u8, u16) = (1, 2)\nlet y = x.2").ends_with("has no field '2'"));
    assert_eq!(wrong("let x = (1, 2, 3, 4, 5)"), "a tuple has two to four values; use a struct for more");
    assert_eq!(wrong("let x = (1, 2)\nx.0 = 3"), "'x' does not change; declare it with var (let mut), or write mut in front of its name in a pattern or a parameter");
}
