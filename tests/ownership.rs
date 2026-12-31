//! Own types: what the check lets through, what it refuses, and that the code still does the right thing.
use ku::codegen::{Inline, Options};
#[path = "common/all.rs"]
mod all;
#[path = "common/owned.rs"]
mod owned;
use owned::PRE;
/// Runs with every set of options.
fn ok(body: &str) -> u16 {
    let src = format!("{PRE}{body}");
    let r: Vec<u16> = [Options::default(), Options { size: 30.0, ..Options::default() }, Options { search: false, ..Options::default() }, Options { inline: Inline::Off, ..Options::default() }, Options { inline: Inline::All, ..Options::default() }, Options { inline: Inline::Small, size: 30.0, ..Options::default() }]
        .iter()
        .map(|o| {
            let i = ku::compile(&src, o).unwrap_or_else(|e| panic!("{e}\n{body}"));
            ku::run::call(&i, &mut ku::run::load(&i), "f", &[]).unwrap_or_else(|e| panic!("{e}\n{body}")).ret
        })
        .collect();
    assert!(r.iter().all(|x| *x == r[0]), "{r:?}\n{body}");
    r[0]
}
fn refused(body: &str, why: &str) {
    match ku::front(&format!("{PRE}{body}")) {
        Ok(_) => panic!("accepted: {body}"),
        Err(e) => assert!(e.msg.contains(why), "{e}\n{body}"),
    }
}
#[test]
fn moves_work() {
    let t = |b: &str, want: u16| assert_eq!(ok(&format!("fn f() -> u16 {{ {{ {b} }}\n return log }}")), want, "{b}");
    all::each(owned::WORK, |(b, want)| {
        t(b, *want)
    });
}
#[test]
fn places_that_keep_their_value() {
    let t = |b: &str, want: u16| assert_eq!(ok(&format!("fn put(i: u8, o: Option<File>) {{ match replace(&mut table[i], o) {{ Some(f) => close(f), None => {{}} }} }}\nfn f() -> u16 {{ slot = None\n for p in &mut table {{ match replace(p, None) {{ Some(f) => close(f), None => {{}} }} }}\n log = 0\n {b}\n return log }}").replace(" slot = None\n", "")), want, "{b}");
    all::each(owned::PLACES, |(b, want)| {
        t(b, *want)
    });
}
#[test]
fn mistakes_with_owned_values() {
    let t = |b: &str, why: &str| refused(&format!("fn f() -> u16 {{ {b}\n return log }}"), why);
    all::each(owned::WRONG, |(b, why)| {
        t(b, why)
    });
    all::each(owned::WRONG_ITEMS, |(b, why)| {
        refused(b, why)
    });
}
#[test]
fn lending_anything() {
    assert_eq!(ok("struct P { a: u16, b: u16, c: u16 }\nfn inc(n: &mut u16) { n.* += 1 }\nfn sum(p: &mut P) -> u16 { inc(&mut p.a)\n return p.a + p.b + p.c }\nfn set(a: &mut [4]u8, i: u8) { a[i] = 7 }\nvar buf: [4]u8\nfn f() -> u16 { var n = 5\n inc(&mut n)\n var p = P(1, 2, 3)\n set(&mut buf, 2)\n return n * 100 + sum(&mut p) + u16(buf[2]) }"), 614);
    refused("fn inc(n: &mut u16) { n.* += 1 }\nfn f() { var n: u8 = 5\n inc(&mut n) }", "expected u16, found u8");
}
#[test]
fn lent_for_reading_or_changing() {
    let p = "struct P { a: u16, b: u16, l: [..4]u8 }\nfn inc(n: &mut u16) { n.* += 1 }\nfn two(n: &mut u16) { inc(n)\n inc(n) }\nfn see(p: &P) -> u16 { return p.a + p.b }\nlet list: [3]u16 = [1, 2, 3]\n";
    // `var` is short for `let mut`, also for globals and where a struct is taken apart.
    assert_eq!(ok(&format!("{p}let mut g: u16 = 4\npub var h: u16\nfn f() -> u16 {{ let mut n = 5\n two(&mut n)\n inc(&mut g)\n h = 1\n let mut P(a, b, _) = P(1, 2, [])\n a += b\n var P(c, _, _) = P(7, 8, [])\n c += 1\n return n * 1000 + g * 100 + a * 10 + c + h }}")), 7539);
    // What a pattern or a parameter names is the function's own.
    assert_eq!(ok(&format!("{p}fn g(mut n: u16) -> u16 {{ two(&mut n)\n return n }}\nfn f() -> u16 {{ let o = Some(3)\n var r: u16 = 0\n match o {{ Some(mut x) => {{ inc(&mut x)\n r = x * 10 }}, None => {{}} }}\n match o {{ Some(x) => r += x, None => {{}} }}\n return r * 10 + g(1) }}")), 433);
    let t = |b: &str, why: &str| refused(&format!("{p}{b}"), why);
    t("fn g(p: &P) { p.a = 1 }", "'p' is only lent for reading; to change it, take it as 'p: &mut P'");
    t("fn g(n: &u16) { n.* += 1 }", "only lent for reading");
    t("fn g(p: &P) { inc(&mut p.a) }", "only lent for reading");
    t("fn g(p: &P) { p.l.push(1) }", "only lent for reading");
    t("fn g(p: &P) { let x = replace(&mut p.a, 1) }", "only lent for reading");
    t("fn each(f: &fn()) { f() }\nfn g(n: &u16) { each(|| { n.* += 1 }) }".replace("||", "| |").as_str(), "only lent for reading");
    t("fn g() { let n: u16 = 1\n inc(&mut n) }", "'n' does not change; declare it with var (let mut)");
    t("fn g() { inc(&mut list[1]) }", "'list' does not change");
    t("fn g() { for i in 0..3 { inc(&mut i) } }", "'i' does not change");
    t("fn h(f: fn(&u16)) { }\nfn g() { h(inc) }", "expected fn(&u16), found fn(&mut u16)");
}
