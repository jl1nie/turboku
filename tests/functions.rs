//! Functions as values and closures: what works, what is refused, and random programs
//! whose closures read and write outer variables, against a direct evaluation in Rust.
use ku::codegen::{Inline, Options};
#[path = "common/closures.rs"]
mod closures;

fn options() -> [Options; 6] {
    [Options { effort: 15_000, ..Options::default() }, Options { size: 30.0, effort: 10_000, ..Options::default() }, Options { search: false, ..Options::default() }, Options { inline: Inline::Off, effort: 10_000, ..Options::default() }, Options { inline: Inline::All, effort: 10_000, ..Options::default() }, Options { inline: Inline::Small, size: 30.0, effort: 10_000, ..Options::default() }]
}
fn run(src: &str) -> u16 {
    let r: Vec<u16> = options().iter().map(|o| {
        let i = ku::compile(src, o).unwrap_or_else(|e| panic!("{e}\n{src}"));
        ku::run::call(&i, &mut ku::run::load(&i), "f", &[]).unwrap_or_else(|e| panic!("{e}\n{src}")).ret
    }).collect();
    assert!(r.iter().all(|x| *x == r[0]), "{r:?}\n{src}");
    r[0]
}
const PRE: &str = "
own struct File { id: u8, pos: u16 } drop close
struct P { a: u16, b: u16, c: u16 }
struct Ops { n: u8, go: fn(u16) -> u16 }
var log: u16
fn open(n: u8) -> File { return File(n, 0) }
fn read(f: &mut File) -> u16 { f.pos += 1
 return u16(f.id) + f.pos }
fn close(f: File) { let File(id, _) = f
 log += u16(id) }
fn inc(x: u16) -> u16 { return x + 1 }
fn dbl(x: u16) -> u16 { return x + x }
let table: [2]fn(u16) -> u16 = [inc, dbl]
fn times(n: u16, f: &fn(u16)) { for i in 0..n { f(i) } }
fn on(n: u16, f: &fn(u16)) { times(n, &f) }
fn map(x: u16, f: &fn(u16) -> u16) -> u16 { return f(f(x)) }
fn both(f: &fn(u16) -> u16, g: &fn(u16) -> u16, x: u16) -> u16 { return f(g(x)) + g(f(x)) }
fn pick(up: bool) -> fn(u16) -> u16 { if up { return inc }
 return dbl }
fn call(f: fn(u16) -> u16, x: u16) -> u16 { return f(x) }
fn mk(f: &fn(u16) -> P, n: u16) -> u16 { let p = f(n)
 return p.a * 100 + p.b * 10 + p.c }
fn find(n: u16, f: &fn(u16) -> Option<u16>) -> u16 { for i in 0..n { match f(i) { Some(v) => return v, None => {} } }
 return 99 }
fn with(f: &fn(&mut File) -> u16) -> u16 { var x = open(3)
 let r = f(&mut x)
 close(x)
 return r }
fn two(a: File, f: &fn(u16)) { close(a) }
fn give(f: &fn(File)) { f(open(5)) }
";
/// The place of a closure's outer variables comes in Y, and so does that of one that is called in it.
/// Afterwards it still has to find its own.
#[test]
fn a_closure_that_calls_what_it_was_given() {
    let sum = "fn sum(g: &fn(u16) -> u16) -> u16 { var s = 0\n times(3, |i| { s += g(i) })\n return s }\n";
    let twice = "fn twice(g: &fn(u16) -> u16) -> u16 { var s = 1\n var u = 5\n times(3, |i| { s += g(i) * u\n u = s + g(u) })\n return s + u }\n";
    let keeps = "fn keeps() -> u16 { var k = 2\n let r = sum(|x| { k += 1\n return x * k })\n return r + k }\n";
    assert_eq!(run(&format!("{PRE}{sum}fn f() -> u16 {{ return sum(&inc) * 10 + sum(&dbl) }}")), 66);
    assert_eq!(run(&format!("{PRE}{twice}fn f() -> u16 {{ return twice(&inc) }}")), {
        let (mut s, mut u) = (1, 5);
        for i in 0..3 { (s, u) = { let s = s + (i + 1) * u; (s, s + u + 1) } }
        s + u
    });
    assert_eq!(run(&format!("{PRE}{sum}{keeps}fn f() -> u16 {{ return keeps() }}")), 4 + 10 + 5);
}
#[test]
fn functions_as_values() {
    let t = |b: &str, want: u16| assert_eq!(run(&format!("{PRE}fn f() -> u16 {{ {b} }}")), want, "{b}");
    t("return call(inc, 4) * 10 + call(dbl, 4)", 58);
    t("let g = pick(false)\n return g(7) + pick(true)(1)", 16);
    t("var r = 0\n for i in 0..2 { r = r * 10 + table[i](4) }\n return r", 58);
    t("let o = Ops(2, dbl)\n return o.go(3) + u16(o.n)", 8);
    t("var o = [1]Ops\n return 0".replace("[1]Ops", "Ops(1, inc)").as_str(), 0);
    t("var g = inc\n if g == inc { g = dbl }\n return g(6)", 12);
    t("return call(|x| x * 3, 5)", 15);
    t("let g: fn(u16) -> u16 = |x| { return x ^ 5 }\n return g(1)", 4);
    t("return map(3, &inc) * 10 + map(3, &|_|)".replace("&|_|)", "&table[1])").as_str(), 62);
}
#[test]
fn closures_work() {
    let t = |b: &str, want: u16| assert_eq!(run(&format!("{PRE}fn f() -> u16 {{ {b} }}")), want, "{b}");
    t("var s = 0\n times(5, |i| { s += i })\n return s", 10);
    t("var s = 0\n on(5, |i| { s += i })\n return s", 10);
    t("var a = 1\n var b = 0\n times(5, |i| { let t = a + b\n b = a\n a = t })\n return a * 10 + b", 85);
    // Still read and written by the function itself, also in a loop.
    t("var s = 1\n for k in 0..3 { s += k\n times(2, |i| { s = s * 2 + k })\n s -= 1 }\n return s", 85);
    t("let k = 7\n return map(1, |x| x * k)", 49);
    t("var p = P(1, 2, 3)\n times(3, |i| { p.b += i\n p.c = p.a })\n return p.a * 100 + p.b * 10 + p.c", 151);
    t("return mk(|x| P(x, x + 1, x + 2), 3)", 345);
    t("return find(9, |x| { if x * x > 20 { return Some(x) }\n return None })", 5);
    t("var n = 0\n return both(|x| { n += 1\n return x + n }, |x| x * 2, 5) * 10 + n", 252);
    // Closures inside closures.
    t("var s = 0\n times(3, |i| times(2, |j| { s += i * 10 + j }))\n return s", 63);
    t("var s = 0\n let k = 2\n times(2, |i| { var u = i\n times(2, |j| times(2, |m| { u += j + k\n s += u + m })) })\n return s", 54);
    // Parameters are caught too: numbers, structs, lent things and lent functions.
    t("return g(3, P(1, 2, 3)) }\nfn g(mut n: u16, mut p: P) -> u16 { times(2, |i| { n += p.c\n p.a += i })\n return n * 10 + p.a", 92);
    t("var a = 5\n h(&mut a)\n return a }\nfn h(x: &mut u16) { times(3, |i| { x += i })", 8);
    t("return j(&inc) }\nfn j(g: &fn(u16) -> u16) -> u16 { var s = 0\n times(3, |i| { s += g(i) })\n return s", 6);
    // Loop variables.
    t("var s = 0\n for i in 0..3 { times(2, |j| { s += i * j + i }) }\n return s", 9);
    // Owned values: lent inside, taken as parameters.
    t("var a = open(4)\n var s = 0\n times(2, |i| { s += read(&mut a) })\n close(a)\n return s * 10 + log", 114);
    t("give(|x| close(x))\n return with(|x| read(&mut x) + read(&mut x)) * 10 + log", 98);
}
#[test]
fn mistakes_with_functions() {
    let t = |b: &str, why: &str| {
        let e = ku::front(&format!("{PRE}fn f() -> u16 {{ {b}\n return 0 }}")).err().unwrap_or_else(|| panic!("accepted: {b}")).msg;
        assert!(e.contains(why), "{e}\n{b}")
    };
    // A closure that uses outer variables cannot outlive them.
    t("var s = 0\n let g: fn(u16) -> u16 = |x| x + s", "can only be lent");
    t("var s = 0\n call(|x| x + s, 1)", "can only be lent");
    t("let g = |x| x + 1", "needs a place that says its type");
    refused("fn keep(g: &fn(u16) -> u16) -> fn(u16) -> u16 { return g }", "only lent here");
    refused("var slot: Option<fn(u16) -> u16>\nfn keep(g: &fn(u16) -> u16) { slot = Some(g) }", "only lent here");
    refused("fn keep(g: &fn(u16) -> u16) { call(g, 1) }", "only lent here");
    t("times(3, |i| { return i })", "returns nothing");
    t("times(3, |i, j| { })", "takes 1 values");
    t("times(3, inc)", "takes a function here");
    t("times(3, &inc)", "expected fn(u16), found fn(u16) -> u16");
    t("for i in 0..3 { times(3, |j| { break }) }", "belong in a loop");
    t("let x = 3\n x(1)", "only functions can be called");
    t("map(3, |x| { if x > 1 { return 1 } })", "can end without returning");
    // Owned values.
    t("var a = open(1)\n times(2, |i| close(a))", "inside a closure");
    t("var a = open(1)\n times(1, |i| { close(a)\n return })", "inside a closure");
    t("var a = open(1)\n close(a)\n times(2, |i| { log = read(&mut a) })", "was given away");
    t("var g = open(1)\n two(g, |i| { log = read(&mut g) })", "in the same expression");
}
fn refused(b: &str, why: &str) {
    let e = ku::front(&format!("{PRE}{b}")).err().unwrap_or_else(|| panic!("accepted: {b}")).msg;
    assert!(e.contains(why), "{e}\n{b}")
}

#[test]
fn random_closures() {
    let get = |k: &str, d: u64| std::env::var(k).ok().and_then(|v| v.parse().ok()).unwrap_or(d);
    let (from, count) = (get("KU_SEED", 1), get("KU_CLOSURES", 150));
    let mut ran = 0;
    for seed in from..from + count {
        let Some((b, want)) = closures::body(seed) else { continue };
        ran += 1;
        let src = format!("{PRE}fn f() -> u16 {{ {b} }}");
        for o in options() {
            let i = ku::compile(&src, &o).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{b}"));
            let got = ku::run::call(&i, &mut ku::run::load(&i), "f", &[]).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{b}")).ret;
            assert_eq!(got, want, "seed {seed}, search {}\n{b}", o.search);
        }
    }
    assert!(ran * 2 > count);
}
