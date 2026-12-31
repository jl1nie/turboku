//! Random expressions with calls, structs and small enums by value, against a direct
//! evaluation in Rust. (tests/fuzz.rs starts after lowering, so it cannot see mistakes there.)
use ku::codegen::{Inline, Options};

const PRE: &str = "
var log: u16
struct P { a: u16, b: u8, c: u16 }
struct Q { p: P, n: u16 }
var gp: P
var arr: [4]P
fn note(n: u16) -> u16 { log = log * 31 + n
 return n }
fn mk(n: u16, m: u16) -> P { log = log * 31 + 7
 return P(n, u8(m), n ^ m) }
fn sum(mut p: P) -> u16 { log = log * 31 + p.c
 p.a += 1
 return p.a + u16(p.b) }
fn two(p: P, q: u16, r: P) -> u16 { log = log * 31 + q
 return p.a * 3 + q + r.c }
fn deep(q: Q) -> u16 { log = log * 31 + q.n
 return q.p.a - q.n }
fn opt(n: u16) -> Option<u16> { log = log * 31 + 5
 if n & 1 == 0 { return None }
 return Some(n) }
fn or(o: Option<u16>, d: u16) -> u16 { log = log * 31 + d
 match o { Some(v) => return v, None => return d } }
struct W { h: u8, l: u8 }
struct N { n: u16 }
var gw: W
fn wide(mut w: W, n: N) -> u16 { log = log * 31 + u16(w.l)
 w.h += 1
 return u16(w.h) * 256 + u16(w.l) + n.n }
fn mw(n: u16) -> W { log = log * 31 + 3
 return W(u8(n >> 8), u8(n)) }
fn ow(n: u16) -> Option<W> { if n < 100 { return None }
 return Some(W(u8(n), 9)) }
fn uw(o: Option<W>) -> u16 { match o { Some(w) => { let W(h, l) = w
  return u16(h) * 3 + u16(l) }, None => return 8 } }
fn small(o: Option<u8>) -> u16 { match o { Some(v) => return u16(v), None => return 300 } }
";
struct R(u64);
impl R {
    fn n(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 20) % n
    }
}
#[derive(Clone, Copy, PartialEq, Debug)]
struct P(u16, u8, u16);
struct M {
    log: u16,
    v: P,
    gp: P,
    x: u16,
}
impl M {
    fn log(&mut self, n: u16) {
        self.log = self.log.wrapping_mul(31).wrapping_add(n)
    }
}
/// Text and value at once.
fn num(r: &mut R, m: &mut M, d: u32) -> (String, u16) {
    if d == 0 {
        return match r.n(4) {
            0 => ("x".into(), m.x),
            1 => ("v.a".into(), m.v.0),
            2 => ("gp.c".into(), m.gp.2),
            _ => {
                let k = r.n(500) as u16;
                (k.to_string(), k)
            }
        };
    }
    let d = d - 1;
    match r.n(13) {
        10 => {
            let (a, x) = num(r, m, d);
            m.log(3);
            let (b, y) = num(r, m, d);
            m.log(x & 255);
            (format!("wide(mw({a}), N({b}))"), x.wrapping_add(256).wrapping_add(y))
        }
        11 => {
            let (a, x) = num(r, m, d);
            let (b, y) = num(r, m, d);
            if r.n(2) == 0 {
                m.log(y & 255);
                (format!("wide(W(u8({a}), u8({b})), N(x))"), ((x & 255) << 8).wrapping_add(256).wrapping_add(y & 255).wrapping_add(m.x))
            } else {
                m.log(3);
                (format!("({a} + u16(mw({b}).h))"), x.wrapping_add(y >> 8))
            }
        }
        12 => {
            let (a, x) = num(r, m, d);
            (format!("uw(ow({a}))"), if x < 100 { 8 } else { (x & 255) * 3 + 9 })
        }
        0 => {
            let (s, v) = num(r, m, d);
            m.log(v);
            (format!("note({s})"), v)
        }
        1 | 2 => {
            let (s, p) = st(r, m, d);
            m.log(p.2);
            (format!("sum({s})"), p.0.wrapping_add(1).wrapping_add(p.1 as u16))
        }
        3 | 4 => {
            let (a, p) = st(r, m, d);
            let (b, q) = num(r, m, d);
            let (c, t) = st(r, m, d);
            m.log(q);
            (format!("two({a}, {b}, {c})"), p.0.wrapping_mul(3).wrapping_add(q).wrapping_add(t.2))
        }
        5 => {
            let (a, p) = st(r, m, d);
            let (b, n) = num(r, m, d);
            m.log(n);
            (format!("deep(Q({a}, {b}))"), p.0.wrapping_sub(n))
        }
        6 => {
            let (a, n) = num(r, m, d);
            m.log(5);
            let (b, k) = num(r, m, d);
            m.log(k);
            (format!("or(opt({a}), {b})"), if n & 1 == 0 { k } else { n })
        }
        7 => {
            let (a, n) = num(r, m, d);
            (format!("small(Some(u8({a})))"), n & 255)
        }
        _ => {
            let (a, x) = num(r, m, d);
            let (b, y) = num(r, m, d);
            if r.n(2) == 0 { (format!("({a} + {b})"), x.wrapping_add(y)) } else { (format!("({a} ^ {b})"), x ^ y) }
        }
    }
}
fn st(r: &mut R, m: &mut M, d: u32) -> (String, P) {
    match r.n(5) {
        0 => ("v".into(), m.v),
        1 => ("gp".into(), m.gp),
        2 | 3 if d > 0 => {
            let (a, x) = num(r, m, d - 1);
            let (b, y) = num(r, m, d - 1);
            m.log(7);
            (format!("mk({a}, {b})"), P(x, y as u8, x ^ y))
        }
        _ => {
            let k = d.saturating_sub(1);
            let (a, x) = num(r, m, k);
            let (b, y) = num(r, m, k);
            let (c, z) = num(r, m, k);
            (format!("P({a}, u8({b}), {c})"), P(x, y as u8, z))
        }
    }
}
/// A condition; the right side of && and || is evaluated only when it counts.
fn cond(r: &mut R, m: &mut M, d: u32) -> (String, bool) {
    if d == 0 || r.n(3) == 0 {
        let (a, x) = num(r, m, 2);
        let k = r.n(300) as u16;
        return (format!("{a} > {k}"), x > k);
    }
    let and = r.n(2) == 0;
    let (a, x) = cond(r, m, d - 1);
    let log = m.log;
    let (b, y) = cond(r, m, d - 1);
    if x != and {
        m.log = log
    }
    (format!("({a} {} {b})", if and { "&&" } else { "||" }), if and { x && y } else { x || y })
}
fn program(seed: u64) -> (String, u16) {
    let mut r = R(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    let mut m = M { log: 1, v: P(11, 22, 33), gp: P(44, 55, 66), x: 77 };
    let mut arr = [P(0, 0, 0); 4];
    let mut s = format!("{PRE}fn at(i: u16) -> u16 {{ log = log * 31 + i\n return i }}\nfn f() -> u16 {{\n log = 1\n var x = 77\n var v = P(11, 22, 33)\n gp = P(44, 55, 66)\n for p in &mut arr {{ p.* = P(0, 0, 0) }}\n");
    for _ in 0..6 {
        match r.n(7) {
            0 | 1 => {
                let (a, v) = num(&mut r, &mut m, 3);
                m.x = v;
                s += &format!(" x = {a}\n")
            }
            2 => {
                let (a, v) = st(&mut r, &mut m, 3);
                m.v = v;
                s += &format!(" v = {a}\n")
            }
            3 => {
                let (a, v) = st(&mut r, &mut m, 3);
                m.gp = v;
                s += &format!(" gp = {a}\n")
            }
            4 => {
                let (a, v) = st(&mut r, &mut m, 2);
                let i = r.n(4) as u16;
                m.log(i);
                arr[i as usize] = v;
                s += &format!(" arr[at({i})] = {a}\n")
            }
            5 => {
                let (a, c) = cond(&mut r, &mut m, 2);
                if c {
                    m.x = m.x.wrapping_add(1000)
                }
                s += &format!(" if {a} {{ x += 1000 }}\n")
            }
            _ => {
                // A condition with a struct copied on every turn.
                let n = 1 + r.n(4) as u16;
                m.v.0 = n;
                for k in (0..=n).rev() {
                    m.v.0 = k;
                    m.log(k);
                    m.log(m.v.2);
                    if k > 0 {
                        m.x ^= k
                    }
                }
                s += &format!(" v.a = {n}\n while note(v.a) + sum(P(0, 0, v.c)) != 1 {{ x ^= v.a\n v.a -= 1 }}\n")
            }
        }
    }
    let mut h = m.log ^ m.x;
    for p in [m.v, m.gp].iter().chain(&arr) {
        h = h.wrapping_mul(31).wrapping_add(p.0).wrapping_mul(31).wrapping_add(p.1 as u16).wrapping_mul(31).wrapping_add(p.2)
    }
    s += " var h = log ^ x\n h = ((h * 31 + v.a) * 31 + u16(v.b)) * 31 + v.c\n h = ((h * 31 + gp.a) * 31 + u16(gp.b)) * 31 + gp.c\n for p in &arr { h = ((h * 31 + p.a) * 31 + u16(p.b)) * 31 + p.c }\n return h\n}\n";
    (s, h)
}
#[test]
fn calls_with_values_in_memory() {
    let get = |k: &str, d: u64| std::env::var(k).ok().and_then(|v| v.parse().ok()).unwrap_or(d);
    let (from, count) = (get("KU_SEED", 1), get("KU_ORDER", 100));
    let n = std::thread::available_parallelism().map_or(2, |n| n.get() as u64);
    let one = |seed: u64| {
        let (src, want) = program(seed);
        if let Ok(d) = std::env::var("KU_DUMP") { std::fs::write(format!("{d}/{seed}.ku"), format!("{src}\nvar out: u16\nfn main() {{ out = f() }}\n")).unwrap() }
        for o in [Options { effort: 10_000, ..Options::default() }, Options { search: false, ..Options::default() }, Options { inline: Inline::Off, effort: 10_000, ..Options::default() }, Options { inline: Inline::All, effort: 10_000, ..Options::default() }, Options { inline: Inline::Small, size: 30.0, effort: 10_000, ..Options::default() }] {
            let i = ku::compile(&src, &o).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{src}"));
            let got = ku::run::call(&i, &mut ku::run::load(&i), "f", &[]).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{src}")).ret;
            assert_eq!(got, want, "seed {seed}, search {}\n{}", o.search, &src[PRE.len()..]);
        }
    };
    std::thread::scope(|s| {
        for k in 0..n {
            let one = &one;
            s.spawn(move || (from + k..from + count).step_by(n as usize).for_each(one));
        }
    })
}
