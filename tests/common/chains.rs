//! Chains and what they give; the ones in Rust are worked out by its own iterators.
pub const PRE: &str = "
struct P { a: u16, b: u8 }
var g: [6]u8 = [1, 2, 3, 4, 5, 6]
var w: [4]u16 = [10, 20, 30, 40]
var l: [..5]u8 = [7, 8, 9]
let words: [3][]u8 = [\"if\", \"else\", \"while\"]
var log: u16
struct Count { at: u16, end: u16 } next next
fn next(c: &mut Count) -> Option<u16> { if c.at == c.end { return None }
 c.at += 1
 return Some(c.at) }
fn note(x: u16) -> u16 { log = log * 10 + x
 return x }
fn dbl(x: u16) -> u16 { return x + x }
fn wide(s: []u8) -> u16 { return s.map(|x| u16(x) * 2).sum() }
fn from(n: u16) -> u16 { return (n..n + 3).sum() }
";
pub fn cases() -> Vec<(&'static str, u16)> {
    let g = [1u8, 2, 3, 4, 5, 6];
    let w = [10u16, 20, 30, 40];
    let l = [7u8, 8, 9];
    let dig = |i: &mut dyn Iterator<Item = u16>| i.fold(0u16, |n, x| n.wrapping_mul(10).wrapping_add(x));
    vec![
        ("var n = 0\n for x in g.map(|x| u16(x) * 3).filter(|x| x & 1 == 0) { n = n * 10 + x }\n return n", dig(&mut g.iter().map(|x| *x as u16 * 3).filter(|x| x & 1 == 0))),
        ("return g.sum() * 100 + w.sum() + l.sum()", 2100 + 100 + 24),
        ("return wide(&g) + wide(g[2..4]) + wide(&l)", 42 + 14 + 48),
        ("return g.filter(|x| x > 2).count() * 10 + w.count()", 44),
        ("return g.map(|x| u16(x)).fold(5, |a, x| a * 2 + x)", g.iter().fold(5u16, |a, x| a * 2 + *x as u16)),
        ("var n = 0\n if g.any(|x| x == 4) { n += 1 }\n if g.any(|x| x == 9) { n += 2 }\n if g.all(|x| x < 7) { n += 4 }\n if g.all(|x| x != 6) { n += 8 }\n return n", 5),
        // Ranges.
        ("var n = 0\n for i in (0..5).rev() { n = n * 10 + i }\n return n", dig(&mut (0..5).rev())),
        ("var n = 0\n for i in (1..10).step_by(3) { n = n * 10 + i }\n return n", dig(&mut (1..10).step_by(3))),
        ("var n = 0\n for i in (1..11).step_by(3) { n = n * 10 + i }\n return n", dig(&mut (1..11).step_by(3))),
        ("var n = 0\n for i in (0..8).rev().step_by(3) { n = n * 10 + i }\n return n", dig(&mut (0..8).rev().step_by(3))),
        ("var n = 0\n let a = note(3)\n for i in (a..note(7)) { n = n * 10 + i }\n return n", 3456),
        ("var n = 0\n let a = note(3)\n for i in (a..note(7)).rev() { n = n * 10 + i }\n return n", 6543),
        ("var n = 0\n let a = note(3)\n for i in (a..note(9)).step_by(2) { n = n * 10 + i }\n return n", 357),
        ("var n = 0\n let a = note(3)\n for i in (a..note(9)).rev().step_by(2) { n = n * 10 + i }\n return n", 864),
        ("let a = note(5)\n return (a..3).sum() + (a..3).rev().count() + (a..3).step_by(2).count()", 0),
        ("var n: u16 = 0\n for i in (0..256).step_by(64) { let b: u16 = i\n n += b }\n return n", 384),
        ("var n: u16 = 0\n for i in (u8(250)..255).rev() { n += u16(i) }\n return n", 250 + 251 + 252 + 253 + 254),
        ("var n: u16 = 0\n for i in (u8(1)..255).step_by(2) { n += 1 }\n return n", 127),
        ("var n: i16 = 0\n for i in (i8(-3)..i8(4)).rev() { n = n * 2 + i16(i) }\n return u16(n + 1000)", ((-3i16..4).rev().fold(0i16, |n, i| n * 2 + i) + 1000) as u16),
        ("return (0..100).filter(|i| i % 7 == 0).map(|i| i * i).sum()", (0..100u16).filter(|i| i % 7 == 0).map(|i| i.wrapping_mul(i)).fold(0, |a, b| a.wrapping_add(b))),
        // Arrays and slices, backwards and in steps.
        ("var n = 0\n for x in g.rev() { n = n * 10 + u16(x) }\n return n", (654321u32 % 65536) as u16),
        ("return g[1..5].rev().fold(0, |n, x| n * 10 + u16(x))", 5432),
        ("return g.step_by(2).fold(0, |n, x| n * 10 + u16(x))", 135),
        ("return g[..5].step_by(3).fold(0, |n, x| n * 10 + u16(x))", 14),
        ("return g.rev().step_by(4).fold(0, |n, x| n * 10 + u16(x))", 62),
        ("return w.rev().map(|x| x / 10).fold(0, |n, x| n * 10 + x)", 4321),
        ("let s = g[3..3]\n return s.rev().count() + s.sum() + s.step_by(2).count()", 0),
        ("return l.rev().fold(0, |n, x| n * 10 + u16(x))", dig(&mut l.iter().rev().map(|x| *x as u16))),
        // Two at a time.
        ("var n = 0\n for (i, x) in g.enumerate() { n += i * u16(x) }\n return n", g.iter().enumerate().map(|(i, x)| i as u16 * *x as u16).sum()),
        ("var n = 0\n for (i, x) in g.rev().enumerate() { n += i * u16(x) }\n return n", g.iter().rev().enumerate().map(|(i, x)| i as u16 * *x as u16).sum()),
        ("var n = 0\n for (a, b) in g.zip(w) { n += u16(a) * b }\n return n", g.iter().zip(w).map(|(a, b)| *a as u16 * b).sum()),
        ("return w.zip(g).map(|(a, b)| a * u16(b)).sum()", 300),
        ("return w.zip(g.rev()).map(|(a, b)| a * u16(b)).sum()", w.iter().zip(g.iter().rev()).map(|(a, b)| a * *b as u16).sum()),
        ("return g.zip((10..100).step_by(5)).map(|(a, b)| u16(a) * b).sum()", g.iter().zip((10..100).step_by(5)).map(|(a, b)| *a as u16 * b).sum()),
        ("return (1..4).zip(w.rev()).map(|(a, b)| a * b).sum()", 40 + 60 + 60),
        ("return (1..9).zip((5..7)).map(|(a, b)| a * b).sum()", 5 + 12),
        ("return (0..9).step_by(2).zip((5..99).rev()).map(|(a, b)| a * b).sum()", (0..9u16).step_by(2).zip((5..99).rev()).map(|(a, b)| a * b).sum()),
        ("var n = 0\n for (i, (a, b)) in g.zip(w).enumerate() { n += i * (u16(a) + b) }\n return n", g.iter().zip(w).enumerate().map(|(i, (a, b))| i as u16 * (*a as u16 + b)).sum()),
        ("return g.enumerate().zip(l[1..]).map(|((i, a), b)| i * u16(a) + u16(b)).sum()", 0 + 8 + 2 + 9),
        ("return g.filter(|x| x & 1 == 0).enumerate().map(|(i, x)| i * u16(x)).sum()", 0 + 4 + 12),
        ("return g.filter(|x| x & 1 == 0).zip(w).map(|(x, y)| u16(x) * y).sum()", 20 + 80 + 180),
        ("return g.filter(|x| x & 1 == 0).zip(w[1..].rev()).map(|(x, y)| u16(x) * y).sum()", 80 + 120 + 120),
        ("return g.map(|x| x + 1).zip((0..2)).map(|(x, y)| u16(x) + y).sum()", 2 + 4),
        ("return g.enumerate().map(|p| p.0 * u16(p.1)).sum()", 70),
        // A struct with next.
        ("return Count(2, 6).map(|x| x * 2).sum()", 36),
        ("var c = Count(2, 9)\n let n = c.filter(|x| x > 4).any(|x| x == 6)\n return c.fold(u16(n), |a, x| a * 10 + x)", 1789),
        ("return Count(0, 9).enumerate().zip(g).map(|((i, x), y)| i * x + u16(y)).sum()", (0..6u16).map(|i| i * (i + 1) + i + 1).sum()),
        ("return w.zip(Count(1, 4)).map(|(x, y)| x * y).sum()", 20 + 60 + 120),
        ("return Count(0, 9).zip(w).map(|(x, y)| x * y).sum()", 300),
        ("var n = 0\n for (i, x) in Count(5, 9).enumerate() { if x == 7 { continue }\n n = n * 10 + i + x }\n return n", 6 * 100 + 10 * 10 + 12),
        // Bodies that do more.
        ("var n = 0\n for x in g.map(|x| { let y = u16(x) * 2\n n += 1\n return y + 1 }) { n += x }\n return n", 48 + 6),
        ("var n = 0\n for (i, x) in g.enumerate() { if i == 1 { continue }\n if x == 5 { break }\n n = n * 10 + u16(x) }\n return n", 134),
        ("for i in (0..9).rev() { if i == 4 { return i } }\n return 0", 4),
        ("let x: u16 = 100\n return g.map(|x| u16(x) + 1).filter(|y| y > 3).map(|y| x + y).sum()", 4 * 100 + 4 + 5 + 6 + 7),
        ("return w.map(dbl).map(dbl).sum()", 400),
        ("var n = 0\n for i in (0..3) { n += g[i..].zip(w).map(|(a, b)| u16(a) * b).sum() }\n return n", 300 + 400 + 500),
        ("return words.map(|s| s.len).fold(0, |n, x| n * 10 + x)", 245),
        ("return words.map(|s| s.map(|c| u16(c - 'a')).sum()).fold(0, |n, x| n * 3 + x)", [&b"if"[..], b"else", b"while"].iter().map(|s| s.iter().map(|c| (c - b'a') as u16).sum::<u16>()).fold(0, |n, x| n * 3 + x)),
        ("return \"abc\".map(|c| u16(c)).sum()", 294),
        ("var n = note(1)\n n += g.map(|x| note(u16(x))).filter(|x| x > 4).count() + note(2)\n return n * 1000 + log % 1000", (5 * 1000 + 11234562u32 % 65536 % 1000) as u16),
        ("while g.any(|x| x == 3) { g[2] = 9 }\n return g.sum()", 27),
        ("return from(4) + from(10)", 15 + 33),
        ("return u16((1..5).map(|x| u32(x) * 20000).sum() / 100)", 2000),
        ("var a: [3]i8\n a[0] = -100\n a[1] = -100\n a[2] = 50\n return u16(a.sum() + 1000)", 850),
    ]
}
/// The body of a function, and a part of what is said.
pub const WRONG: &[(&str, &str)] = &[
    ("let c = g.map(|x| x + 1)", "no value of its own"),
    ("let c = (0..4)", "at the start of a chain"),
    ("for i in g.filter(|x| x > 1).rev() { }", "belongs right behind"),
    ("for i in g.map(|x| { if x > 1 { return 1 }\n return 2 }) { }", "only at its end"),
    ("for i in g.map(|x| { log = 1 }) { }", "ends with its value"),
    ("for i in g.map(|x, y| x) { }", "gives its closure 1 value, this one names 2"),
    ("for i in g.filter(|x| x + 1) { }", "must give a bool"),
    ("for (i, x) in g.map(|x| x + 1) { }", "0"),
    ("let n = g.enumerate().sum()", "pick one with map"),
    ("for i in (0..9).step_by(0) { }", "1 to 255"),
    ("for i in (0..9).step_by(note(1)) { }", "a constant"),
    ("for x in g.map(|x| x) { x += 1 }", "does not change"),
    ("let n = log.sum()", "sum"),
];
// ---- random chains ----
struct Rng(u64);
impl Rng {
    fn n(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 20) % n
    }
}
struct M { r: Rng, a: u16, g: [u8; 6], w: [u16; 4] }
impl M {
    /// Something to go over: its text, its values, and whether these are bytes.
    fn source(&mut self, last: bool) -> (String, Vec<u16>, bool) {
        let (mut s, mut v, byte) = match self.r.n(8) {
            0 => { let (a, b) = (self.r.n(5) as u16, self.r.n(12) as u16); (format!("({a}..{b})"), (a..b).collect(), false) }
            1 => { let (k, b) = (self.r.n(4) as u16, self.r.n(12) as u16); (format!("(a + {k}..{b})"), (self.a.wrapping_add(k)..b).collect(), false) }
            2 => { let b = self.r.n(9) as u16; (format!("({b}..a)"), (b..self.a.min(40)).collect(), false) }
            3 => ("w".into(), self.w.to_vec(), false),
            4 => { let i = self.r.n(5) as usize; (format!("w[{i}..]"), self.w[i..].to_vec(), false) }
            5 => ("g".into(), self.g.iter().map(|x| *x as u16).collect(), true),
            6 => { let (i, j) = (self.r.n(4) as usize, self.r.n(4) as usize); (format!("g[{i}..{}]", i.max(j) + 2), self.g[i..i.max(j) + 2].iter().map(|x| *x as u16).collect(), true) }
            _ => if last { let n = self.r.n(6) as u16; (format!("Count(1, {})", n + 1), (2..n + 2).collect(), false) } else { ("w".into(), self.w.to_vec(), false) },
        };
        if s.starts_with("Count") {
            return (s, v, byte);
        }
        if self.r.n(3) == 0 { s += ".rev()"; v.reverse() }
        if self.r.n(3) == 0 { let k = 1 + self.r.n(4) as usize; s += &format!(".step_by({k})"); v = v.into_iter().step_by(k).collect() }
        (s, v, byte)
    }
    fn chain(&mut self) -> (String, u16) {
        let (mut s, mut v, mut byte) = self.source(true);
        let wide = |b: bool, x: &str| if b { format!("u16({x})") } else { x.into() };
        for _ in 0..self.r.n(4) {
            let (k, a) = (self.r.n(9) as u16, self.a);
            match self.r.n(6) {
                0 => { s += &format!(".map(|x| {} * {k} + a)", wide(byte, "x")); v.iter_mut().for_each(|x| *x = x.wrapping_mul(k).wrapping_add(a)); byte = false }
                1 => { s += &format!(".filter(|y| y & 3 != {})", k & 3); v.retain(|x| x & 3 != k & 3) }
                2 => { s += &format!(".enumerate().map(|(i, x)| i * {k} + {})", wide(byte, "x")); v = v.iter().enumerate().map(|(i, x)| (i as u16).wrapping_mul(k).wrapping_add(*x)).collect(); byte = false }
                3 => {
                    let (t, u, b) = self.source(false);
                    s += &format!(".zip({t}).map(|(x, y)| {} ^ {})", wide(byte, "x"), wide(b, "y"));
                    v = v.iter().zip(&u).map(|(x, y)| x ^ y).collect();
                    byte = false
                }
                4 => { s += &format!(".map(|x| {{ let y = {} + {k}\n if y > 20 {{ hits += 1 }}\n return y }})", wide(byte, "x")); v.iter_mut().for_each(|x| *x = x.wrapping_add(k)); byte = false }
                _ => { s += &format!(".filter(|x| {{ let y = {} + {k}\n return y & 1 == 0 || x > 30 }})", wide(byte, "x")); v.retain(|x| x.wrapping_add(k) & 1 == 0 || *x > 30) }
            }
        }
        let k = self.r.n(30) as u16;
        match self.r.n(6) {
            0 => (s + ".sum()", v.iter().fold(0, |a: u16, b| a.wrapping_add(*b))),
            1 => (s + ".count()", v.len() as u16),
            2 => (format!("u16({s}.any(|x| x == {k}))"), v.contains(&k) as u16),
            3 => (format!("u16({s}.all(|x| x > {k}))"), v.iter().all(|x| *x > k) as u16),
            _ => (format!("{s}.fold({k}, |n, x| n * 3 + {})", wide(byte, "x")), v.iter().fold(k, |n, x| n.wrapping_mul(3).wrapping_add(*x))),
        }
    }
}
/// A program with a function f, and what that returns.
pub fn program(seed: u64) -> (String, u16) {
    let mut r = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    for _ in 0..5 { r.n(2); }
    let mut m = M { r, a: 3, g: [1, 2, 3, 4, 5, 6], w: [10, 20, 30, 40] };
    let (mut b, mut h) = (String::new(), 7u16);
    for _ in 0..5 {
        match m.r.n(4) {
            0 => { m.a = m.r.n(40) as u16; b += &format!(" a = {}\n", m.a) }
            1 => { let i = m.r.n(6) as usize; let v = m.r.n(256) as u8; m.g[i] = v; b += &format!(" g[{i}] = {v}\n") }
            _ => {
                let (mut c, x) = m.chain();
                // The count of `hits` may stop early with any and all, so it is not looked at then.
                if m.r.n(3) == 0 && !c.contains("hits") {
                    c = format!("n = {c}")
                } else {
                    c = format!("n = {c}\n hits = 0")
                }
                h = h.wrapping_mul(31).wrapping_add(x);
                b += &format!(" {c}\n h = h * 31 + n\n")
            }
        }
    }
    (format!("{PRE}fn f() -> u16 {{ var a: u16 = 3\n var n: u16 = 0\n var h: u16 = 7\n var hits = 0\n{b} return h }}"), h)
}
