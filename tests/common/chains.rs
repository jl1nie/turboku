//! Chains and what they give; the ones in Rust are worked out by its own iterators.
const PRE: &str = "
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
fn add(x: u16, y: u16) -> u16 { return x + y }
fn wide(s: []u8) -> u16 { return s.map(|x| u16(x) * 2).sum() }
fn from(n: u16) -> u16 { return (n..n + 3).sum() }
var ps: [4]P = [P(1, 2), P(3, 4), P(5, 6), P(7, 8)]
var pl: [..5]P
fn place(x: Option<usize>) -> u16 { if let Some(y) = x { return u16(y) }
 return 999 }
fn near(x: Option<u16>) -> u16 { if let Some(y) = x { return y }
 return 999 }
fn even(p: *P) -> bool { return true }
";
/// Only a file that begins with `unsafe` can make nodes this way.
const NODES: &str = "struct N { v: u16, next: Option<Shared<N>> } new room
var rooms: [2000]u8
var top: usize
fn room(n: usize) -> *u8 { top += n
 return &rooms[top - n] }
fn nodes(n: u16) -> Option<Shared<N>> { var l: Option<Shared<N>> = None
 for i in (0..n).rev() { l = Some(new N(i + 1, l)) }
 return l }
";
/// `body` and what it needs, with `uses` in front.
pub fn with(uses: &str, body: &str) -> String {
    let (first, nodes) = if body.contains("nodes(") { ("unsafe\n", NODES) } else { ("", "") };
    format!("{first}{uses}{PRE}{nodes}{body}")
}
pub fn cases() -> Vec<(&'static str, u16)> {
    let g = [1u8, 2, 3, 4, 5, 6];
    let w = [10u16, 20, 30, 40];
    let l = [7u8, 8, 9];
    let dig = |i: &mut dyn Iterator<Item = u16>| i.fold(0u16, |n, x| n.wrapping_mul(10).wrapping_add(x));
    vec![
        ("var n = 0\n for x in g.map(|x| u16(x) * 3).filter(|x| x & 1 == 0) { n = n * 10 + x }\n return n", dig(&mut g.iter().map(|x| *x as u16 * 3).filter(|x| x & 1 == 0))),
        ("return g.sum() * 100 + w.sum() + l.sum()", 2100 + 100 + 24),
        ("return wide(&g) + wide(g[2..4]) + wide(&l)", 42 + 14 + 48),
        ("return u16(g.filter(|x| x > 2).count() * 10 + w.count())", 44),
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
        ("let a = note(5)\n return (a..3).sum() + u16((a..3).rev().count() + (a..3).step_by(2).count())", 0),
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
        ("let s = g[3..3]\n return u16(s.rev().count()) + s.sum() + u16(s.step_by(2).count())", 0),
        ("return l.rev().fold(0, |n, x| n * 10 + u16(x))", dig(&mut l.iter().rev().map(|x| *x as u16))),
        // Two at a time.
        ("var n = 0\n for (i, x) in g.enumerate() { n += u16(i) * u16(x) }\n return n", g.iter().enumerate().map(|(i, x)| i as u16 * *x as u16).sum()),
        ("var n = 0\n for (i, x) in g.rev().enumerate() { n += u16(i) * u16(x) }\n return n", g.iter().rev().enumerate().map(|(i, x)| i as u16 * *x as u16).sum()),
        ("var n = 0\n for (a, b) in g.zip(w) { n += u16(a) * b }\n return n", g.iter().zip(w).map(|(a, b)| *a as u16 * b).sum()),
        ("return w.zip(g).map(|(a, b)| a * u16(b)).sum()", 300),
        ("return w.zip(g.rev()).map(|(a, b)| a * u16(b)).sum()", w.iter().zip(g.iter().rev()).map(|(a, b)| a * *b as u16).sum()),
        ("return g.zip((10..100).step_by(5)).map(|(a, b)| u16(a) * b).sum()", g.iter().zip((10..100).step_by(5)).map(|(a, b)| *a as u16 * b).sum()),
        ("return (1..4).zip(w.rev()).map(|(a, b)| a * b).sum()", 40 + 60 + 60),
        ("return (1..9).zip((5..7)).map(|(a, b)| a * b).sum()", 5 + 12),
        ("return (0..9).step_by(2).zip((5..99).rev()).map(|(a, b)| a * b).sum()", (0..9u16).step_by(2).zip((5..99).rev()).map(|(a, b)| a * b).sum()),
        ("var n = 0\n for (i, (a, b)) in g.zip(w).enumerate() { n += u16(i) * (u16(a) + b) }\n return n", g.iter().zip(w).enumerate().map(|(i, (a, b))| i as u16 * (*a as u16 + b)).sum()),
        ("return g.enumerate().zip(l[1..]).map(|((i, a), b)| u16(i) * u16(a) + u16(b)).sum()", 0 + 8 + 2 + 9),
        ("return g.filter(|x| x & 1 == 0).enumerate().map(|(i, x)| u16(i) * u16(x)).sum()", 0 + 4 + 12),
        ("return g.filter(|x| x & 1 == 0).zip(w).map(|(x, y)| u16(x) * y).sum()", 20 + 80 + 180),
        ("return g.filter(|x| x & 1 == 0).zip(w[1..].rev()).map(|(x, y)| u16(x) * y).sum()", 80 + 120 + 120),
        ("return g.map(|x| x + 1).zip((0..2)).map(|(x, y)| u16(x) + y).sum()", 2 + 4),
        ("return g.enumerate().map(|p| u16(p.0) * u16(p.1)).sum()", 70),
        // A struct with next.
        ("return Count(2, 6).map(|x| x * 2).sum()", 36),
        ("var c = Count(2, 9)\n let n = c.filter(|x| x > 4).any(|x| x == 6)\n return c.fold(u16(n), |a, x| a * 10 + x)", 1789),
        ("return Count(0, 9).enumerate().zip(g).map(|((i, x), y)| u16(i) * x + u16(y)).sum()", (0..6u16).map(|i| i * (i + 1) + i + 1).sum()),
        ("return w.zip(Count(1, 4)).map(|(x, y)| x * y).sum()", 20 + 60 + 120),
        ("return Count(0, 9).zip(w).map(|(x, y)| x * y).sum()", 300),
        ("var n = 0\n for (i, x) in Count(5, 9).enumerate() { if x == 7 { continue }\n n = n * 10 + u16(i) + x }\n return n", 6 * 100 + 10 * 10 + 12),
        // Bodies that do more.
        ("var n = 0\n for x in g.map(|x| { let y = u16(x) * 2\n n += 1\n return y + 1 }) { n += x }\n return n", 48 + 6),
        ("var n = 0\n for (i, x) in g.enumerate() { if i == 1 { continue }\n if x == 5 { break }\n n = n * 10 + u16(x) }\n return n", 134),
        ("for i in (0..9).rev() { if i == 4 { return i } }\n return 0", 4),
        ("let x: u16 = 100\n return g.map(|x| u16(x) + 1).filter(|y| y > 3).map(|y| x + y).sum()", 4 * 100 + 4 + 5 + 6 + 7),
        ("return w.map(dbl).map(dbl).sum()", 400),
        ("let f = dbl\n return w.map(f).map(dbl).fold(1, add)", 401),
        ("var n = 0\n for i in (0..3) { n += g[i..].zip(w).map(|(a, b)| u16(a) * b).sum() }\n return n", 300 + 400 + 500),
        ("return words.map(|s| u16(s.len)).fold(0, |n, x| n * 10 + x)", 245),
        ("return words.map(|s| s.map(|c| u16(c - 'a')).sum()).fold(0, |n, x| n * 3 + x)", [&b"if"[..], b"else", b"while"].iter().map(|s| s.iter().map(|c| (c - b'a') as u16).sum::<u16>()).fold(0, |n, x| n * 3 + x)),
        ("return \"abc\".map(|c| u16(c)).sum()", 294),
        ("var n = note(1)\n n += u16(g.map(|x| note(u16(x))).filter(|x| x > 4).count()) + note(2)\n return n * 1000 + log % 1000", (5 * 1000 + 11234562u32 % 65536 % 1000) as u16),
        ("while g.any(|x| x == 3) { g[2] = 9 }\n return g.sum()", 27),
        ("return from(4) + from(10)", 15 + 33),
        ("return u16((1..5).map(|x| u32(x) * 20000).sum() / 100)", 2000),
        // Along links.
        ("return nodes(4).follow(|n| n.next).map(|n| n.v).fold(0, |a, v| a * 10 + v)", 1234),
        ("return u16(nodes(0).follow(|n| n.next).count() * 10 + nodes(3).follow(|n| n.next).count())", 3),
        ("let l = nodes(5)\n var n = 0\n for x in l.follow(|x| x.next) { if x.v == 2 { continue }\n if x.v == 5 { break }\n n = n * 10 + x.v }\n return n * 10 + u16(l.follow(|n| n.next).count())", 1345),
        ("let l = nodes(4)\n for x in l.follow(|x| x.next) { if x.v == 2 { x.next = None } }\n return l.follow(|x| x.next).map(|x| x.v).sum()", 3),
        ("let l = nodes(2)\n for x in l.follow(|x| x.next) { if x.v < 5 && x.next == None { x.next = Some(new N(x.v + 1, None)) } }\n return l.follow(|x| x.next).map(|x| x.v).fold(0, |a, v| a * 10 + v)", 12345),
        ("return Some(1).follow(|x| { var y: Option<u16> = None\n if x < 100 { y = Some(x * 3) }\n return y }).sum()", 1 + 3 + 9 + 27 + 81 + 243),
        ("let by = 2\n return nodes(6).follow(|n| { var m = n.next\n for i in 1..by { if let Some(x) = m { m = x.next } }\n return m }).map(|n| n.v).fold(0, |a, v| a * 10 + v)", 135),
        ("return nodes(3).follow(|n| n.next).enumerate().map(|(i, n)| u16(i) * n.v).sum()", 2 + 6),
        ("return nodes(9).follow(|n| n.next).zip(w).map(|(n, x)| n.v * x).sum()", 300),
        ("return w.zip(nodes(3).follow(|n| n.next)).map(|(x, n)| n.v * x).sum()", 140),
        ("return (0..9).zip(nodes(3).follow(|n| n.next)).map(|(x, n)| n.v * x).sum()", 8),
        ("return w.enumerate().zip(nodes(3).follow(|n| n.next)).map(|((i, x), n)| n.v * x + u16(i)).sum()", 143),
        ("return nodes(4).follow(|n| n.next).zip(nodes(3).follow(|n| n.next)).map(|(a, b)| a.v * b.v).sum()", 14),
        ("return g.filter(|x| x & 1 == 0).zip(nodes(3).follow(|n| n.next)).map(|(x, n)| u16(x) * n.v).sum()", 2 + 8 + 18),
        ("return g.filter(|x| x & 1 == 0).zip(nodes(3).follow(|n| n.next)).filter(|(x, n)| n.v != 2).map(|(x, n)| u16(x) * n.v).sum()", 2 + 18),
        ("var n = 0\n for (x, m) in w.zip(nodes(3).follow(|n| n.next)) { if m.v == 2 { continue }\n n = n * 10 + m.v + x / 10 }\n return n", 26),
        ("var n = 0\n for i in (1..4) { n = n * 10 + u16(nodes(i).follow(|n| n.next).filter(|n| u16(nodes(n.v).follow(|n| n.next).count()) == i).count()) }\n return n", 111),
        // find and position.
        ("if let Some(x) = g.find(|x| x > 3) { return u16(x) }\n return 99", 4),
        ("if let Some(x) = g.find(|x| x > 30) { return u16(x) }\n return 99", 99),
        ("if let Some(x) = w.rev().map(|x| x + 1).find(|x| x < 35) { return x }\n return 99", 31),
        ("if let Some(p) = w.enumerate().find(|(i, x)| x > 15) { return u16(p.0) * 100 + p.1 }\n return 99", 120),
        ("if let Some(n) = nodes(5).follow(|n| n.next).find(|n| n.v * n.v > 10) { return n.v }\n return 99", 4),
        ("if let Some(i) = w.position(|x| x == 30) { return u16(i) }\n return 99", 2),
        ("if let Some(i) = g.filter(|x| x & 1 == 0).position(|x| x == 6) { return u16(i) }\n return 99", 2),
        ("if let Some(i) = w.position(|x| x == 31) { return u16(i) }\n return 99", 99),
        ("if let Some(i) = (5..5).position(|x| true) { return u16(i) }\n if let Some(i) = (5..5).find(|x| true) { return i }\n return 99", 99),
        ("if let Some(i) = words.position(|s| s.len == 5) { return u16(i) }\n return 99", 2),
        ("if nodes(3).follow(|n| n.next).find(|n| n.v > 100) == None { return 5 }\n return 6", 5),
        ("match g.zip(w).position(|(a, b)| u16(a) * b > 85) { Some(i) => return u16(i)\n None => return 99 }", 2),
        // The places themselves.
        ("return (&ps).map(|p| p.a * 10 + u16(p.b)).fold(0, |a, x| a + x)", 12 + 34 + 56 + 78),
        ("for p in (&mut ps).filter(|p| p.b > 4) { p.a += 100 }\n return ps[1].a + ps[3].a", 110),
        ("return (&ps[1..3]).rev().map(|p| p.a).fold(0, |a, x| a * 10 + x)", 53),
        ("return (&ps).enumerate().map(|(i, p)| u16(i) * p.a).sum()", 3 + 10 + 21),
        ("return (&ps).rev().enumerate().map(|(i, p)| u16(i) * p.a).sum()", 5 + 6 + 3),
        ("return (&ps).step_by(2).map(|p| p.a).sum()", 6),
        ("return (&ps).rev().step_by(3).map(|p| p.a).fold(0, |a, x| a * 10 + x)", 71),
        ("return (&ps).zip((&ps[1..])).map(|(p, q)| p.a * q.a).sum()", 3 + 15 + 35),
        ("return g.zip((&ps).rev()).map(|(x, p)| u16(x) * p.a).sum()", 7 + 10 + 9 + 4),
        ("return g.filter(|x| x > 3).zip((&ps)).map(|(x, p)| u16(x) * p.a).sum()", 4 + 15 + 30),
        ("pl.push(P(3, 1))\n pl.push(P(4, 1))\n return (&pl).map(|p| p.a).sum()", 7),
        ("if (&pl).any(|p| true) { return 1 }\n return 2", 2),
        ("for p in (&mut w) { p.* += 1 }\n return w.sum()", 104),
        ("for (i, p) in (&mut w).enumerate() { p.* = u16(i) }\n return w.sum()", 6),
        ("for (x, p) in g.filter(|x| x > 3).zip(&mut ps) { p.a = u16(x) }\n for (p, x) in (&mut ps).rev().zip(g) { p.a += u16(x) }\n return (&ps).map(|p| p.a).fold(0, |a, x| a * 10 + x)", 8888),
        ("let s: []P = ps[1..]\n if let Some(i) = (&s).position(|p| p.a == 5) { return u16(i) }\n return 99", 1),
        ("var q: [3]P\n for i in 0..3 { q[i] = P(i, 0) }\n return (&q).map(|p| p.a).sum()", 3),
        ("return u16((&ps).all(even))", 1),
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
    ("let n = w.follow(|x| x)", "follow goes from an Option"),
    ("for x in nodes(3).map(|n| n.v) { }", "has no field 'map'"),
    ("for x in nodes(3).follow(|n| n.next).rev() { }", "belongs right behind"),
    ("for x in nodes(3).follow(|n| n.v) { }", "expected Option"),
    ("let l = nodes(3).follow(|n| n.next)", "no value of its own"),
    ("for x in w.map(|x| x).follow(|x| x) { }", "follow goes from an Option"),
    ("for x in ps.filter(|p| true) { }", "(&...) in front of a chain"),
    ("if let Some(x) = g.find(|x| x) { }", "must give a bool"),
    ("let p = &ps[1..]", "needs something in memory"),
    ("if let Some(p) = (&ps).find(|p| p.a > 3) { log = p.a }", "only for a file that begins with unsafe"),
    ("let s: []P = ps[1..]\n for p in (&mut s).filter(|p| p.a > 3) { p.a = 1 }", "only a view to read"),
    ("for p in (&ps).filter(|p| p.a > 3) { ps[2].a = 1\n log = p.a }", "used later"),
    ("for (i, p) in (&ps).rev().enumerate() { ps[2].a = 1\n log = p.a }", "used later"),
    ("for (x, p) in g.filter(|x| x > 3).zip((&ps)) { ps[2].a = 1\n log = p.a }", "used later"),
    ("for p in (&pl).map(|p| p) { pl.push(P(1, 2))\n log = p.a }", "used later"),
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
        let (mut s, mut v, byte) = match self.r.n(10) {
            0 => { let (a, b) = (self.r.n(5) as u16, self.r.n(12) as u16); (format!("({a}..{b})"), (a..b).collect(), false) }
            1 => { let (k, b) = (self.r.n(4) as u16, self.r.n(12) as u16); (format!("(a + {k}..{b})"), (self.a.wrapping_add(k)..b).collect(), false) }
            2 => { let b = self.r.n(9) as u16; (format!("({b}..a)"), (b..self.a.min(40)).collect(), false) }
            3 => ("w".into(), self.w.to_vec(), false),
            4 => { let i = self.r.n(5) as usize; (format!("w[{i}..]"), self.w[i..].to_vec(), false) }
            5 => ("g".into(), self.g.iter().map(|x| *x as u16).collect(), true),
            6 => { let (i, j) = (self.r.n(4) as usize, self.r.n(4) as usize); (format!("g[{i}..{}]", i.max(j) + 2), self.g[i..i.max(j) + 2].iter().map(|x| *x as u16).collect(), true) }
            7 => { let n = self.r.n(6) as u16; return (format!("nodes({n}).follow(|n| n.next)"), (1..n + 1).collect(), false) }
            8 => ("(&ps)".into(), vec![1, 3, 5, 7], false),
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
        if s.starts_with("nodes") { s += ".map(|n| n.v)" }
        if s.starts_with("(&ps") { s += ".map(|p| p.a)" }
        let wide = |b: bool, x: &str| if b { format!("u16({x})") } else { x.into() };
        for _ in 0..self.r.n(4) {
            let (k, a) = (self.r.n(9) as u16, self.a);
            match self.r.n(6) {
                0 => { s += &format!(".map(|x| {} * {k} + a)", wide(byte, "x")); v.iter_mut().for_each(|x| *x = x.wrapping_mul(k).wrapping_add(a)); byte = false }
                1 => { s += &format!(".filter(|y| y & 3 != {})", k & 3); v.retain(|x| x & 3 != k & 3) }
                2 => { s += &format!(".enumerate().map(|(i, x)| u16(i) * {k} + {})", wide(byte, "x")); v = v.iter().enumerate().map(|(i, x)| (i as u16).wrapping_mul(k).wrapping_add(*x)).collect(); byte = false }
                3 => {
                    let (t, u, b) = self.source(false);
                    let y = if t.starts_with("nodes") { "y.v".into() } else if t.starts_with("(&ps") { "y.a".into() } else { wide(b, "y") };
                    s += &format!(".zip({t}).map(|(x, y)| {} ^ {y})", wide(byte, "x"));
                    v = v.iter().zip(&u).map(|(x, y)| x ^ y).collect();
                    byte = false
                }
                4 => { s += &format!(".map(|x| {{ let y = {} + {k}\n if y > 20 {{ hits += 1 }}\n return y }})", wide(byte, "x")); v.iter_mut().for_each(|x| *x = x.wrapping_add(k)); byte = false }
                _ => { s += &format!(".filter(|x| {{ let y = {} + {k}\n return y & 1 == 0 || x > 30 }})", wide(byte, "x")); v.retain(|x| x.wrapping_add(k) & 1 == 0 || *x > 30) }
            }
        }
        let k = self.r.n(30) as u16;
        match self.r.n(8) {
            6 => (format!("near({s}.map(|x| {}).find(|x| x & 7 == {}))", wide(byte, "x"), k & 7), v.iter().copied().find(|x| x & 7 == k & 7).unwrap_or(999)),
            7 => (format!("place({s}.position(|x| x > {k}))"), v.iter().position(|x| *x > k).map_or(999, |x| x as u16)),
            0 => (s + ".sum()", v.iter().fold(0, |a: u16, b| a.wrapping_add(*b))),
            1 => (format!("u16({s}.count())"), v.len() as u16),
            2 => (format!("u16({s}.any(|x| x == {k}))"), v.contains(&k) as u16),
            3 => (format!("u16({s}.all(|x| x > {k}))"), v.iter().all(|x| *x > k) as u16),
            _ => (format!("{s}.fold({k}, |n, x| n * 3 + {})", wide(byte, "x")), v.iter().fold(k, |n, x| n.wrapping_mul(3).wrapping_add(*x))),
        }
    }
}
/// A program with a function f, and what that returns.
pub fn program(seed: u64, uses: &str) -> (String, u16) {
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
    (with(uses, &format!("fn f() -> u16 {{ var a: u16 = 3\n var n: u16 = 0\n var h: u16 = 7\n var hits = 0\n{b} return h }}")), h)
}
