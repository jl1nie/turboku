//! Slices, lists, iterators, min and its like: small functions and what they return.
pub const PRE: &str = "
struct P { a: u16, b: u8 }
var g: [6]u8 = [1, 2, 3, 4, 5, 6]
var w: [4]u16 = [10, 20, 30, 40]
var l: [..5]u8
var k: [..300]u16
var ps: [..3]P
let words: [3][]u8 = [\"if\", \"else\", \"while\"]
var full: [..4]u8 = [7, 8]
var log: u16
fn sum(s: []u8) -> u16 { var n: u16 = 0
 for x in s { n += u16(x) }
 return n }
fn wide(s: []u16, from: u16) -> u16 { var n = from
 for x in s { n += x }
 return n }
fn tail(s: []u8) -> []u8 { return s[1..] }
fn note(x: u16) -> u16 { log = log * 10 + x
 return x }
fn each(s: []u8, f: &fn(u8)) { for x in s { f(x) } }
";
/// Behind PRE, then the bodies.
pub const SLICES: (&str, &[(&str, u16)]) = ("", &[
    ("return sum(&g)", 21),
    ("return sum(g[2..4]) * 100 + sum(g[..2]) * 10 + sum(g[5..])", 736),
    ("let s = g[..]\n return u16(s.len) * 100 + sum(tail(tail(s)))", 618),
    ("let s: []u8 = \"abc\"\n return u16(s.len) * 1000 + u16(s[1])", 3098),
    ("return sum(\"ab\") + u16(\"four\".len) + sum(\"abc\"[1..])", 396),
    ("let p = &g\n return sum(p[1..4])", 9),
    ("return wide(&w, 1) + wide(w[1..3], 0)", 151),
    ("var s: []mut u8 = &mut g[1..5]\n s[0] = 100\n s = &mut s[..2]\n return sum(s) + u16(g[1])", 203),
    ("var n: u16 = 0\n for p in &mut g[1..3] { p.* *= 10 }\n for x in g { n += u16(x) }\n return n", 66),
    ("var n: u16 = 0\n for s in words { n = n * 10 + u16(s.len) }\n return n * 1000 + u16(words[1][3])", 48493),
]);
/// Behind PRE, then the bodies.
pub const TRAVEL: (&str, &[(&str, u16)]) = ("struct H { name: []u8, n: u8 }\nfn pick(a: []u8, b: []u8, first: bool) -> []u8 from (a, b) { if first { return a }\n return b }\nfn find(c: u8) -> Option<[]u8> { for s in words { if s[0] == c { return Some(s) } }\n return None }\n", &[
    ("return sum(pick(&g, g[..1], false)) * 100 + u16(pick(\"four\", \"\", true).len)", 104),
    ("let h = H(\"name\", 3)\n var j = h\n j.name = j.name[1..]\n return u16(j.name.len) * 100 + u16(h.name.len) * 10 + u16(j.name[0] - 'a')", 340),
    ("match find('w') { Some(s) => return u16(s.len), None => return 9 }", 5),
    ("match find('x') { Some(s) => return u16(s.len), None => return 9 }", 9),
    ("var s = g[..3]\n var n: u16 = 0\n each(s, |x| { n += u16(x) + u16(s.len) })\n return n", 15),
    ("var i: u16 = 2\n while i < 5 && sum(g[i..]) > 6 { i += 1 }\n return i", 5),
    ("return sum(g[note(1)..note(4)]) + note(sum(g[note(2)..])) * 0 + log", 1447),
]);
/// Behind PRE, then the bodies.
pub const LISTS: (&str, &[(&str, u16)]) = ("", &[
    ("for i in 0..9 { l.push(u8(i)) }\n return u16(l.len) * 100 + sum(&l)", 510),
    ("var n: u16 = 0\n for i in 0..7 { if l.push(1) { n += 1 } }\n return n", 5),
    ("l.push(3)\n l.push(4)\n match l.pop() { Some(x) => return u16(x) * 10 + u16(l.len), None => return 0 }", 41),
    ("match l.pop() { Some(x) => return 1, None => return 2 }", 2),
    ("for i in 0..300 { k.push(i) }\n let r = k.push(1)\n var n: u16 = 0\n for x in k { n += x }\n if r { return 0 }\n return n + u16(k.len)", 45150),
    ("ps.push(P(300, 4))\n ps.push(P(5, 6))\n ps[0].a += 1\n match ps.pop() { Some(p) => return ps[0].a + p.a * u16(p.b), None => return 0 }", 331),
    ("full.push(9)\n full[0] = 1\n let n = sum(&full)\n full.clear()\n return n * 10 + u16(full.len)", 180),
    ("var a: [..4]u16\n a.push(1000)\n a.push(200)\n let b = a\n a.push(1)\n return wide(&b, 0) + u16(b.len) + wide(&a, 0) + u16(a.len)", 2406),
    ("var a: [3][..4]u8\n a[1].push(5)\n a[note(1)].push(6)\n a[2].push(7)\n return (u16(a[1].len) * 10 + u16(a[0].len)) * 100 + sum(&a[1]) + sum(&a[2]) + log", 2019),
    ("var a: [..4]u8 = []\n for x in g[..2] { a.push(x) }\n for p in &mut a { p.* += 1 }\n return sum(a[..]) * 10 + sum(a[1..])", 53),
    ("l.push(1)\n l.push(u8(l.len) + 1)\n l.push(u8(note(4)))\n return sum(&l) * 10 + log", 74),
    ("var n: u16 = 0\n each(&g, |x| { if x & 1 == 1 { l.push(x) } })\n loop { match l.pop() { Some(x) => n = n * 10 + u16(x), None => break } }\n return n", 531),
]);
/// Behind PRE, then the bodies.
pub const ITERATORS: (&str, &[(&str, u16)]) = ("struct Count { at: u16, end: u16 } next next\nfn next(c: &mut Count) -> Option<u16> { if c.at == c.end { return None }\n c.at += 1\n return Some(c.at) }\nfn upto(n: u16) -> Count { return Count(0, n) }\n", &[
    ("var n: u16 = 0\n for i in upto(4) { n = n * 10 + i }\n return n", 1234),
    ("var c = Count(2, 9)\n for i in c { if i == 5 { break } }\n var n: u16 = 0\n for i in c { if i == 7 { continue }\n n = n * 10 + i }\n return n", 689),
    ("var n: u16 = 0\n for i in upto(3) { for j in upto(i) { n += j } }\n return n", 10),
    ("for i in upto(9) { if i == 3 { return i } }\n return 0", 3),
]);
/// Behind PRE, then the bodies.
pub const GIVEN: (&str, &[(&str, u16)]) = ("var big: u32\n", &[
    ("let a: u8 = 200\n let b: u8 = 7\n return u16(min(a, b)) * 256 + u16(max(a, b))", 1992),
    ("let a: i16 = -5\n return u16(min(a, 3) + 10) * 100 + u16(max(a, 3)) * 10 + u16(abs(a))", 535),
    ("return min(note(3), note(2)) * 1000 + log", 2032),
    ("return u16(abs(i8(-100))) + u16(min(1, 2))", 101),
    ("big = 70000\n big = max(big, u32(65536)) - min(big, u32(65536))\n return u16(big)", 4464),
    ("let d = i32(3) - i32(100000)\n return u16(u32(abs(d)) >> 4)", 6249),
    ("assert(g[0] == 1)\n return 5", 5),
]);
// ---- random programs ----
struct Rng(u64);
impl Rng {
    fn n(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 20) % n
    }
}
/// A program and what it does, side by side.
struct M {
    r: Rng,
    g: [u8; 6],
    l: Vec<u8>,
    k: Vec<u16>,
    /// The slice s: a part of g, of l's room, or of a text.
    s: (u8, usize, usize),
    /// Whether s may be in l, whichever way was taken: then l must not change.
    in_l: bool,
    x: u16,
    y: u16,
    room: [u8; 5],
}
const TEXT: &[u8] = b"hello, world";
impl M {
    fn bytes(&self) -> Vec<u8> {
        let (w, a, b) = self.s;
        match w { 0 => self.g[a..b].to_vec(), 1 => self.room[a..b].to_vec(), _ => TEXT[a..b].to_vec() }
    }
    fn sync(&mut self) {
        self.room[..self.l.len()].copy_from_slice(&self.l)
    }
    /// What stands before a change of l.
    fn away(&mut self) -> &'static str {
        if !std::mem::take(&mut self.in_l) { return "" }
        self.s = (2, 0, TEXT.len());
        "s = text[..]\n "
    }
    /// A u16 value.
    fn ex(&mut self, d: u32) -> (String, u16) {
        let s = self.bytes();
        match if d == 0 { self.r.n(5) } else { self.r.n(16) } {
            0 => { let v = self.r.n(300) as u16; (format!("u16({v})"), v) }
            1 => ("x".into(), self.x),
            2 => ("y".into(), self.y),
            3 => ("u16(s.len)".into(), s.len() as u16),
            4 => ("u16(l.len)".into(), self.l.len() as u16),
            5 => ("sum(s)".into(), s.iter().map(|b| *b as u16).sum()),
            6 => ("sum(&l)".into(), self.l.iter().map(|b| *b as u16).sum()),
            7 if !s.is_empty() => { let i = self.r.n(s.len() as u64) as usize; (format!("u16(s[{i}])"), s[i] as u16) }
            8 | 9 => { let ((a, p), (b, q)) = (self.ex(d - 1), self.ex(d - 1)); let m = self.r.n(2) == 0; (format!("{}({a}, {b})", if m { "min" } else { "max" }), if m { p.min(q) } else { p.max(q) }) }
            10 => { let (a, p) = self.ex(d - 1); (format!("u16(abs(i16({a} - 100)))"), (p.wrapping_sub(100) as i16).wrapping_abs() as u16) }
            11 | 12 => { let ((a, p), (b, q)) = (self.ex(d - 1), self.ex(d - 1)); (format!("({a} + {b})"), p.wrapping_add(q)) }
            13 => { let ((a, p), (b, q)) = (self.ex(d - 1), self.ex(d - 1)); (format!("({a} - {b})"), p.wrapping_sub(q)) }
            14 => ("wide(&k)".into(), self.k.iter().fold(0u16, |a, b| a.wrapping_add(*b))),
            _ => { let v = if s.is_empty() { 77 } else { s[s.len() - 1] as u16 }; ("or(last(s), 77)".into(), v) }
        }
    }
    fn stmt(&mut self, d: u32) -> String {
        match self.r.n(if d == 0 { 12 } else { 17 }) {
            0 | 1 => { let (e, v) = self.ex(2); self.x = v; format!("x = {e}") }
            2 => { let (e, v) = self.ex(2); self.y = self.y.wrapping_mul(3).wrapping_add(v); format!("y = y * 3 + {e}") }
            3 | 4 => {
                let (e, v) = self.ex(1);
                let away = self.away();
                if self.l.len() < 5 { self.l.push(v as u8); self.sync(); format!("it = {e}\n {away}l.push(u8(it))") } else { self.y = self.y.wrapping_add(1); format!("it = {e}\n {away}if !l.push(u8(it)) {{ y += 1 }}") }
            }
            5 => { let (e, v) = self.ex(1); if self.k.len() < 4 { self.k.push(v) } format!("k.push({e})") }
            6 => { let away = self.away(); let v = self.l.pop(); self.x = v.map_or(self.x, |v| v as u16); if v.is_none() { self.y ^= 9 } format!("{away}match l.pop() {{ Some(v) => x = u16(v), None => y ^= 9 }}") }
            7 => { self.x = self.k.pop().unwrap_or(5); "x = or(k.pop(), 5)".into() }
            8 => {
                let w = self.r.n(3) as u8;
                let n = match w { 0 => 6, 1 => self.l.len(), _ => TEXT.len() } as u64;
                let a = self.r.n(n + 1);
                let b = a + self.r.n(n - a + 1);
                self.s = (w, a as usize, b as usize);
                self.in_l = w == 1;
                let of = ["g", "l", "text"][w as usize];
                if b == n && self.r.n(2) == 0 { format!("s = {of}[{a}..]") } else if a == 0 && self.r.n(2) == 0 { format!("s = {of}[..{b}]") } else { self.x = b as u16; format!("x = {b}\n s = {of}[{a}..x]") }
            }
            9 => {
                let n = self.s.2 - self.s.1;
                let (a, b) = (self.r.n(n as u64 + 1) as usize, n);
                self.s = (self.s.0, self.s.1 + a, self.s.1 + b);
                format!("s = s[{a}..]")
            }
            10 if self.s.0 < 2 && self.s.2 > self.s.1 => {
                let i = self.r.n((self.s.2 - self.s.1) as u64) as usize;
                let (e, v) = self.ex(1);
                let (w, at) = (self.s.0, self.s.1 + i);
                if w == 0 { self.g[at] = v as u8 } else { self.room[at] = v as u8; if at < self.l.len() { self.l[at] = v as u8 } }
                self.in_l = w == 1;
                let of = format!("{}[{}..{}]", ["g", "l"][w as usize], self.s.1, self.s.2);
                format!("it = {e}\n s = text[..]\n put(&mut {of}, {i}, u8(it))\n s = {of}")
            }
            11 if self.r.n(3) == 0 => { let away = self.away(); self.l.clear(); format!("{away}l.clear()") }
            12 => {
                // Every element, with a way out and a way to skip.
                let (skip, stop) = (self.r.n(256) as u8, self.r.n(256) as u8);
                let mut y = self.y;
                for b in self.bytes() {
                    if b == skip || b & 7 == 3 { continue }
                    if b > stop { break }
                    y = y.wrapping_mul(5).wrapping_add(b as u16)
                }
                self.y = y;
                format!("for b in s {{ if b == {skip} || b & 7 == 3 {{ continue }}\n if b > {stop} {{ break }}\n y = y * 5 + u16(b) }}")
            }
            13 => {
                let n = self.r.n(6) as u16;
                for i in 0..n { self.y = self.y.wrapping_add(i * 3); if self.y & 15 == 7 { break } }
                format!("for i in Count(0, {n}) {{ y += i * 3\n if y & 15 == 7 {{ break }} }}")
            }
            14 => {
                let (e, v) = self.ex(1);
                let (e2, v2) = self.ex(1);
                let c = v < v2;
                // Only one side happens; the other must not count.
                let keep = (self.g, self.l.clone(), self.k.clone(), self.s, self.x, self.y, self.room);
                let before = self.in_l;
                let t = self.stmt(d - 1);
                let done = (self.g, self.l.clone(), self.k.clone(), self.s, self.x, self.y, self.room);
                (self.g, self.l, self.k, self.s, self.x, self.y, self.room) = keep;
                let there = std::mem::replace(&mut self.in_l, before);
                let f = self.stmt(d - 1);
                if c { (self.g, self.l, self.k, self.s, self.x, self.y, self.room) = done }
                self.in_l |= there;
                format!("if {e} < {e2} {{ {t} }} else {{ {f} }}")
            }
            15 => { let b: u16 = self.bytes().iter().map(|b| *b as u16).sum(); self.x = self.x.wrapping_add(b); "each(s, |b| { x += u16(b) })".into() }
            16 => { let away = self.away(); for v in &mut self.l { *v = v.wrapping_add(1) } self.sync(); format!("{away}for p in &mut l {{ p.* += 1 }}") }
            _ => { self.y ^= self.l.len() as u16; "y ^= u16(l.len)".into() }
        }
    }
}
/// A program with a function f, and what that returns.
pub fn program(seed: u64) -> (String, u16) {
    let mut r = Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) | 1);
    for _ in 0..5 { r.n(2); }
    let mut m = M { r, g: [1, 2, 3, 4, 5, 6], l: vec![], k: vec![], s: (0, 0, 6), in_l: false, x: 7, y: 1, room: [0; 5] };
    let b: Vec<String> = (0..10).map(|_| m.stmt(2)).collect();
    let h = m.g.iter().map(|b| *b as u16).chain(m.l.iter().map(|b| *b as u16)).chain(m.k.iter().copied()).chain(m.bytes().iter().map(|b| *b as u16)).chain([m.x, m.y]).fold(0u16, |h, x| h.wrapping_mul(31).wrapping_add(x));
    let src = format!("{}struct Count {{ at: u16, end: u16 }} next next
fn next(c: &mut Count) -> Option<u16> {{ if c.at == c.end {{ return None }}
 c.at += 1
 return Some(c.at - 1) }}
fn last(s: []u8) -> Option<u16> {{ if s.len == 0 {{ return None }}
 return Some(u16(s[s.len - 1])) }}
fn or(o: Option<u16>, d: u16) -> u16 {{ match o {{ Some(v) => return v, None => return d }} }}
fn wide(s: []u16) -> u16 {{ var n: u16 = 0
 for x in s {{ n += x }}
 return n }}
var it: u16
fn put(s: []mut u8, i: u16, v: u8) {{ s[i] = v }}
let text: [12]u8 = \"hello, world\"
fn f() -> u16 {{ var s = g[..]
 var x: u16 = 7
 var y: u16 = 1
 var k: [..4]u16
 {}
 var h: u16 = 0
 for b in g {{ h = h * 31 + u16(b) }}
 for b in l {{ h = h * 31 + u16(b) }}
 for b in k {{ h = h * 31 + b }}
 for b in s {{ h = h * 31 + u16(b) }}
 return (h * 31 + x) * 31 + y }}", PRE.replace("var k: [..300]u16\n", "").replace("fn wide(s: []u16, from", "fn wide2(s: []u16, from"), b.join("\n "));
    (src, h)
}
