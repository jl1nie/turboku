//! Random programs over the integers, arrays, structs and enums.
use std::fmt::Write;

pub struct Rng(pub u64);
impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0.wrapping_mul(0x2545F4914F6CDD1D) >> 16
    }
    pub fn n(&mut self, n: u64) -> u64 {
        self.next() % n
    }
    pub fn of<'a, T>(&mut self, v: &'a [T]) -> &'a T {
        &v[self.n(v.len() as u64) as usize]
    }
    pub fn yes(&mut self, pct: u64) -> bool {
        self.n(100) < pct
    }
}
const INTS: [&str; 4] = ["u8", "i8", "u16", "i16"];
#[derive(Clone)]
struct Var {
    n: String,
    t: &'static str,
    mutable: bool,
    /// Always in 0..15: usable as an index.
    small: bool,
}
struct G {
    r: Rng,
    v: Vec<Var>,
    s: String,
    ind: usize,
    n: usize,
    loops: usize,
    funcs: Vec<(String, Vec<&'static str>, &'static str)>,
    ret: &'static str,
    calls: usize,
}
const PRE: &str = "struct St { a: u8, b: u16, c: i16, d: i8 }
enum En { No, Byte(u8), Two(i8, u8), Word(u16) }
enum Big { Z, W(u16, u8), P(i16, i16) }
enum Tag { T0, T1, T2, T3, T4, T5 }
var a8: [16]u8
var ai8: [16]i8
var a16: [16]u16
var ai16: [16]i16
var st: [16]St
var w8: [16]u8
var wi8: [16]i8
var w16: [16]u16
var wi16: [16]i16
var g8: u8
var gi8: i8
var g16: u16
var gi16: i16
var ge: En
var gb: Big
";
impl G {
    fn line(&mut self, s: &str) {
        for _ in 0..self.ind {
            self.s.push_str("    ")
        }
        self.s.push_str(s);
        self.s.push('\n')
    }
    fn name(&mut self) -> String {
        self.n += 1;
        format!("v{}", self.n)
    }
    fn lit(&mut self, t: &str) -> String {
        let v = match t {
            "u8" => *self.r.of(&[0, 1, 2, 3, 7, 8, 15, 16, 100, 127, 128, 200, 254, 255]),
            "i8" => *self.r.of(&[0, 1, 2, 5, 64, 127, -1, -2, -7, -128, -100]),
            "u16" => *self.r.of(&[0, 1, 2, 3, 5, 10, 100, 109, 255, 256, 257, 512, 1000, 0x7fff, 0x8000, 0xff00, 0xffff, 0xa55a, 40000]),
            _ => *self.r.of(&[0, 1, 2, 3, 4, 7, 10, 127, 128, 255, 256, 300, 32767, -1, -2, -3, -128, -129, -256, -1000, -32768]),
        };
        if v < 0 { format!("({v})") } else { v.to_string() }
    }
    fn index(&mut self, d: u32) -> String {
        let c: Vec<Var> = self.v.iter().filter(|v| v.small).cloned().collect();
        match self.r.n(10) {
            0..=5 if !c.is_empty() => {
                let v = self.r.of(&c).clone();
                match self.r.n(6) {
                    0 => format!("({} ^ 1)", v.n),
                    1 => format!("(({} + {}) & 15)", v.n, self.r.n(20)),
                    _ => v.n,
                }
            }
            6 => self.r.n(16).to_string(),
            _ => {
                let t = *self.r.of(&["u8", "u16"]);
                format!("({} & 15)", self.ex(t, d))
            }
        }
    }
    fn place(&mut self, t: &str, d: u32) -> String {
        let (a, f, g) = match t {
            "u8" => ("a8", "a", "g8"),
            "i8" => ("ai8", "d", "gi8"),
            "u16" => ("a16", "b", "g16"),
            _ => ("ai16", "c", "gi16"),
        };
        match self.r.n(5) {
            0 => g.into(),
            1 => format!("st[{}].{f}", self.index(d)),
            _ => format!("{a}[{}]", self.index(d)),
        }
    }
    /// Bare constants are worked out exactly and may then not fit; with a type they wrap.
    fn ex(&mut self, t: &'static str, d: u32) -> String {
        let e = self.ex0(t, d);
        match e.split_once(' ') {
            Some((a, b)) if !e.contains(|c: char| c.is_ascii_alphabetic()) => format!("({t}({}) {b}", &a[1..]),
            _ => e,
        }
    }
    fn ex0(&mut self, t: &'static str, d: u32) -> String {
        if d == 0 || self.r.yes(15) {
            let c: Vec<String> = self.v.iter().filter(|v| v.t == t).map(|v| v.n.clone()).collect();
            return match self.r.n(10) {
                0..=5 if !c.is_empty() => self.r.of(&c).clone(),
                6..=7 => self.place(t, 0),
                _ => self.lit(t),
            };
        }
        let d = d - 1;
        match self.r.n(22) {
            0..=7 => {
                let o = *self.r.of(&["+", "+", "-", "&", "|", "^", "-"]);
                format!("({} {o} {})", self.ex(t, d), self.ex(t, d))
            }
            8 => format!("({} * {})", self.ex(t, d), self.ex(t, d)),
            9 => format!("({} * {})", self.ex(t, d), self.lit(t)),
            10 => {
                let o = *self.r.of(&["/", "%"]);
                let k = match t { "u8" => 1 + self.r.n(255), "i8" => 1 + self.r.n(127), "u16" => 1 + self.r.n(1000), _ => 1 + self.r.n(300) };
                let k = if self.r.yes(40) { 1 << self.r.n(7) } else { k };
                format!("({} {o} {k})", self.ex(t, d))
            }
            11 => {
                let o = *self.r.of(&["/", "%"]);
                format!("({} {o} ({} | 1))", self.ex(t, d), self.ex(t, d))
            }
            12..=13 => {
                let o = *self.r.of(&["<<", ">>"]);
                let w = if t.ends_with('8') { 8 } else { 16 };
                format!("({} {o} {})", self.ex(t, d), self.r.n(w))
            }
            14 => {
                let o = *self.r.of(&["<<", ">>"]);
                format!("({} {o} ({} & 7))", self.ex(t, d), self.ex("u8", d))
            }
            15..=17 => {
                let f = *self.r.of(&INTS);
                format!("{t}({})", self.ex(f, d))
            }
            18 => format!("(~{})", self.ex(t, d)),
            19 => format!("(-{t}({}))", self.ex(t, d)),
            20 if self.calls > 0 => {
                let c: Vec<_> = self.funcs.iter().filter(|f| f.2 == t).cloned().collect();
                if c.is_empty() {
                    return self.place(t, d);
                }
                self.calls -= 1;
                let f = self.r.of(&c).clone();
                let a: Vec<String> = f.1.iter().map(|t| self.ex(t, d.min(1))).collect();
                format!("{}({})", f.0, a.join(", "))
            }
            _ => self.place(t, d),
        }
    }
    fn cond(&mut self, d: u32) -> String {
        if d > 0 && self.r.yes(25) {
            let o = *self.r.of(&["&&", "||"]);
            return format!("({} {o} {})", self.cond(d - 1), self.cond(d - 1));
        }
        if d > 0 && self.r.yes(8) {
            return format!("!{}", self.cond(d - 1));
        }
        let t = *self.r.of(&INTS);
        let o = *self.r.of(&["==", "!=", "<", "<=", ">", ">="]);
        let b = if self.r.yes(50) { self.lit(t) } else { self.ex(t, 1) };
        format!("({} {o} {b})", self.ex(t, d))
    }
    fn block(&mut self, d: u32, n: u64) {
        let k = self.v.len();
        self.ind += 1;
        for _ in 0..1 + self.r.n(n) {
            self.stmt(d)
        }
        self.ind -= 1;
        self.v.truncate(k)
    }
    fn stmt(&mut self, d: u32) {
        match self.r.n(if d == 0 { 11 } else { 24 }) {
            0..=2 => {
                let t = *self.r.of(&INTS);
                let e = self.ex(t, 2);
                let n = self.name();
                let m = self.r.yes(70);
                let ty = if self.r.yes(50) || e.trim_start_matches(['(', '-']).starts_with(|c: char| c.is_ascii_digit()) { format!(": {t}") } else { String::new() };
                self.line(&format!("{} {n}{ty} = {e}", if m { "var" } else { "let" }));
                self.v.push(Var { n, t, mutable: m, small: false })
            }
            3..=6 => {
                let c: Vec<Var> = self.v.iter().filter(|v| v.mutable).cloned().collect();
                if c.is_empty() {
                    return;
                }
                let v = self.r.of(&c).clone();
                if self.r.yes(40) {
                    let o = *self.r.of(&["+=", "-=", "^=", "&=", "|=", "*="]);
                    let e = if self.r.yes(40) { self.r.n(4).to_string() } else { self.ex(v.t, 2) };
                    self.line(&format!("{} {o} {e}", v.n))
                } else {
                    let e = self.ex(v.t, 3);
                    self.line(&format!("{} = {e}", v.n))
                }
            }
            7..=10 => {
                let t = *self.r.of(&INTS);
                let p = self.place(t, 1);
                if self.r.yes(35) {
                    let o = *self.r.of(&["+=", "-=", "^="]);
                    let e = if self.r.yes(40) { "1".into() } else { self.ex(t, 1) };
                    self.line(&format!("{p} {o} {e}"))
                } else {
                    let e = self.ex(t, 2);
                    self.line(&format!("{p} = {e}"))
                }
            }
            11..=13 => {
                let c = self.cond(2);
                self.line(&format!("if {c} {{"));
                self.block(d - 1, 3);
                if self.r.yes(50) {
                    self.line("} else {");
                    self.block(d - 1, 3)
                }
                self.line("}")
            }
            14..=17 if self.loops < 3 => {
                self.loops += 1;
                let i = self.name();
                let k = self.v.len();
                match self.r.n(6) {
                    0..=2 => {
                        let a = self.r.n(8);
                        let b = a + 1 + self.r.n(16 - a);
                        let t = *self.r.of(&["", "", "u8", "u16", "i16"]);
                        let lo = if t.is_empty() { a.to_string() } else { format!("{t}({a})") };
                        self.line(&format!("for {i} in {lo}..{b} {{"));
                        self.v.push(Var { n: i, t: if t.is_empty() { "i16?" } else { t }, mutable: false, small: true });
                    }
                    3 => {
                        let t = *self.r.of(&["u8", "u16", "i16"]);
                        let e = self.ex(t, 1);
                        self.line(&format!("for {i} in 0..({e} & 15) {{"));
                        self.v.push(Var { n: i, t, mutable: false, small: true });
                    }
                    4 => {
                        // Down with a guard, the shape that array walks look for.
                        let t = *self.r.of(&["u8", "u16", "i16"]);
                        let a = 1 + self.r.n(15);
                        self.line(&format!("var {i}: {t} = {a}"));
                        let (x, y) = (self.r.of(&["a8", "ai8", "a16", "ai16"]).to_string(), self.r.of(&["", "&& a8[3] != 7"]).to_string());
                        self.line(&format!("while {i} > 0 {y} {{"));
                        self.line(&format!("    {x}[{i}] = {x}[{i} - 1]"));
                        self.line(&format!("    {i} -= 1"));
                        self.v.push(Var { n: i, t, mutable: false, small: true });
                    }
                    _ => {
                        // Only what nothing changes meanwhile.
                        let a = *self.r.of(&[("w8", "u8"), ("wi8", "i8"), ("w16", "u16"), ("wi16", "i16")]);
                        self.line(&format!("for {i} in {} {{", a.0));
                        self.v.push(Var { n: i, t: a.1, mutable: false, small: false });
                    }
                }
                self.block(d - 1, 4);
                if self.r.yes(20) {
                    let c = self.cond(1);
                    let w = *self.r.of(&["break", "break", "continue", "return"]);
                    let t = self.ret;
                    let w = if w == "return" { format!("return {}", self.ex(t, 1)) } else { w.into() };
                    // A guarded countdown may not skip its step: that is above the body.
                    self.line(&format!("    if {c} {{ {w} }}"));
                    if self.r.yes(50) {
                        self.block(0, 2)
                    }
                }
                self.line("}");
                self.v.truncate(k);
                self.loops -= 1
            }
            18 => {
                let t = *self.r.of(&["u8", "u16", "i16"]);
                let e = self.ex(t, 2);
                let m = *self.r.of(&[3u64, 7, 15]);
                self.line(&format!("match {e} & {m} {{"));
                let n = 1 + self.r.n(m.min(8));
                let st = self.r.n(3);
                for k in 0..n {
                    self.line(&format!("    {} => {{", k + st));
                    self.ind += 1;
                    self.block(d - 1, 2);
                    self.ind -= 1;
                    self.line("    }")
                }
                self.line("    _ => {");
                self.ind += 1;
                self.block(d - 1, 2);
                self.ind -= 1;
                self.line("    }");
                self.line("}")
            }
            19..=20 => {
                // Enums with values: build, match.
                let e = match self.r.n(5) {
                    0 => "No".to_string(),
                    1 => format!("Byte({})", self.ex("u8", 1)),
                    2 => format!("Two({}, {})", self.ex("i8", 1), self.ex("u8", 1)),
                    3 => format!("Word({})", self.ex("u16", 1)),
                    _ => "ge".into(),
                };
                let n = self.name();
                self.line(&format!("var {n} = {e}"));
                if self.r.yes(40) {
                    let c = self.cond(1);
                    let w = self.ex("u16", 1);
                    self.line(&format!("if {c} {{ {n} = Word({w}) }}"))
                }
                if self.r.yes(40) {
                    self.line(&format!("ge = {n}"))
                }
                if self.r.yes(30) {
                    self.line(&format!("ge = turn({n})"))
                }
                let m = if self.r.yes(20) { "ge".into() } else { n };
                self.line(&format!("match {m} {{"));
                let (a, b, c, e) = (self.name(), self.name(), self.name(), self.name());
                for (h, vs) in [
                    ("No".to_string(), vec![]),
                    (format!("Byte({a})"), vec![(a, "u8")]),
                    (format!("Two({b}, {c})"), vec![(b, "i8"), (c, "u8")]),
                    (format!("Word({e})"), vec![(e, "u16")]),
                ] {
                    self.line(&format!("    {h} => {{"));
                    let k = self.v.len();
                    for (n, t) in vs {
                        self.v.push(Var { n, t, mutable: false, small: false })
                    }
                    self.ind += 1;
                    self.block(d - 1, 2);
                    self.ind -= 1;
                    self.v.truncate(k);
                    self.line("    }")
                }
                self.line("}")
            }
            21 => {
                let (x, y) = (self.ex("i16", 1), self.ex("i16", 1));
                let n = self.name();
                self.line(&format!("let {n} = P({x}, {y})"));
                self.line(&format!("gb = flip({n})"));
                self.line(&format!("match gb {{ Z => g8 = 1, W(a, b) => {{ g16 = a\n g8 = b }}, P(a, b) => gi16 = a - b }}"))
            }
            22 => {
                let (i, j) = (self.index(1), self.index(1));
                self.line(&format!("st[{i}] = st[{j}]"))
            }
            _ => {
                let e = self.ex("u8", 1);
                let n = self.name();
                self.line(&format!("let {n} = look({e})"));
                let k = self.name();
                self.line(&format!("match {n} {{ Some({k}) => g16 ^= {k}, None => g8 += 1 }}"))
            }
        }
    }
    fn func(&mut self, name: &str, params: &[&'static str], ret: &'static str, d: u32) {
        self.v.clear();
        self.loops = 0;
        self.ret = ret;
        let mut p = String::new();
        for (i, t) in params.iter().enumerate() {
            write!(p, "{}mut p{i}: {t}", if i > 0 { ", " } else { "" }).unwrap();
            self.v.push(Var { n: format!("p{i}"), t, mutable: true, small: false })
        }
        self.line(&format!("fn {name}({p}) -> {ret} {{"));
        let k = self.v.len();
        self.ind += 1;
        let n = if d > 1 { 7 } else { 3 };
        for _ in 0..2 + self.r.n(n) {
            self.stmt(d);
            if self.r.yes(5) {
                let (c, e) = (self.cond(1), self.ex(ret, 1));
                self.line(&format!("if {c} {{ return {e} }}"))
            }
        }
        let e = self.ex(ret, 2);
        self.line(&format!("return {e}"));
        self.ind -= 1;
        self.v.truncate(k);
        self.line("}")
    }
}
pub fn program(seed: u64) -> (String, Vec<&'static str>) {
    let mut r = Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) | 1);
    for _ in 0..4 {
        r.next();
    }
    let mut g = G { r, v: vec![], s: PRE.into(), ind: 0, n: 0, loops: 0, funcs: vec![], ret: "u8", calls: 0 };
    g.s += "fn turn(e: En) -> En {
    match e { No => return Byte(1), Byte(b) => return Word(u16(b)), Two(a, b) => return Two(i8(b), u8(a)), Word(w) => { if w > 5 { return No }\n return Word(w + 1) } }
}
fn flip(b: Big) -> Big {
    match b { Z => return Z, W(a, c) => return P(i16(a), i16(c)), P(x, y) => { if x > y { return P(y, x) }\n return W(u16(x), 3) } }
}
fn look(k: u8) -> Option<u16> {
    for i in 0..16 { if a8[i] == k { return Some(a16[i]) } }
    return None
}
";
    for n in 0..g.r.n(3) {
        let p: Vec<&'static str> = (0..g.r.n(4)).map(|_| *g.r.of(&INTS)).collect();
        let t = *g.r.of(&INTS);
        g.func(&format!("f{n}"), &p, t, 1);
        g.funcs.push((format!("f{n}"), p, t))
    }
    g.calls = 4;
    let p: Vec<&'static str> = (0..1 + g.r.n(4)).map(|_| *g.r.of(&INTS)).collect();
    let t = *g.r.of(&INTS);
    g.func("test", &p, t, 2);
    // Loop variables without a type: their use fixes it, so they appear only as an index.
    (g.s, p)
}

/// Variables get values, `test` runs, and everything is printed.
#[allow(dead_code)]
pub const REST: &str = "
fn setup(k: u16) {
    for i in 0..16 {
        let v = (u16(i) + 1) * (k * 77 + 13)
        a8[i] = u8(v)
        ai8[i] = i8(v >> 3)
        a16[i] = v * 5
        ai16[i] = i16(v * 9)
        w8[i] = u8(v)
        wi8[i] = i8(v >> 3)
        w16[i] = v * 5
        wi16[i] = i16(v * 9)
        st[i] = St(u8(v >> 1), v, i16(v) - 300, i8(v >> 2))
    }
    g8 = u8(k * 31)
    gi8 = i8(k * 57)
    g16 = k * 10007
    gi16 = i16(k * 20011)
    ge = Two(i8(k * 3), u8(k))
    gb = W(k, 7)
    if k == 1 { ge = Word(k)
        gb = Z }
}
fn show(x: u16) { con.putn(x)
    con.putc(' ') }
fn all() {
    for x in a8 { show(u16(x)) }
    for x in ai8 { show(u16(x)) }
    for x in a16 { show(x) }
    for x in ai16 { show(u16(x)) }
    for p in &st { show(u16(p.a))
        show(p.b)
        show(u16(p.c))
        show(u16(p.d)) }
    show(u16(g8))
    show(u16(gi8))
    show(g16)
    show(u16(gi16))
    match ge { No => show(0), Byte(x) => show(u16(x)), Two(a, b) => { show(u16(a))
        show(u16(b)) }, Word(w) => show(w) }
    match gb { Z => show(1), W(a, b) => { show(a)
        show(u16(b)) }, P(a, b) => { show(u16(a))
        show(u16(b)) } }
    con.putc('\\n')
}
";
