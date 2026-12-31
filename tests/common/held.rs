//! Programs made by chance in which memory goes before the end: nodes behind a mark of an arena
//! (`marks`), and slices of arrays in blocks (`views`). Both compilers have to say the same about
//! them; about a slice it is also worked out here whether it is used when its array is gone.
use crate::common::marks;
use crate::programs::Rng;
use std::collections::{BTreeMap, BTreeSet};

const MORE: &str = "fn away(m: arena.Mark) { arena.back(m) }
fn off(m: arena.Mark) {}
fn on(n: u16, m: arena.Mark) { if n == 7 { arena.stay(m) } else { let k = m } }
fn last(m: arena.Mark, n: Shared<Node>) -> u16 { let v = n.v
 arena.back(m)
 return v }
fn last2(n: Shared<Node>, m: arena.Mark) -> u16 { let v = n.v
 arena.back(m)
 return v }
fn gone(m: arena.Mark) -> u16 { arena.back(m)
 return 1 }
fn add(n: Shared<Node>, k: u16) -> u16 { return n.v + k }
fn same(n: Shared<Node>) -> Shared<Node> { return n }
fn pick(a: Shared<Node>, b: Option<Shared<Node>>) -> Shared<Node> { if let Some(x) = b && x.v > a.v { return x }
 return a }
fn other_(a: &mut arena.Arena) -> arena.Mark { return arena.mark(&mut a) }
fn again(m: &mut arena.Mark) { m = arena.mark(&mut trees) }
fn tell(n: Shared<Name>) -> u16 { return n.v + sum(n.of) }
fn wrap(n: Shared<Node>) -> Shared<Name> { return new Name(n.v, Some(n)) }
fn empty(n: Shared<Node>) -> Shared<Name> { let m = arena.mark(&mut trees)
 let k = cons(1, None)
 return new Name(n.v + k.v, None) }
var makers: [2]fn() -> arena.Mark = [here, here]
struct Two { a: Shared<Node>, n: u16 }
fn done(n: u16) -> bool { return n == seven }
";
/// What there is by now: nodes, those that may change, nodes that may be none, marks and whether they
/// are still there, those that may change, the marks from outside a loop, and names.
#[derive(Clone, Default)]
struct Has { n: Vec<String>, nv: Vec<String>, o: Vec<String>, m: Vec<(String, bool)>, mv: Vec<String>, out: Vec<String>, w: Vec<String> }
struct Marks { r: Rng, l: Vec<String>, count: u32 }
impl Marks {
    fn fresh(&mut self, p: &str) -> String { self.count += 1; format!("{p}{}", self.count) }
    fn put(&mut self, ind: usize, t: &str) { self.l.push(" ".repeat(ind) + t) }
    fn node(&mut self, h: &Has) -> String {
        let k = self.r.n(100);
        if k < 30 || h.n.is_empty() {
            if !h.o.is_empty() && self.r.yes(40) { return format!("cons(1, {})", self.r.of(&h.o)) }
            return self.r.of(&["cons(seven, None)", "cons(2, None)"]).to_string();
        }
        let a = self.r.of(&h.n).clone();
        match k {
            30..45 => a,
            45..60 => format!("cons(4, Some({a}))"),
            60..70 => format!("same({a})"),
            70..80 if !h.o.is_empty() => format!("pick({a}, {})", self.r.of(&h.o)),
            70..90 => "new Node(5, None)".into(),
            _ => { let b = self.node(h); format!("if seven == 7 {{ {a} }} else {{ {b} }}") }
        }
    }
    fn maybe(&mut self, h: &Has) -> String {
        match self.r.n(10) {
            0 | 1 => "None".into(),
            2 | 3 if !h.n.is_empty() => format!("{}.next", self.r.of(&h.n)),
            4 if !h.o.is_empty() => self.r.of(&h.o).clone(),
            _ => format!("Some({})", self.node(h)),
        }
    }
    fn mark(&mut self) -> &'static str {
        match self.r.n(100) {
            0..55 => "unsafe { arena.mark(&mut trees) }", 55..70 => "unsafe { arena.mark(&mut names) }", 70..78 => "here()", 78..84 => "other_(&mut trees)", 84..88 => "other_(&mut names)", 88..91 => "makers[1]()",
            91..95 => "if seven == 7 { arena.mark(&mut trees) } else { arena.mark(&mut names) }",
            _ => "if seven == 7 { arena.mark(&mut names) } else { here() }",
        }
    }
    /// Which of the marks from outside are still there behind it, or nothing when it does not get there.
    fn block(&mut self, h: &Has, deep: u32, n: u64, ind: usize, turns: bool) -> Option<Vec<(String, bool)>> {
        let mut h = h.clone();
        let first = h.m.len();
        let after = |h: &mut Has, ways: &[Option<Vec<(String, bool)>>]| for (k, m) in h.m.iter_mut().enumerate() { m.1 &= ways.iter().flatten().all(|w| w[k].1) };
        for _ in 0..n {
            let set = |h: &mut Has, m: &str, to: bool| h.m.iter_mut().find(|x| x.0 == m).unwrap().1 = to;
            // One from outside a loop goes there only once.
            let free: Vec<String> = h.m.iter().filter(|m| m.1).map(|m| m.0.clone()).filter(|m| !turns || !h.out.contains(m) || self.r.yes(15)).collect();
            let m = if free.is_empty() { None } else { Some(self.r.of(&free).clone()) };
            match self.r.n(100) {
                0..14 => {
                    let (m, var, made) = (self.fresh("m"), self.r.yes(30), self.mark());
                    self.put(ind, &format!("{} {m} = {made}", if var { "var" } else { "let" }));
                    if var { h.mv.push(m.clone()) }
                    h.m.push((m, true))
                }
                14..30 => {
                    let (a, var, e) = (self.fresh("a"), self.r.yes(50), self.node(&h));
                    self.put(ind, &format!("{} {a}: Shared<Node> = {e}", if var { "var" } else { "let" }));
                    if var { h.nv.push(a.clone()) }
                    h.n.push(a)
                }
                30..38 => { let (a, e) = (self.fresh("o"), self.maybe(&h)); self.put(ind, &format!("var {a}: Option<Shared<Node>> = {e}")); h.o.push(a) }
                38..44 if !h.nv.is_empty() => { let (a, e) = (self.r.of(&h.nv).clone(), self.node(&h)); self.put(ind, &format!("{a} = {e}")) }
                44..50 if !h.o.is_empty() => { let (a, e) = (self.r.of(&h.o).clone(), self.maybe(&h)); self.put(ind, &format!("{a} = {e}")) }
                50..60 if !h.n.is_empty() => { let a = self.r.of(&h.n).clone(); self.put(ind, &format!("con.putn({a}.v)")) }
                60..65 if !h.o.is_empty() => { let a = self.r.of(&h.o).clone(); self.put(ind, &format!("con.putn(sum({a}))")) }
                65..74 if m.is_some() => {
                    let m = m.unwrap();
                    let n = if h.n.is_empty() { "cons(2, None)".into() } else { self.r.of(&h.n).clone() };
                    let t = match self.r.n(20) { 0..8 => format!("arena.back({m})"), 8..14 => format!("arena.stay({m})"), 14 => format!("away({m})"), 15 => format!("off({m})"), 16 => format!("on(seven, {m})"), 17 => format!("con.putn(last({m}, {n}))"), 18 => format!("con.putn(last2({n}, {m}))"), _ => format!("con.putn(add({n}, gone({m})))") };
                    self.put(ind, &t);
                    set(&mut h, &m, false)
                }
                74 | 75 if !h.mv.is_empty() => { let (m, e) = (self.r.of(&h.mv).clone(), self.mark()); self.put(ind, &format!("{m} = {e}")); set(&mut h, &m, true) }
                76 if m.is_some() => { let (m, q) = (m.unwrap(), self.fresh("m")); self.put(ind, &format!("let {q} = {m}")); set(&mut h, &m, false); h.m.push((q, true)) }
                77 if !h.mv.is_empty() => {
                    let m = self.r.of(&h.mv).clone();
                    if h.m.iter().any(|x| x.0 == m && x.1) {
                        let t = if self.r.yes(50) { format!("again(&mut {m})") } else { format!("{}(replace(&mut {m}, {}))", self.r.of(&["arena.back", "arena.stay", "away"]), self.mark()) };
                        self.put(ind, &t)
                    }
                }
                78 if !h.n.is_empty() => {
                    let (a, x, y, z) = (self.fresh("w"), self.r.of(&h.n).clone(), self.node(&h), self.maybe(&h));
                    let e = match self.r.n(6) { 0 => format!("new Name(1, Some({x}))"), 1 => format!("new Name({x}.v, None)"), 2 => format!("new Name({x}.v, Some({y}))"), 3 => format!("wrap({x})"), 4 => format!("empty({x})"), _ => format!("new Name(3, {z})") };
                    self.put(ind, &format!("let {a} = {e}"));
                    h.w.push(a)
                }
                79 | 80 if !h.w.is_empty() => {
                    let (a, z) = (self.r.of(&h.w).clone(), self.maybe(&h));
                    let t = match self.r.n(4) { 0 => format!("con.putn({a}.v)"), 1 => format!("con.putn(tell({a}))"), 2 => format!("if let Some(z) = {a}.of {{ con.putn(z.v) }}"), _ => format!("{a}.of = {z}") };
                    self.put(ind, &t)
                }
                81 if !h.o.is_empty() && deep > 0 => {
                    let (a, o) = (self.fresh("x"), self.r.of(&h.o).clone());
                    self.put(ind, &format!("if let Some({a}) = {o} {{"));
                    let mut q = h.clone();
                    q.n.push(a);
                    let w = self.block(&q, deep - 1, 2, ind + 1, turns);
                    self.put(ind, "}");
                    after(&mut h, &[w])
                }
                82 if !h.n.is_empty() => { let a = self.r.of(&h.n).clone(); self.put(ind, &format!("con.putn(call(|x| x + {a}.v))")) }
                83 if !h.n.is_empty() => { let (a, x) = (self.fresh("t"), self.r.of(&h.n).clone()); self.put(ind, &format!("let {a} = Two({x}, 3)")); self.put(ind, &format!("con.putn({a}.a.v)")) }
                84 | 85 if !h.n.is_empty() => { let (a, e) = (self.r.of(&h.n).clone(), self.maybe(&h)); self.put(ind, &format!("{a}.next = {e}")) }
                86 if !h.o.is_empty() && deep > 0 => {
                    let (a, o) = (self.fresh("x"), self.r.of(&h.o).clone());
                    self.put(ind, &format!("while let Some({a}) = {o} {{"));
                    self.put(ind + 1, &format!("{o} = {a}.next"));
                    let mut q = h.clone();
                    q.n.push(a);
                    q.out = h.m.iter().map(|m| m.0.clone()).collect();
                    let w = self.block(&q, deep - 1, 2, ind + 1, true);
                    self.put(ind, "}");
                    after(&mut h, &[w])
                }
                87 => {
                    let (a, q) = (self.fresh("e"), self.fresh("e"));
                    self.put(ind, &format!("let {a} = new Neg(new Num(seven))"));
                    self.put(ind, &format!("if let Neg({q}) = {a} {{"));
                    self.put(ind + 1, &format!("if let Num(n) = {q} {{ con.putn(n) }}"));
                    self.put(ind, "}")
                }
                88 if !h.o.is_empty() => { let (a, o, e) = (self.fresh("o"), self.r.of(&h.o).clone(), self.maybe(&h)); self.put(ind, &format!("var {a} = replace(&mut {o}, {e})")); h.o.push(a) }
                89 => {
                    let (a, m) = (self.fresh("k"), self.fresh("m"));
                    self.put(ind, &format!("let {m} = arena.kept(&mut trees)"));
                    self.put(ind, &format!("let {a} = new Long(3)"));
                    if self.r.yes(50) { self.put(ind, &format!("arena.forget({m})")) }
                    self.put(ind, &format!("con.putn({a}.v)"))
                }
                90 if !h.n.is_empty() => { let (a, q, x, e) = (self.fresh("x"), self.fresh("y"), self.r.of(&h.n).clone(), self.node(&h)); self.put(ind, &format!("let ({a}, {q}) = ({x}, {e})")); h.n.push(a); h.n.push(q) }
                _ if deep > 0 => match self.r.n(100) {
                    0..45 => {
                        let c = self.r.n(3) + 6;
                        self.put(ind, &format!("if seven == {c} {{"));
                        let n = self.r.n(4) + 1;
                        let mut ways = vec![self.block(&h, deep - 1, n, ind + 1, turns)];
                        if self.r.yes(60) { self.put(ind, "} else {"); let n = self.r.n(4) + 1; ways.push(self.block(&h, deep - 1, n, ind + 1, turns)) }
                        self.put(ind, "}");
                        after(&mut h, &ways)
                    }
                    45..80 => {
                        let c = self.r.n(3) + 6;
                        let t = self.r.of(&["for i in 0..3 {".to_string(), "loop {".into(), format!("while !done({c}) {{")]).clone();
                        self.put(ind, &t);
                        let mut q = h.clone();
                        q.out = h.m.iter().map(|m| m.0.clone()).collect();
                        let n = self.r.n(4) + 2;
                        let w = self.block(&q, deep - 1, n, ind + 1, true);
                        if self.r.yes(80) && w.is_some() { let c = self.r.n(3) + 6; self.put(ind + 1, &format!("if seven == {c} {{ break }}")) }
                        self.put(ind, "}");
                        after(&mut h, &[w])
                    }
                    _ => {
                        self.put(ind, "match seven {");
                        let mut ways = vec![];
                        for q in ["7", "8", "_"] {
                            self.put(ind + 1, &format!("{q} => {{"));
                            let n = self.r.n(3) + 1;
                            ways.push(self.block(&h, deep - 1, n, ind + 2, turns));
                            self.put(ind + 1, if q == "_" { "}" } else { "}," })
                        }
                        self.put(ind, "}");
                        after(&mut h, &ways)
                    }
                },
                _ => {}
            }
            if deep < 3 && self.r.yes(4) {
                let t = match self.r.n(10) { 0..4 if turns => "break".into(), 4..7 if turns => "continue".into(), _ if h.n.is_empty() => "return 3".into(), _ => format!("return {}.v", self.r.of(&h.n)) };
                self.put(ind, &t);
                return None;
            }
        }
        h.m.truncate(first);
        Some(h.m)
    }
}
pub fn marks(k: u64) -> String {
    let mut g = Marks { r: Rng(k.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1), l: vec![], count: 0 };
    // A third gives a node back.
    let gives = g.r.yes(30);
    let mut h = Has::default();
    if gives { h.n.push("p".into()) }
    let n = g.r.n(5) + 3;
    g.block(&h, 3, n, 1, false);
    let mut names: Vec<String> = g.l.iter().filter_map(|l| l.strip_prefix(" let a").or(l.strip_prefix(" var a"))?.split_once(": Shared<").map(|l| format!("a{}", l.0))).collect();
    if gives { names.push("p".into()) }
    let end = if names.is_empty() { "3".to_string() } else { let n = g.r.of(&names).clone(); if gives { n } else { format!("{n}.v") } };
    let body: Vec<String> = g.l.iter().map(|l| if !gives { l.clone() } else if let Some((a, b)) = l.split_once("return ") { format!("{a}return {}", if b == "3" { "p" } else { b.trim_end_matches(".v") }) } else { l.clone() }).collect();
    let head = if gives { "fn f() -> u16 { return g(cons(9, None)).v }\nfn g(p: Shared<Node>) -> Shared<Node> {" } else { "fn f() -> u16 {" };
    format!("{}{MORE}{head}\n{}\n return {end}\n}}{}", marks::HEAD, body.join("\n"), marks::MAIN)
}

// ---- slices of arrays that go ----
const TOP: &str = "struct S { v: []u8, n: u8 }
var g: u8
fn c() -> bool { g += 1
 return g & 1 == 0 }
fn use_(s: []u8) { print(\"{s.len}\") }
fn tail(s: []u8) -> []u8 { return s[1..] }
";
/// Where a slice comes from: text, an array, a variable, the tail of one, a field, or an element.
#[derive(Clone)]
enum From { Text, Array(String), Var(String), Tail(String), Field(String), Elem(String) }
#[derive(Clone)]
enum Do {
    Array(String), Var(String, From), Struct(String, From), Many(String, From), Pointer(String, String),
    Set(String, From), SetField(String, From), SetElem(String, From), Use(From),
    If(Vec<Do>, Vec<Do>), Block(Vec<Do>), Loop(&'static str, Vec<Do>), Each(String, String, Vec<Do>), Break, Continue,
}
#[derive(Clone, Default)]
struct Views { b: Vec<String>, k: Vec<String>, kw: Vec<String>, s: Vec<String>, p: Vec<String>, n: Vec<String> }
struct Make { r: Rng, count: u32 }
impl Make {
    fn new_(&mut self, p: &str) -> String { self.count += 1; format!("{p}{}", self.count) }
    fn from(&mut self, h: &Views) -> From {
        let mut l = vec![From::Text];
        if !h.b.is_empty() { for _ in 0..4 { l.push(From::Array(self.r.of(&h.b).clone())) } }
        if !h.k.is_empty() { l.push(From::Var(self.r.of(&h.k).clone())); l.push(From::Tail(self.r.of(&h.k).clone())) }
        if !h.s.is_empty() { l.push(From::Field(self.r.of(&h.s).clone())) }
        if !h.p.is_empty() { l.push(From::Field(self.r.of(&h.p).clone())) }
        if !h.n.is_empty() { l.push(From::Elem(self.r.of(&h.n).clone())) }
        self.r.of(&l).clone()
    }
    fn block(&mut self, h: &Views, deep: u32, turns: bool, n: u64) -> Vec<Do> {
        let (mut h, mut out) = (h.clone(), vec![]);
        for _ in 0..n {
            match self.r.n(100) {
                0..15 => { let x = self.new_("b"); h.b.push(x.clone()); out.push(Do::Array(x)) }
                15..24 => { let (e, x) = (self.from(&h), self.new_("k")); h.k.push(x.clone()); h.kw.push(x.clone()); out.push(Do::Var(x, e)) }
                24..29 => { let (e, x) = (self.from(&h), self.new_("s")); h.s.push(x.clone()); out.push(Do::Struct(x, e)) }
                29..34 => { let (e, x) = (self.from(&h), self.new_("n")); h.n.push(x.clone()); out.push(Do::Many(x, e)) }
                34..39 if !h.s.is_empty() => { let (k, x) = (self.r.n(h.s.len() as u64) as usize, self.new_("p")); let y = h.s.remove(k); h.p.push(x.clone()); out.push(Do::Pointer(x, y)) }
                39..55 if !h.kw.is_empty() => out.push(Do::Set(self.r.of(&h.kw).clone(), self.from(&h))),
                55..62 if !h.s.is_empty() || !h.p.is_empty() => { let l = [h.s.clone(), h.p.clone()].concat(); out.push(Do::SetField(self.r.of(&l).clone(), self.from(&h))) }
                62..66 if !h.n.is_empty() => out.push(Do::SetElem(self.r.of(&h.n).clone(), self.from(&h))),
                66..80 => { let e = self.from(&h); if !matches!(e, From::Text) { out.push(Do::Use(e)) } }
                _ if deep > 0 => match self.r.n(7) {
                    0 | 1 => { let (n, m) = (self.r.n(4) + 1, self.r.n(3) + 1); let a = self.block(&h, deep - 1, turns, n); let b = if self.r.yes(40) { self.block(&h, deep - 1, turns, m) } else { vec![] }; out.push(Do::If(a, b)) }
                    2 => { let n = self.r.n(3) + 2; out.push(Do::Block(self.block(&h, deep - 1, turns, n))) }
                    3 if !h.n.is_empty() => {
                        let (k, x, n) = (self.r.n(h.n.len() as u64) as usize, self.new_("e"), self.r.n(4) + 1);
                        let mut q = h.clone();
                        let a = q.n.remove(k);
                        q.k.push(x.clone());
                        out.push(Do::Each(x, a, self.block(&q, deep - 1, true, n)))
                    }
                    w => {
                        let n = self.r.n(5) + 2;
                        let mut b = self.block(&h, deep - 1, true, n);
                        let how = ["while c() {", "for i in 0..2 {", "loop {"][w as usize % 3];
                        // One without an end has a break.
                        if how == "loop {" { b.insert(if self.r.yes(50) || matches!(b.last(), Some(Do::Break | Do::Continue)) { 0 } else { b.len() }, Do::If(vec![Do::Break], vec![])) }
                        out.push(Do::Loop(how, b))
                    }
                },
                _ => {}
            }
            if turns && self.r.yes(10) { out.push(if self.r.yes(50) { Do::Break } else { Do::Continue }); return out }
        }
        out
    }
}
/// Nobody gets behind it.
fn ends(b: &[Do]) -> bool {
    match b.last() { Some(Do::Break | Do::Continue) => true, Some(Do::If(a, b)) => ends(a) && ends(b), Some(Do::Block(b)) => ends(b), _ => false }
}
/// Without what nobody gets to.
fn trim(b: Vec<Do>) -> Vec<Do> {
    let mut o = vec![];
    for d in b {
        o.push(match d { Do::If(a, b) => Do::If(trim(a), trim(b)), Do::Block(b) => Do::Block(trim(b)), Do::Loop(h, b) => Do::Loop(h, trim(b)), Do::Each(x, a, b) => Do::Each(x, a, trim(b)), d => d });
        if ends(&o) { break }
    }
    o
}
fn from(f: &From) -> String {
    match f { From::Text => "\"ab\"".into(), From::Array(n) => format!("{n}[..]"), From::Var(n) => n.clone(), From::Tail(n) => format!("tail({n})"), From::Field(n) => format!("{n}.v"), From::Elem(n) => format!("{n}[0]") }
}
fn write(b: &[Do], ind: usize, o: &mut String) {
    let t = " ".repeat(ind);
    for d in b {
        match d {
            Do::Array(n) => *o += &format!("{t}var {n}: [4]u8\n{t}{n}[0] = 1\n"),
            Do::Var(n, e) => *o += &format!("{t}var {n}: []u8 = {}\n", from(e)),
            Do::Struct(n, e) => *o += &format!("{t}var {n} = S({}, 1)\n", from(e)),
            Do::Many(n, e) => *o += &format!("{t}var {n}: [1][]u8\n{t}{n}[0] = {}\n", from(e)),
            Do::Pointer(n, s) => *o += &format!("{t}let {n} = &{s}\n"),
            Do::Set(n, e) => *o += &format!("{t}{n} = {}\n", from(e)),
            Do::SetField(n, e) => *o += &format!("{t}{n}.v = {}\n", from(e)),
            Do::SetElem(n, e) => *o += &format!("{t}{n}[0] = {}\n", from(e)),
            Do::Use(e) => *o += &format!("{t}use_({})\n", from(e)),
            Do::If(a, b) => { *o += &format!("{t}if c() {{\n"); write(a, ind + 1, o); if !b.is_empty() { *o += &format!("{t}}} else {{\n"); write(b, ind + 1, o) } *o += &format!("{t}}}\n") }
            Do::Block(b) => { *o += &format!("{t}{{\n"); write(b, ind + 1, o); *o += &format!("{t}}}\n") }
            Do::Loop(h, b) => { *o += &format!("{t}{h}\n"); write(b, ind + 1, o); *o += &format!("{t}}}\n") }
            Do::Each(x, a, b) => { *o += &format!("{t}for {x} in {a} {{\n"); write(b, ind + 1, o); *o += &format!("{t}}}\n") }
            Do::Break => *o += &format!("{t}break\n"),
            Do::Continue => *o += &format!("{t}continue\n"),
        }
    }
}
/// The arrays each variable may look at, and whether these are gone by then; none when nobody gets there.
type State = Option<BTreeMap<String, BTreeSet<(String, bool)>>>;
/// What a loop still needs: who left it, who began the next turn, and the names that go with that.
type Turn = (State, State, Vec<BTreeSet<String>>);
struct Follow { coarse: bool, bad: bool, gray: bool, to: BTreeMap<String, String> }
impl Follow {
    fn at(&self, n: &str) -> String { self.to.get(n).cloned().unwrap_or(n.into()) }
    fn value(&mut self, f: &From, s: &BTreeMap<String, BTreeSet<(String, bool)>>) -> BTreeSet<(String, bool)> {
        match f {
            From::Text => [].into(),
            From::Array(n) => [(n.clone(), false)].into(),
            From::Var(n) | From::Tail(n) | From::Field(n) | From::Elem(n) => { let v = s.get(&self.at(n)).cloned().unwrap_or_default(); self.gray |= v.iter().any(|o| o.1); v }
        }
    }
    fn both(a: State, b: State) -> State {
        let (Some(mut a), Some(b)) = (a.clone(), b.clone()) else { return a.or(b) };
        for (k, v) in b { a.entry(k).or_default().extend(v) }
        Some(a)
    }
    fn gone(s: State, names: &BTreeSet<String>) -> State {
        Some(s?.into_iter().filter(|x| !names.contains(&x.0)).map(|(k, v)| (k, v.into_iter().map(|(o, g)| { let g = g || names.contains(&o); (o, g) }).collect())).collect())
    }
    fn block(&mut self, b: &[Do], s: State, turn: &mut Turn) -> State {
        let (mut s, mut mine) = (s, BTreeSet::new());
        turn.2.push(BTreeSet::new());
        for d in b {
            let Some(mut st) = s.clone() else { break };
            match d {
                Do::Array(n) => { mine.insert(n.clone()); }
                Do::Var(n, e) | Do::Struct(n, e) | Do::Many(n, e) => { let v = self.value(e, &st); st.insert(n.clone(), v); mine.insert(n.clone()); }
                Do::Pointer(n, y) => { self.to.insert(n.clone(), y.clone()); }
                Do::Set(n, e) | Do::SetField(n, e) | Do::SetElem(n, e) => {
                    let (y, mut v) = (self.at(n), self.value(e, &st));
                    // What a field or an element had may stay, for who does not look closely.
                    if self.coarse && (!matches!(d, Do::Set(..)) || y != *n) {
                        let had = st.get(&y).cloned().unwrap_or_default();
                        self.gray |= had.iter().any(|o| o.1);
                        v.extend(had)
                    }
                    st.insert(y, v);
                }
                Do::Use(e) => self.bad |= self.value(e, &st).iter().any(|o| o.1),
                _ => {}
            }
            *turn.2.last_mut().unwrap() = mine.clone();
            s = match d {
                Do::If(a, b) => { let a = self.block(a, Some(st.clone()), turn); let b = self.block(b, Some(st), turn); Self::both(a, b) }
                Do::Block(b) => self.block(b, Some(st), turn),
                Do::Break | Do::Continue => {
                    let left = Self::gone(Some(st), &turn.2.iter().flatten().cloned().collect());
                    let to = if matches!(d, Do::Break) { &mut turn.0 } else { &mut turn.1 };
                    *to = Self::both(to.take(), left);
                    None
                }
                Do::Loop(_, body) | Do::Each(_, _, body) => {
                    let (mut head, mut out) = (Some(st), None);
                    loop {
                        let (mut t, mut h) = ((None, None, vec![]), head.clone().unwrap());
                        if let Do::Each(x, a, _) = d { let v = h.get(a).cloned().unwrap_or_default(); h.insert(x.clone(), v); }
                        let end = self.block(body, Some(h), &mut t);
                        out = Self::both(out, t.0);
                        let next = Self::both(head.clone(), Self::both(end, t.1));
                        if next == head { break }
                        head = next
                    }
                    let mut s = Self::both(out, if matches!(d, Do::Loop("loop {", _)) { None } else { head });
                    if let (Do::Each(x, ..), Some(s)) = (d, &mut s) { s.remove(x); }
                    s
                }
                _ => Some(st),
            }
        }
        turn.2.pop();
        Self::gone(s, &mine)
    }
}
/// What both compilers have to say about it.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Want { Refused, Taken, Either }
/// A program, and whether on some way through it a slice is used when its array is gone.
pub fn views(k: u64) -> (String, Want) {
    let mut m = Make { r: Rng(k.wrapping_mul(0xD1B5_4A32_D192_ED03) | 1), count: 0 };
    let n = m.r.n(9) + 6;
    let b = trim(m.block(&Views::default(), 3, false, n));
    let mut src = format!("{TOP}fn main() {{\n");
    write(&b, 1, &mut src);
    src += "}\n";
    let [e, c] = [false, true].map(|coarse| { let mut f = Follow { coarse, bad: false, gray: false, to: BTreeMap::new() }; f.block(&b, Some(BTreeMap::new()), &mut (None, None, vec![])); f });
    // A compiler may be careful: it need not know that a value put into a field took the place of the one before.
    (src, if e.bad { Want::Refused } else if c.bad || c.gray { Want::Either } else { Want::Taken })
}
