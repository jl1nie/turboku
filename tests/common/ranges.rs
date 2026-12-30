//! Programs made by chance that are full of indexes, inside and outside.
use std::fmt::Write;

struct Rng(u64);
impl Rng {
    fn n(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % n
    }
    fn of<'a>(&mut self, l: &[&'a str]) -> &'a str {
        l[self.n(l.len() as u64) as usize]
    }
}
/// Variables: a, b, c of one byte, i, j, k of two, m, n with a sign; r is an array, s and t are
/// slices, l is a list.
struct Made {
    r: Rng,
    out: String,
    deep: usize,
    loops: usize,
    fixed: Vec<String>,
}
const NUMBERS: [&str; 12] = ["0", "1", "2", "3", "4", "5", "7", "8", "9", "12", "15", "100"];
impl Made {
    fn var(&mut self, ty: usize) -> String {
        [["a", "b", "c"], ["i", "j", "k"], ["m", "n", "m"], ["x", "y", "x"]][ty][self.r.n(3) as usize].into()
    }
    fn free(&mut self, ty: usize) -> Option<String> {
        let v = self.var(ty);
        (!self.fixed.contains(&v)).then_some(v)
    }
    /// An index or another number of that type: 0 u8, 1 u16, 2 i16, 3 i8.
    fn num(&mut self, ty: usize, deep: u64) -> String {
        let t = ["u8", "u16", "i16", "i8"][ty];
        match self.r.n(if deep == 0 { 5 } else { 12 }) {
            0 => format!("{t}({})", self.r.of(&NUMBERS)),
            1 if ty == 1 => format!("u16({}.len)", self.r.of(&["s", "t"])),
            1 if ty == 0 => "u8(l.len)".into(),
            5 => format!("({} & {})", self.num(ty, deep - 1), self.r.of(&["1", "3", "7", "15"])),
            6 => format!("({} % {})", self.num(ty, deep - 1), self.r.of(&["3", "8", "9", "10"])),
            7 => format!("({} >> {})", self.num(ty, deep - 1), self.r.of(&["1", "2", "3"])),
            8 => format!("({} + {})", self.num(ty, deep - 1), self.r.of(&NUMBERS)),
            9 => format!("({} - {})", self.num(ty, deep - 1), self.r.of(&NUMBERS)),
            10 => {
                let from = self.r.n(4) as usize;
                format!("{t}({})", self.num(from, deep - 1))
            }
            11 => {
                let op = self.r.of(&["+", "-", "*", "&", "|", "/"]);
                let b = self.num(ty, deep - 1);
                if op == "/" { format!("({} / ({b} | 1))", self.num(ty, deep - 1)) } else { format!("({} {op} {b})", self.num(ty, deep - 1)) }
            }
            _ => self.var(ty),
        }
    }
    fn place(&mut self) -> String {
        let ty = self.r.n(4) as usize;
        let d = self.r.n(3);
        let mut i = self.num(ty, d);
        // A number outside is a mistake that the compiler sees.
        if ["(8)", "(9)", "(12)", "(15)", "(100)"].iter().any(|n| i.starts_with('u') | i.starts_with('i') && i.ends_with(n)) {
            i = "7".into()
        }
        format!("{}[{i}]", self.r.of(&["r", "s", "t", "l"]))
    }
    /// A place and what has to be true for it to be inside, nearly always.
    fn guarded(&mut self) -> (String, String) {
        let p = self.r.of(&["r", "s", "t", "l"]);
        let ty = self.r.n(2) as usize;
        let v = self.var(ty);
        let n = if p == "r" { "8".into() } else if ty == 0 { format!("u8({p}.len)") } else { format!("u16({p}.len)") };
        let w = self.var(ty);
        let (i, c) = match self.r.n(11) {
            0 => (format!("{v} - 1"), format!("{v} > 0 && {v} <= {n}")),
            1 => (format!("{v} - 1"), format!("{v} != 0 && {v} <= {n}")),
            2 => (format!("{v} >> 1"), format!("{v} < {n}")),
            3 => (format!("{v} - 2"), format!("{v} >= 2 && {v} < {n}")),
            4 => (format!("({v} + {w}) / 2"), format!("{v} < {n} && {w} < {n}")),
            5 => (v.clone(), format!("{v} < {w} && {w} <= {n}")),
            6 => (format!("{w} - {v}"), format!("{v} <= {w} && {w} < {n}")),
            7 => (format!("{v} % {w}"), format!("{w} != 0 && {w} <= {n}")),
            8 => (format!("{v} & {w}"), format!("!({w} >= {n})")),
            // These may be wrong.
            9 => (format!("{v} + 1"), format!("{v} + 1 < {n}")),
            _ => (v.clone(), if self.r.n(12) == 0 { format!("{v} <= {n}") } else { format!("{v} < {n}") }),
        };
        (format!("{p}[{i}]"), c)
    }
    fn cond(&mut self, deep: u64) -> String {
        if deep > 0 {
            match self.r.n(5) {
                0 => return format!("({} && {})", self.cond(deep - 1), self.cond(deep - 1)),
                1 => return format!("({} || {})", self.cond(deep - 1), self.cond(deep - 1)),
                2 => return format!("!({})", self.cond(deep - 1)),
                _ => (),
            }
        }
        if self.r.n(6) == 0 {
            let (p, c) = self.guarded();
            return format!("({c} && {p} > {})", self.var(0));
        }
        let ty = self.r.n(4) as usize;
        let v = self.var(ty);
        format!("{v} {} {}", self.r.of(&["<", "<=", ">", ">=", "==", "!=", "<", "<"]), self.num(ty, 1))
    }
    fn line(&mut self, s: &str) {
        writeln!(self.out, "{}{s}", "    ".repeat(self.deep)).unwrap()
    }
    fn block(&mut self) {
        self.deep += 1;
        for _ in 0..1 + self.r.n(4) {
            self.stmt()
        }
        self.deep -= 1
    }
    fn stmt(&mut self) {
        let ty = self.r.n(4) as usize;
        match self.r.n(if self.deep > 4 { 8 } else { 14 }) {
            0 | 1 => {
                let (p, c) = if self.r.n(16) == 0 { (self.place(), None) } else { let (p, c) = self.guarded(); (p, Some(c)) };
                let v = self.num(0, 1);
                if self.fixed.iter().any(|f| p.starts_with(f.as_str())) {
                    return;
                }
                let op = self.r.of(&["=", "+=", "^="]);
                self.line(&match c {
                    Some(c) => format!("if {c} {{ {p} {op} {v} }}"),
                    None => format!("{p} {op} {v}"),
                })
            }
            2 | 3 => {
                if self.r.n(16) == 0 {
                    let p = self.place();
                    return self.line(&format!("sum = sum * 3 + u16({p})"));
                }
                let (p, c) = self.guarded();
                self.line(&format!("if {c} {{ sum = sum * 3 + u16({p}) }}"))
            }
            4 => {
                let Some(v) = self.free(ty) else { return };
                let e = self.num(ty, 2);
                self.line(&format!("{v} = {e}"))
            }
            5 => {
                let Some(v) = self.free(ty) else { return };
                let op = self.r.of(&["+=", "-="]);
                let n = self.r.of(&["1", "1", "1", "2", "3"]);
                self.line(&format!("{v} {op} {n}"))
            }
            6 => {
                let (to, from) = self.r.of(&["s s", "s q", "t t", "t p"]).split_once(' ').unwrap();
                let sure = self.r.n(12) != 0;
                let end = |m: &mut Self| match (sure, m.r.n(2)) {
                    (_, 0) => String::new(),
                    (true, _) => m.var(1),
                    _ => m.num(1, 1),
                };
                let (hi, lo) = (end(self), end(self));
                let c = match (sure, lo.is_empty(), hi.is_empty()) {
                    (false, ..) | (_, true, true) => "true".into(),
                    (_, false, true) => format!("{lo} <= u16({from}.len)"),
                    (_, true, false) => format!("{hi} <= u16({from}.len)"),
                    _ => format!("{lo} <= {hi} && {hi} <= u16({from}.len)"),
                };
                if !self.fixed.contains(&to.to_string()) {
                    self.line(&format!("if {c} {{ {to} = {from}[{lo}..{hi}] }}"))
                }
            }
            7 => {
                let e = self.num(0, 1);
                let s = self.r.of(&["if l.len < 9 { l.push(E) }", "l.clear()", "if let Some(v) = l.pop() { a = v }"]).replace('E', &e);
                if s.contains("a =") && self.fixed.contains(&"a".to_string()) { return }
                self.line(&s)
            }
            8 | 9 => {
                let c = self.cond(2);
                self.line(&format!("if {c} {{"));
                self.block();
                if self.r.n(2) == 0 {
                    self.line("} else {");
                    self.block()
                }
                self.line("}")
            }
            10 | 11 => {
                self.loops += 1;
                let c = self.cond(1);
                self.line(&format!("while {c} {{"));
                self.deep += 1;
                self.line("turns += 1");
                self.line("if turns > 60 { break }");
                self.deep -= 1;
                self.block();
                if self.r.n(3) == 0 {
                    let c = self.cond(0);
                    self.line(&format!("    if {c} {{ {} }}", self.r.0 % 2).replace("{ 0 }", "{ break }").replace("{ 1 }", "{ continue }"))
                }
                let v = self.var(ty);
                if !self.fixed.contains(&v) {
                    let op = self.r.of(&["+=", "-="]);
                    self.line(&format!("    {v} {op} 1"))
                }
                self.line("}")
            }
            12 => {
                let v = format!("v{}", self.loops);
                self.loops += 1;
                let p = self.r.of(&["r", "s", "t", "l"]);
                let (lo, mut hi) = (self.num(1, 1), self.num(1, 1));
                let sure = self.r.n(12) != 0;
                if sure && self.r.n(4) != 0 {
                    hi = if p == "r" { "8".into() } else { format!("u16({p}.len)") }
                }
                self.line(&format!("for {v} in {lo}..{hi} {{"));
                self.deep += 1;
                self.line("turns += 1");
                self.line("if turns > 60 { break }");
                let (d, c) = [("", ""), (" + 1", " + 1"), (" - 1", " - 1"), (" >> 1", "")][if sure { self.r.n(2) as usize * 3 } else { self.r.n(4) as usize }];
                let n = if p == "r" { "8".into() } else { format!("u16({p}.len)") };
                if hi == n || !sure {
                    self.line(&format!("sum = sum * 3 + u16({p}[{v}{d}])"))
                } else {
                    self.line(&format!("if {v}{c} < {n} {{ sum = sum * 3 + u16({p}[{v}{d}]) }}"))
                }
                self.deep -= 1;
                self.block();
                self.line("}")
            }
            _ => {
                let p = self.r.of(&["s", "t"]);
                let (was, v) = (self.fixed.len(), format!("v{}", self.loops));
                self.loops += 1;
                self.fixed.push(p.into());
                self.line(&format!("for {v} in {p} {{"));
                self.deep += 1;
                self.line("turns += 1");
                self.line("if turns > 60 { break }");
                self.line(&format!("sum += u16({v})"));
                self.deep -= 1;
                self.block();
                self.fixed.truncate(was);
                self.line("}")
            }
        }
    }
}
pub fn program(seed: u64) -> String {
    let mut m = Made { r: Rng(seed * 0x9E37_79B9_7F4A_7C15 | 1), out: String::new(), deep: 1, loops: 0, fixed: vec![] };
    for _ in 0..7 {
        m.r.n(2);
    }
    let start: Vec<u64> = (0..10).map(|_| m.r.n(10)).collect();
    for _ in 0..8 {
        m.stmt()
    }
    let s = &start;
    format!(
        "use con\nvar sum: u16\nvar turns: u16\nlet first: [8]u8 = [3, 1, 4, 1, 5, 9, 2, 6]\nfn work(q: []mut u8, p: []mut u8) {{\n    var r: [8]u8\n    for z in 0..8 {{ r[z] = first[z] }}\n    var l: [..9]u8 = []\n    l.push(2)\n    l.push(7)\n    l.push(1)\n    var s = q\n    var t: []mut u8 = p[2..6]\n    \
         var a: u8 = {}\n    var b: u8 = {}\n    var c: u8 = {}\n    var i: u16 = {}\n    var j: u16 = {}\n    var k: u16 = {}\n    var m: i16 = {}\n    var n: i16 = {} - 3\n    var x: i8 = {}\n    var y: i8 = {} - 2\n{}    \
         for z in r {{ sum = sum * 5 + u16(z) }}\n    sum += u16(a) + i + u16(m) + u16(x)\n}}\nfn main() {{\n    var g: [10]u8\n    for z in 0..10 {{ g[z] = z + 1 }}\n    var h: [7]u8\n    for z in 0..7 {{ h[z] = z * 5 }}\n    work(&g, &h)\n    for z in h {{ sum = sum * 7 + u16(z) }}\n    for z in g {{ sum = sum * 7 + u16(z) }}\n    con.putn(sum)\n}}\n",
        s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7], s[8], s[9], m.out
    )
}

/// Bodies of `fn f(s: []mut u8, n: usize, k: i8) -> u8`, called with 5 elements, 5 and -1: they stop.
#[allow(dead_code)]
pub const STOP: &[&str] = &[
    "return s[n]", "return s[5]", "s[n] = 1\n return 0", "s[n] += 1\n return 0", "return s[k]", "return s[u8(k)]", "return a[n + 3]", "return a[k]", "a[usize(k)] = 1\n return 0",
    "return s[2..n + 1][0]", "return s[n..][0]", "return s[3..2 + (n & 1) - 1][0]", "let t = s[n + 1..]\n return u8(t.len)", "let t = s[..n + 1]\n return u8(t.len)",
    "let t = a[..n + 4]\n return u8(t.len)", "return s[..0][0]", "return \"abc\"[n]", "let p = &s[n]\n return p.*", "var l: [..4]u8 = []\n l.push(1)\n return l[1]",
    "var l: [..4]u8 = []\n l.push(1)\n l.clear()\n return l[0]", "return big[k]", "return big[n + 195]", "return wide[n * 60]", "return s[n - 6]",
    "var i = n\n while i <= s.len { i += 1\n s[i - 1] = 0 }\n return 0", "for i in 0..s.len { s[i + 1] = 0 }\n return 0", "for i in 0..s.len { s[i - 1] = 0 }\n return 0",
    "var i: usize = 0\n while i < s.len { if s[i] == 5 { i += 2 }\n s[i] = 3\n i += 1 }\n return 0", "var i = n\n loop { i -= 1\n s[i] = 0 }\n return 0",
    "var t = s[..]\n if n <= t.len { t = t[1..]\n return t[n - 1] }\n return 0", "return ps[n % 3].y[n - 1]", "return s[n % 6]", "return s[(n & 7)]", "var i: u8 = 250\n while i > 9 { i += 1\n a[i & 7] = 0\n s[i] = 0 }\n return 0",
    "match n { 5 => return s[n], _ => { } }\n return 0", "if n != s.len || k < 0 { return s[n] }\n return 0",
    "if n <= s.len { return s[(n - 1) / usize(k + 1)] }\n return 0", "return s[..n - 5][n % (n - 5)]", "var i = n + 3\n return a[i + { i = 0\n 0 }]", "var i = k + 1\n if i < { i = 20\n 8 } { return a[i] }\n return 0",
];
/// Here nothing is left to check, and the numbers they give.
#[allow(dead_code)]
pub const GONE: &[(&str, u8)] = &[
    ("var t: u8 = 0\n for i in 0..s.len { t += s[i] }\n return t", 15), ("var t: u8 = 0\n for i in 0..8 { t += a[i] }\n return t", 36), ("var t: u8 = 0\n var i: usize = 0\n while i < s.len { t += s[i]\n i += 1 }\n return t", 15),
    ("var t: u8 = 0\n for x in s { t += x }\n return t", 15), ("return a[n & 7]", 6), ("return a[n % 8]", 6), ("return a[u8(k) >> 5]", 8), ("return \"abc\"[1]", 98), ("if n < 8 { return a[n] }\n return 0", 6),
    ("if n >= 8 { return 0 }\n return a[n]", 6), ("if n > 7 || n == 0 { return 0 }\n return a[n - 1]", 5), ("if n != 0 && n <= s.len { return s[n - 1] }\n return 0", 5), ("var i = s.len\n var t: u8 = 0\n while i != 0 { i -= 1\n t += s[i] }\n return t", 15),
    ("for i in 1..8 { let x = a[i]\n var j = u8(i)\n while j > 0 && a[j - 1] < x { a[j] = a[j - 1]\n j -= 1 }\n a[j] = x }\n return a[0]", 8),
    ("var lo: u8 = 0\n var hi: u8 = 8\n while lo < hi { let m = (lo + hi) / 2\n if a[m] < 5 { lo = m + 1 } else { hi = m } }\n return lo", 4),
    ("if n < s.len { return 0 }\n return u8(s[..].len)", 5), ("if k >= 0 && k < 8 { return a[k] }\n return 9", 9), ("if n <= s.len { let t = s[n..]\n return u8(t.len) }\n return 7", 0), ("return a[1..4][0] + u8(a[..].len)", 10),
    ("if s.len < 4 { return 0 }\n return s[3] + s[0] + s[..2][1]", 7), ("var t: u8 = 0\n for i in 0..4 { for j in 0..2 { t += a[i * 2 + j] } }\n return t", 36), ("if n < s.len { s[n] = 0 }\n var i: u8 = 7\n loop { a[i] = i\n if i == 0 { break }\n i -= 1 }\n return a[7]", 7),
    ("let i = min(s.len, 3)\n var b: [4]u8\n for j in 0..i { b[j] = s[j] }\n b[i] = 9\n return b[0] + b[3] + u8(i)", 13), ("var at = n\n for x in s { if at >= 8 { return 7 }\n a[at] = x\n at += 1 }\n return a[0]", 7),
    ("var at: usize = 0\n var t: u8 = 0\n for x in a[..] { if at >= s.len || s[at] != x { t += 1 }\n at += 1 }\n for x in s { t += x }\n return t", 18),
    ("if s.len == 0 { return 0 }\n return s[n % s.len]", 1), ("if k != 0 && n < 8 { return a[n / 3] }\n return 9", 2), ("let t = a[..5]\n return t[n % t.len]", 1), ("var d = n - 4\n if d > 0 && n < 8 { return a[n / d] }\n return 0", 6),
];
#[allow(dead_code)]
pub fn small(body: &str) -> String {
    format!(
        "var a: [8]u8 = [1, 2, 3, 4, 5, 6, 7, 8]\nvar big: [200]u8\nvar wide: [300]u8\nstruct P {{ x: u8, y: [4]u8 }}\nvar ps: [3]P\n\
         fn f(s: []mut u8, n: usize, k: i8) -> u8 {{\n {body}\n}}\nfn main() -> u8 {{\n var b: [5]u8\n for i in 0..5 {{ b[i] = i + 1 }}\n return f(&b, 5, -1)\n}}\n"
    )
}
/// Whether a program has a check left in it.
#[allow(dead_code)]
pub fn checks(code: &[u8]) -> bool {
    code.windows(12).any(|w| w == b"index out of")
}
/// Functions that call each other and themselves with numbers and slices made from their own;
/// `pub` functions may be among them. What a parameter can be follows from all the calls.
#[allow(dead_code)]
pub fn calling(seed: u64) -> String {
    let mut r = Rng(seed * 0x9E37_79B9_7F4A_7C15 | 1);
    for _ in 0..7 {
        r.n(2);
    }
    let types: Vec<[&str; 2]> = (0..3).map(|_| [r.of(&["u8", "u8", "u16", "i8", "i16"]), r.of(&["u8", "u16", "u16", "i16"])]).collect();
    fn value(r: &mut Rng, t: &str, own: &[&str; 2]) -> String {
        let (v, vt) = [("i", own[0]), ("j", own[1])][r.n(2) as usize];
        let v = if vt == t { v.to_string() } else { format!("{t}({v})") };
        match r.n(10) {
            0 | 1 => r.of(&["0", "1", "2", "3", "5", "7", "8"]).into(),
            2 | 3 => format!("{v} + 1"),
            4 => format!("{v} - 1"),
            5 => format!("({v} & 7)"),
            6 => format!("{v} >> 1"),
            7 => format!("{v} + {}", r.of(&["2", "3"])),
            _ => v,
        }
    }
    fn part(r: &mut Rng) -> &'static str {
        r.of(&["s", "s", "&a", "a[..]", "a[2..6]", "if1", "a[1..]"])
    }
    let mut out = String::from("use con\nvar a: [8]u8 = [3, 1, 4, 1, 5, 9, 2, 6]\nvar sum: u16\n");
    for (n, own) in types.iter().enumerate() {
        let [ti, tj] = own;
        writeln!(out, "{}fn f{n}(i: {ti}, j: {tj}, s: []u8, deep: u8) {{\n    if deep == 0 {{ return }}", if r.n(5) == 0 { "pub " } else { "" }).unwrap();
        let stop = r.of(&["i == 8", "i >= 8", "i > 7", "i == 7", "j == 8", "j >= 5", "s.len == 0", "s.len < 3", "i == 3 || j == 8", "j > i_"]).replace("i_", &if ti == tj { "i".into() } else { format!("{tj}(i)") });
        writeln!(out, "    if {stop} {{ return }}").unwrap();
        for _ in 0..2 + r.n(3) {
            let mut line = match r.n(5) {
                0 | 1 => {
                    let p = r.of(&["a", "a", "s"]);
                    let i = value(&mut r, "u16", own);
                    let i = if i.parse::<u16>().is_ok_and(|n| n > 7) { "7".into() } else { i };
                    format!("sum = sum * 3 + u16({p}[{i}])")
                }
                _ => {
                    let g = r.n(3) as usize;
                    let (x, y) = (value(&mut r, types[g][0], own), value(&mut r, types[g][1], own));
                    let p = part(&mut r);
                    if p == "if1" { format!("if s.len != 0 {{ f{g}({x}, {y}, s[1..], deep - 1) }}") } else { format!("f{g}({x}, {y}, {p}, deep - 1)") }
                }
            };
            line = match r.n(6) {
                0 => format!("if i < 8 {{ {line} }}"),
                1 => format!("if j < 8 && j >= 0 {{ {line} }}"),
                2 => format!("if i != 0 {{ {line} }}"),
                3 => format!("each(&a, |c| {{ if c == 9 {{ {line} }} }})"),
                _ => line,
            };
            writeln!(out, "    {line}").unwrap()
        }
        out += "}\n"
    }
    out += "fn each(s: []u8, g: &fn(u8)) { for c in s { g(c) } }\n";
    out += "fn main() {\n";
    for _ in 0..1 + r.n(3) {
        let g = r.n(3);
        writeln!(out, "    f{g}({}, {}, {}, 4)", r.n(8), r.n(8), r.of(&["&a", "a[2..6]", "a[..5]"])).unwrap()
    }
    out + "    con.putn(sum)\n}\n"
}
