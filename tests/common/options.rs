//! Programs with things that may be missing or fail: Option, `if let`, `let else`, `?`, Error,
//! and with print and format.
use super::programs::Rng;
use std::fmt::Write;

pub fn samples() -> Vec<(String, String, String)> {
    let d = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/options");
    let mut v: Vec<_> = std::fs::read_dir(d).unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|e| e == "ku")).collect();
    v.sort();
    v.into_iter().map(|p| (p.file_stem().unwrap().to_str().unwrap().into(), std::fs::read_to_string(&p).unwrap(), std::fs::read_to_string(p.with_extension("want")).unwrap_or_default())).collect()
}
/// What stands before each of the wrong programs.
pub const PRE: &str = "use con\nstruct S { a: u8, p: *u8 }\nenum E { A, B }\nown struct F { n: u8 } drop end\nfn end(f: F) { let F(_) = f }\nfn opt(n: u8) -> Option<u8> { if n == 0 { return None }\n return Some(n) }\nfn res(n: u8) -> Result<u8, u8> { return Ok(n) }\nfn txt() -> Result<u8, *u8> { return Ok(1) }\nfn err() -> Result<u8, Error> { return Ok(1) }\nfn own_() -> Option<F> { return None }\nfn eat(f: F, n: u8) -> u8 { let F(k) = f\n return k + n }\nfn eat2(n: u8, f: F) -> u8 { return eat(f, n) }\nvar b: [8]u8\nvar g: u8\nlet mut last: []u8 = \"\"\nvar where: Option<*u8>\n";
/// Bodies, what the function around them gives back, and a part of what is said.
pub const WRONG: &[(&str, &str, &str)] = &[
    ("let p: *u8 = null", "", "there is no null"),
    ("var p: *u8", "", "needs a value"),
    ("var s: S", "", "holds pointers"),
    ("var a: [3]*u8", "", "holds pointers"),
    ("let p = 0 as *u8", "", "address 0"),
    ("let q: Option<*u8> = None\n let p = q as *u8", "", "None"),
    ("let q: Option<*u8> = Some(&g as *u8)\n g = q.*", "", "works on pointers"),
    ("if let Some(x) = g { }", "", "enum"),
    ("if let Some(x) = opt(1) { }\n g = x", "", "not defined"),
    ("let Some(x) = opt(1) else { g = 1 }", "", "must leave"),
    ("let Some(x) = opt(1)\n g = x", "", "behind it"),
    ("g = opt(1)? + 1", "", "returns nothing"),
    ("g = opt(1)?\n return Ok(1)", "Result<u8, u8>", "? returns None"),
    ("g = res(1)?\n return Some(1)", "Option<u8>", "? returns Err(u8)"),
    ("g = g?\n return Some(1)", "Option<u8>", "enum"),
    ("g = txt()?\n return Ok(1)", "Result<u8, Error>", "does not become an Error"),
    ("return Err(Error(\"a\", \"b\"))", "Result<u8, Error>", ""),
    ("return Err(Error(\"a\", 1, 2))", "Result<u8, Error>", ""),
    ("return Err(Error())", "Result<u8, Error>", ""),
    ("g = opt(1)?\n return Ok(1)", "Result<u8, Error>", "None says nothing"),
    ("g = opt(1)? \"no\"\n return Some(1)", "Option<u8>", "a text behind ?"),
    ("g = res(1)? \"no\"\n return Ok(1)", "Result<u8, u8>", "a text behind ?"),
    ("print(\"{h}\")", "", "'h' is not defined"),
    ("print(\"{g\")", "", "ends inside a value"),
    ("print(\"{g\\n\")", "", "ends with a }"),
    ("print(\"g}\")", "", "a } on its own"),
    ("print(\"{g:q}\")", "", "behind the :"),
    ("print(\"{g:41}\")", "", "at most 40"),
    ("print(\"{g:x\")", "", "behind the :"),
    ("print(\"{}\")", "", "expected"),
    ("print(\"{g g}\")", "", "expected '}'"),
    ("print(\"{&g}{&b}\")", "", "cannot be written"),
    ("print(\"{A}\")", "", "cannot be written"),
    ("print(\"{b[..]:X}\")", "", "for integers"),
    ("print(\"{g == 1:c}\")", "", "for integers"),
    ("print(g)", "", "text with the values"),
    ("format(\"{g}\")", "", "expected"),
    ("let t = format(&mut g, \"{g}\")", "", "expected []mut u8"),
    ("var a: [3]u8\n return a[..]", "[]u8", "this leads to 'a', which is gone after the return"),
    ("var a: [3]u8\n let s = a[1..]\n return s", "[]u8", "this leads to 'a', which is gone after the return"),
    ("var a: [8]u8\n return format(&mut a, \"{g}\")", "[]u8", "this leads to 'a', which is gone after the return"),
    ("var a: [8]u8\n last = &a", "", "a global would keep a view of 'a'"),
];
/// Right: what a pointer leads to is for `unsafe` to know.
pub const RIGHT: &[(&str, &str)] = &[
    ("let n: u8 = 1\n return &n as *u8", "*u8"),
    ("let n: u8 = 1\n return Some(&n as *u8)", "Option<*u8>"),
    ("let n: u8 = 1\n where = Some(&n as *u8)", ""),
];
pub fn wrong(body: &str, ret: &str) -> String {
    let main = if ret.is_empty() { "try_()" } else { "let _ = try_()" };
    format!("{PRE}fn try_(){} {{ {body} }}\nfn main() {{ {main} }}\n", if ret.is_empty() { String::new() } else { format!(" -> {ret}") })
}

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Opt,
    Num,
    Err,
}
enum Do {
    /// if (x + k) % m == 0 { return a failure }: its number or text.
    Fail(u16, u16, u16),
    /// let v = f(x + k)?, with this text behind it.
    Try(usize, u16, Option<u16>),
    /// if let Some(v) = f(x + k) { acc ^= v } else { acc += k }
    If(usize, u16),
    /// let Some(v) = f(x + k) else { return a failure }
    Else(usize, u16, u16),
}
struct Fun {
    kind: Kind,
    ty: usize,
    does: Vec<Do>,
}
const TYPES: [(&str, u32); 4] = [("u8", 0xff), ("u16", 0xffff), ("i16", 0xffff), ("u32", 0xffffffff)];
/// What it gives: a value, or a number or a text.
type Gives = Result<u32, u16>;
fn call(all: &[Fun], f: usize, x: u16, number: &mut u16) -> Gives {
    let fun = &all[f];
    let mut acc = x;
    let fail = |n: u16, number: &mut u16| -> Gives {
        if fun.kind == Kind::Err {
            *number = 0
        }
        Err(if fun.kind == Kind::Num { n & 255 } else { n })
    };
    for d in &fun.does {
        match *d {
            Do::Fail(k, m, n) => {
                if x.wrapping_add(k) % m == 0 {
                    return fail(n, number);
                }
            }
            Do::Try(g, k, text) => match call(all, g, x.wrapping_add(k), number) {
                Ok(v) => acc = acc.wrapping_mul(3) ^ v as u16,
                Err(n) => {
                    if fun.kind == Kind::Err {
                        match all[g].kind {
                            Kind::Num => *number = n,
                            Kind::Opt => *number = 0,
                            Kind::Err => (),
                        }
                        return Err(text.unwrap_or(if all[g].kind == Kind::Err { n } else { 0 }));
                    }
                    return Err(n);
                }
            },
            Do::If(g, k) => match call(all, g, x.wrapping_add(k), number) {
                Ok(v) => acc ^= v as u16,
                Err(_) => acc = acc.wrapping_add(k),
            },
            Do::Else(g, k, n) => match call(all, g, x.wrapping_add(k), number) {
                Ok(v) => acc = acc.wrapping_add(v as u16),
                Err(_) => return fail(n, number),
            },
        }
    }
    Ok(match fun.ty {
        3 => acc as u32 * 70001,
        t => acc as u32 & TYPES[t].1,
    })
}
/// Functions that may fail and call each other, and what they print.
pub fn failing(seed: u64) -> (String, String) {
    let mut r = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    let mut all: Vec<Fun> = vec![];
    let mut s = String::from("use con\n");
    for i in 0..3 + r.n(5) as usize {
        let kind = [Kind::Opt, Kind::Num, Kind::Err, Kind::Err][r.n(4) as usize];
        let ty = r.n(4) as usize;
        let mut does = vec![];
        for _ in 0..1 + r.n(4) {
            let k = r.n(40) as u16;
            let n = 1 + r.n(200) as u16;
            let g = if i == 0 { 0 } else { r.n(i as u64) as usize };
            let fits = i > 0 && (all[g].kind == kind || kind == Kind::Err);
            does.push(match r.n(5) {
                1 | 2 if fits => Do::Try(g, k, if kind == Kind::Err && (all[g].kind == Kind::Opt || r.yes(40)) { Some(n) } else { None }),
                3 if i > 0 => Do::If(g, k),
                4 if i > 0 => Do::Else(g, k, n),
                _ => Do::Fail(k, 2 + r.n(9) as u16, n),
            })
        }
        let out = |kind: Kind, t: &str| match kind {
            Kind::Opt => format!("Option<{t}>"),
            Kind::Num => format!("Result<{t}, u8>"),
            Kind::Err => format!("Result<{t}, Error>"),
        };
        let back = |n: u16| match kind {
            Kind::Opt => "return None".into(),
            Kind::Num => format!("return Err({n})"),
            Kind::Err => format!("return Err(Error(\"t{n}\"))"),
        };
        let yes = |g: usize, all: &[Fun]| if all[g].kind == Kind::Opt { "Some" } else { "Ok" };
        writeln!(s, "fn f{i}(x: u16) -> {} {{\n    var acc = x", out(kind, TYPES[ty].0)).unwrap();
        for (j, d) in does.iter().enumerate() {
            match d {
                Do::Fail(k, m, n) => writeln!(s, "    if (x + {k}) % {m} == 0 {{ {} }}", back(*n)),
                Do::Try(g, k, None) if j % 2 == 0 => writeln!(s, "    acc = (acc * 3) ^ u16(f{g}(x + {k})?)"),
                Do::Try(g, k, t) => writeln!(s, "    let v{j} = f{g}(x + {k})?{}\n    acc = (acc * 3) ^ u16(v{j})", t.map(|n| format!(" \"t{n}\"")).unwrap_or_default()),
                Do::If(g, k) => writeln!(s, "    if let {}(v) = f{g}(x + {k}) {{ acc ^= u16(v) }} else {{ acc += {k} }}", yes(*g, &all)),
                Do::Else(g, k, n) => writeln!(s, "    let {}(v{j}) = f{g}(x + {k}) else {{ {} }}\n    acc += u16(v{j})", yes(*g, &all), back(*n)),
            }
            .unwrap()
        }
        let last = if ty == 3 { "u32(acc) * 70001".into() } else { format!("{}(acc)", TYPES[ty].0) };
        writeln!(s, "    return {}({last})\n}}", if kind == Kind::Opt { "Some" } else { "Ok" }).unwrap();
        all.push(Fun { kind, ty, does })
    }
    let mut want = String::new();
    let mut number = 0;
    s += "fn main() {\n";
    for (i, f) in all.iter().enumerate() {
        writeln!(s, "    for x in 0..12 {{\n        match f{i}(x * 7) {{").unwrap();
        match f.kind {
            Kind::Opt => s += "            Some(v) => print(\"{v} \")\n            None => print(\"none \")\n",
            Kind::Num => s += "            Ok(v) => print(\"{v} \")\n            Err(e) => print(\"e{e} \")\n",
            Kind::Err => s += "            Ok(v) => print(\"{v} \")\n            Err(e) => print(\"{e.text}/{e.code} \")\n",
        }
        s += "        }\n    }\n    con.putc('\\n')\n";
        for x in 0..12 {
            match (call(&all, i, x * 7, &mut number), f.kind) {
                (Ok(v), _) if f.ty == 2 => write!(want, "{} ", v as u16 as i16),
                (Ok(v), _) => write!(want, "{v} "),
                (Err(_), Kind::Opt) => write!(want, "none "),
                (Err(n), Kind::Num) => write!(want, "e{n} "),
                (Err(0), Kind::Err) => write!(want, "error/{number} "),
                (Err(n), Kind::Err) => write!(want, "t{n}/{number} "),
            }
            .unwrap()
        }
        want += "\n"
    }
    (s + "}\n", want)
}
/// Values of all kinds in texts, printed and put into buffers.
pub fn texts(seed: u64) -> (String, String) {
    let mut r = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    let mut s = String::from("use con\nvar room: [60]u8\nfn main() {\n");
    let mut want = String::new();
    // Each variable: its name, its type, and its value.
    let types = [("u8", 8, false), ("i8", 8, true), ("u16", 16, false), ("i16", 16, true), ("u32", 32, false), ("i32", 32, true)];
    let mut vars = vec![];
    for i in 0..8 {
        let (t, bits, signed) = types[r.n(6) as usize];
        let v = match r.n(4) {
            0 => 0,
            1 => (1i64 << (bits - signed as i64)) - 1,
            2 if signed => -(1i64 << (bits - 1)),
            _ => (r.next() >> 8) as i64 & ((1 << bits) - 1),
        };
        let v = if signed && v >= 1 << (bits - 1) { v - (1 << bits) } else { v };
        writeln!(s, "    let v{i}: {t} = {}", if v < 0 { format!("0 - {}", -v) } else { v.to_string() }.replace("0 - 2147483648", "0 - 2147483647 - 1")).unwrap();
        vars.push((v, bits))
    }
    s += "    let yes = v0 == v0\n    let word = \"word\"\n    let part = \"a longer one\"[2..8]\n";
    let line = |r: &mut Rng, s: &mut String| {
        let mut text = String::new();
        let mut out = String::new();
        for _ in 0..1 + r.n(5) {
            let wide = if r.yes(50) { r.n(14) as usize } else { 0 };
            let w = if wide > 0 { wide.to_string() } else { String::new() };
            match r.n(8) {
                0 => {
                    text += "a{{b}}, ";
                    out += "a{b}, "
                }
                1 => {
                    let (n, v) = [("yes", "true"), ("!yes", "false"), ("word", "word"), ("part", "longer")][r.n(4) as usize];
                    text += &format!("{{{n}{}{w}}}", if wide > 0 { ":" } else { "" });
                    out += &format!("{v:wide$}")
                }
                k => {
                    let i = r.n(8) as usize;
                    let (v, bits) = vars[i];
                    let zero = wide > 0 && r.yes(40);
                    let z = if zero { "0" } else { "" };
                    let hex = k < 4;
                    // x writes small letters, X large ones.
                    let large = v & 1 == 0;
                    let x = if hex && large { format!("{:X}", v & ((1 << bits) - 1)) } else if hex { format!("{:x}", v & ((1 << bits) - 1)) } else { v.unsigned_abs().to_string() };
                    let minus = v < 0 && !hex;
                    let dash = if minus { "-" } else { "" };
                    text += &format!("{{v{i}{}{z}{w}{}}}", if hex || wide > 0 { ":" } else { "" }, if hex && large { "X" } else if hex { "x" } else { "" });
                    out += &if zero { format!("{dash}{x:0>w$}", w = wide.saturating_sub(minus as usize)) } else { format!("{:>wide$}", format!("{dash}{x}")) }
                }
            }
        }
        writeln!(s, "    print(\"{text}\\n\")").unwrap();
        out + "\n"
    };
    for _ in 0..12 {
        want += &line(&mut r, &mut s)
    }
    for i in 0..6 {
        let n = [0, 1, 5, 20, 60][r.n(5) as usize];
        let mut t = String::new();
        let mut out = line(&mut r, &mut t);
        out.pop();
        let text = t.trim().strip_prefix("print(").unwrap().replace("\\n\")", "\")");
        out.truncate(if n > 0 { n - 1 } else { 0 });
        writeln!(s, "    let t{i} = format(&mut room[..{n}], {text}\n    print(\"[{{t{i}}}] {{t{i}.len}}\\n\")").unwrap();
        writeln!(want, "[{out}] {}", out.len()).unwrap()
    }
    (s + "}\n", want)
}
/// Values with an owner in every kind of statement, with a ? anywhere. Each has a number, and
/// `there` knows which exist: one that is dropped twice is told at once, those that are left
/// at the end.
#[allow(dead_code)]
pub fn flights(seed: u64) -> String {
    struct Gen {
        r: Rng,
        out: String,
        /// Variables with a value: an F, or an Option<F>.
        one: Vec<String>,
        maybe: Vec<String>,
        next: u32,
        loops: u32,
    }
    impl Gen {
        fn name(&mut self) -> String {
            self.next += 1;
            format!("v{}", self.next)
        }
        fn line(&mut self, deep: usize, s: &str) {
            self.out.push_str(&"    ".repeat(deep));
            self.out.push_str(s);
            self.out.push('\n')
        }
        fn number(&mut self, deep: u32) -> String {
            match if deep == 0 { self.r.n(3) } else { self.r.n(9) } {
                0 => format!("{}", self.r.n(5)),
                1 => format!("opt({})?", self.r.n(6)),
                2 if !self.one.is_empty() => format!("look(&{})", self.r.of(&self.one).clone()),
                2 => "s".into(),
                3 => format!("({} + {})", self.number(deep - 1), self.number(deep - 1)),
                4 => format!("done({})", self.owned(deep - 1)),
                5 => format!("eat({}, {})", self.owned(deep - 1), self.number(deep - 1)),
                6 => format!("tae({}, {})", self.number(deep - 1), self.owned(deep - 1)),
                7 => format!("both({}, {})", self.owned(deep - 1), self.owned(deep - 1)),
                _ => format!("ends(P({}, {}))", self.owned(deep - 1), self.number(deep - 1)),
            }
        }
        fn owned(&mut self, deep: u32) -> String {
            if !self.one.is_empty() && self.r.yes(45) {
                let k = self.r.n(self.one.len() as u64) as usize;
                return self.one.remove(k);
            }
            match if deep == 0 { self.r.n(2) } else { self.r.n(3) } {
                0 => "mk()".into(),
                1 => format!("may({})?", self.r.n(6)),
                _ => format!("pass({})", self.owned(deep - 1)),
            }
        }
        fn option(&mut self) -> String {
            match self.r.n(4) {
                0 => "none()".into(),
                1 => format!("may({})", self.r.n(3)),
                2 if !self.maybe.is_empty() => {
                    let k = self.r.n(self.maybe.len() as u64) as usize;
                    self.maybe.remove(k)
                }
                _ => format!("Some({})", self.owned(1)),
            }
        }
        fn block(&mut self, deep: usize, n: u64) {
            let (a, b) = (self.one.clone(), self.maybe.clone());
            for _ in 0..n {
                self.stmt(deep)
            }
            self.one.retain(|v| a.contains(v));
            self.maybe.retain(|v| b.contains(v))
        }
        /// Two ways; what one of them has given away is not there behind them.
        fn ways(&mut self, deep: usize, between: &str) {
            let (a, b) = (self.one.clone(), self.maybe.clone());
            let n = self.r.n(3);
            self.block(deep + 1, n);
            self.line(deep, between);
            let (c, d) = (std::mem::replace(&mut self.one, a), std::mem::replace(&mut self.maybe, b));
            let n = self.r.n(3);
            self.block(deep + 1, n);
            self.one.retain(|v| c.contains(v));
            self.maybe.retain(|v| d.contains(v))
        }
        fn stmt(&mut self, deep: usize) {
            let most = if deep > 3 { 12 } else { 21 };
            match self.r.n(most) {
                0 | 1 => {
                    let (e, v) = (self.owned(2), self.name());
                    self.line(deep, &format!("var {v} = {e}"));
                    self.one.push(v)
                }
                2 => {
                    let (e, v) = (self.option(), self.name());
                    self.line(deep, &format!("var {v}: Option<F> = {e}"));
                    self.maybe.push(v)
                }
                3 | 4 => {
                    let e = self.number(2);
                    self.line(deep, &format!("s += {e}"))
                }
                5 if !self.one.is_empty() => {
                    let v = self.r.of(&self.one).clone();
                    let e = self.owned(1);
                    self.line(deep, &format!("{v} = {e}"));
                    if !self.one.contains(&v) {
                        self.one.push(v)
                    }
                }
                6 if !self.maybe.is_empty() => {
                    let v = self.r.of(&self.maybe).clone();
                    let e = self.option();
                    self.line(deep, &format!("{v} = {e}"));
                    if !self.maybe.contains(&v) {
                        self.maybe.push(v)
                    }
                }
                7 => {
                    let e = self.option();
                    self.line(deep, &format!("slot = {e}"))
                }
                8 => {
                    let (k, e) = (self.r.n(3), self.option());
                    self.line(deep, &format!("table[opt({k} + 1)? - 1] = {e}"))
                }
                9 => {
                    let e = self.owned(1);
                    self.line(deep, &format!("pass({e})"))
                }
                10 => {
                    let (e, v, w) = (self.owned(1), self.name(), self.name());
                    let n = self.number(1);
                    if self.r.yes(50) {
                        self.line(deep, &format!("let mut ({v}, {w}) = ({e}, {n})"));
                        self.line(deep, &format!("s += {w}"));
                        self.one.push(v)
                    } else {
                        self.line(deep, &format!("let mut P({v}, {w}) = P({e}, {n})"));
                        self.line(deep, &format!("s += {w} + done({v})"))
                    }
                }
                11 => {
                    let v = self.name();
                    self.line(deep, &format!("var {v}: F"));
                    if self.r.yes(80) {
                        let e = self.owned(1);
                        self.line(deep, &format!("{v} = {e}"));
                        self.one.push(v)
                    }
                }
                12 | 13 => {
                    let n = self.r.n(8);
                    self.line(deep, &format!("if s & 7 < {n} {{"));
                    self.ways(deep, "} else {");
                    self.line(deep, "}")
                }
                14 => {
                    let (e, v) = (self.option(), self.name());
                    if self.r.yes(60) {
                        self.line(deep, &format!("if let Some({v}) = {e} {{"));
                        self.line(deep + 1, &format!("s += done({v})"))
                    } else {
                        self.line(deep, &format!("if let Some({v}) = {e} {{"));
                        self.line(deep + 1, &format!("s += {v}.n"))
                    }
                    self.ways(deep, "} else {");
                    self.line(deep, "}")
                }
                15 => {
                    let e = self.option();
                    let v = self.name();
                    self.line(deep, &format!("match {e} {{"));
                    let how = if self.r.yes(50) { "_" } else { &v };
                    self.line(deep + 1, &format!("Some({how}) => {{"));
                    self.ways(deep + 1, "}\nNone => {");
                    self.line(deep + 1, "}");
                    self.line(deep, "}")
                }
                16 => {
                    let (e, v) = (self.option(), self.name());
                    let how = if self.loops > 0 { *self.r.of(&["return Some(s)", "break", "continue"]) } else { "return None" };
                    self.line(deep, &format!("let mut Some({v}) = {e} else {{ {how} }}"));
                    self.one.push(v)
                }
                20 if !self.maybe.is_empty() => {
                    // Where it is: read, or another one put there. Nobody else touches it meanwhile.
                    let k = self.r.n(self.maybe.len() as u64) as usize;
                    let (o, v) = (self.maybe.remove(k), self.name());
                    if self.r.yes(40) {
                        self.line(deep, &format!("if let Some(ref {v}) = {o} {{"));
                        self.ways(deep, &format!("s += {v}.n\n}} else {{"))
                    } else {
                        self.line(deep, &format!("match {o} {{\nSome(ref mut {v}) => {{"));
                        let e = self.owned(1);
                        self.line(deep + 1, &format!("s += {v}.n"));
                        self.line(deep + 1, &format!("{v}.* = {e}"));
                        self.ways(deep + 1, &format!("s += {v}.n\n}}\nNone => {{"));
                        self.line(deep + 1, "}")
                    }
                    self.line(deep, "}");
                    self.maybe.push(o)
                }
                17 if self.loops > 0 => {
                    let n = self.r.n(8);
                    self.line(deep, &format!("if s & 7 == {n} {{"));
                    let (a, b) = (self.one.clone(), self.maybe.clone());
                    let n = self.r.n(2);
                    self.block(deep + 1, n);
                    if self.r.yes(60) && !self.one.is_empty() {
                        let e = self.owned(0);
                        self.line(deep + 1, &format!("s += done({e})"))
                    }
                    let how = *self.r.of(&["break", "break", "continue", "return Some(s)"]);
                    self.line(deep + 1, how);
                    self.line(deep, "}");
                    (self.one, self.maybe) = (a, b)
                }
                17..=19 => {
                    let v = self.name();
                    let head = match self.r.n(3) {
                        0 => format!("for {v} in 0..{} {{", self.r.n(4)),
                        1 => {
                            self.line(deep, &format!("var {v}: u8 = 0"));
                            format!("while {v} < {} {{", self.r.n(4))
                        }
                        _ => {
                            self.line(deep, &format!("var {v}: u8 = 0"));
                            "loop {".into()
                        }
                    };
                    self.line(deep, &head);
                    if !head.starts_with("for") {
                        self.line(deep + 1, &format!("{v} += 1"))
                    }
                    if head.starts_with("loop") {
                        self.line(deep + 1, &format!("if {v} == 3 {{ break }}"))
                    }
                    self.loops += 1;
                    let n = 1 + self.r.n(3);
                    self.block(deep + 1, n);
                    self.loops -= 1;
                    self.line(deep, "}")
                }
                _ => {
                    let e = self.number(1);
                    self.line(deep, &format!("s += {e}"))
                }
            }
        }
    }
    let mut g = Gen { r: Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) | 1), out: String::new(), one: vec![], maybe: vec![], next: 0, loops: 0 };
    let n = 3 + g.r.n(6);
    g.block(1, n);
    let b = g.out;
    format!("use con
own struct F {{ n: u8 }} drop done
struct P {{ f: F, n: u8 }}
var there: [250]bool
var made: u8
var step: u8
var slot: Option<F>
var table: [3]Option<F>
fn mk() -> F {{
    made += 1
    if made == 250 {{ made = 1 }}
    there[made] = true
    return F(made)
}}
fn done(f: F) -> u8 {{
    let F(n) = f
    if !there[n] {{ print(\"twice \") }}
    there[n] = false
    return n
}}
fn look(f: &F) -> u8 {{
    if !there[f.n] {{ print(\"gone \") }}
    return f.n
}}
// None once in a while.
fn opt(n: u8) -> Option<u8> {{
    step += 1
    if step % 13 == n {{ return None }}
    return Some(n)
}}
fn may(n: u8) -> Option<F> {{
    let Some(_) = opt(n) else {{ return None }}
    return Some(mk())
}}
fn none() -> Option<F> {{ return None }}
fn pass(f: F) -> F {{ return f }}
fn eat(f: F, n: u8) -> u8 {{ return n }}
fn tae(n: u8, f: F) -> u8 {{ return look(&f) + n }}
fn both(a: F, b: F) -> u8 {{ return done(b) * 2 }}
fn ends(p: P) -> u8 {{
    let P(f, n) = p
    return look(&f) + n
}}
fn go(start: u8) -> Option<u8> {{
    var s: u8 = start
{b}    return Some(s)
}}
fn main() {{
    for i in 0..9 {{
        if let Some(n) = go(i) {{ print(\"{{n}} \") }} else {{ print(\"none \") }}
    }}
    slot = None
    for i in 0..3 {{ table[i] = None }}
    var left: u8 = 0
    for t in there {{ if t {{ left += 1 }} }}
    print(\"{{left}}\")
}}
")
}
