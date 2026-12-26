//! Random loops with branches whose variables live only there, and long sums: which variables
//! may share a register, and values worked out one term after the other.
use crate::programs::Rng;

struct Gen {
    r: Rng,
    out: String,
    /// Name, whether it has two bytes, whether it may be set.
    vars: Vec<(String, bool, bool)>,
    n: u32,
    left: i32,
}
impl Gen {
    fn var(&mut self, wide: bool) -> Option<String> {
        let l: Vec<_> = self.vars.iter().filter(|v| v.1 == wide).map(|v| v.0.clone()).collect();
        if l.is_empty() { None } else { Some(l[self.r.n(l.len() as u64) as usize].clone()) }
    }
    fn index(&mut self) -> String {
        let wide = self.r.yes(70);
        match self.var(wide) {
            Some(v) if self.r.yes(30) => format!("({v} + {}) & 15", self.r.n(9)),
            Some(v) => format!("{v} & 15"),
            None => format!("{}", self.r.n(16)),
        }
    }
    fn term(&mut self, wide: bool) -> String {
        match self.r.n(6) {
            0 | 1 => { let i = self.index(); if !wide { format!("a[{i}]") } else if self.r.yes(40) { format!("u16(a[{i}])") } else { format!("w[{i}]") } }
            2 | 3 => self.var(wide).unwrap_or_else(|| "7".into()),
            4 => match self.var(!wide) { Some(v) => format!("{}({v})", if wide { "u16" } else { "u8" }), None => "3".into() },
            _ => format!("{}", self.r.n(if wide { 2000 } else { 256 })),
        }
    }
    fn sum(&mut self, wide: bool) -> String {
        let long = self.r.yes(35);
        let n = if long { 4 + self.r.n(12) } else { self.r.n(4) };
        let mut e = self.term(wide);
        for _ in 0..n {
            let t = if self.r.yes(12) { format!("({} + {})", self.term(wide), self.term(wide)) } else { self.term(wide) };
            e = if long { format!("{e} {} {t}", ["+", "+", "-"][self.r.n(3) as usize]) } else { format!("({e} {} {t})", ["+", "-", "^", "|", "&"][self.r.n(5) as usize]) };
        }
        // Two numbers alone would have no type.
        format!("{}({e})", if wide { "u16" } else { "u8" })
    }
    fn line(&mut self, d: usize, s: &str) {
        self.out += &format!("{}{s}\n", " ".repeat(d + 1))
    }
    fn block(&mut self, d: usize, loops: u32) {
        let was = self.vars.len();
        for _ in 0..1 + self.r.n(5) {
            self.left -= 1;
            if self.left < 0 {
                break;
            }
            let wide = self.r.yes(70);
            self.n += 1;
            let x = format!("v{}", self.n);
            match self.r.n(12) {
                0..=2 => {
                    let e = self.sum(wide);
                    let set = self.r.yes(60);
                    self.line(d, &format!("{} {x}: {} = {e}", if set { "var" } else { "let" }, if wide { "u16" } else { "u8" }));
                    self.vars.push((x, wide, set))
                }
                3 | 4 => {
                    let l: Vec<_> = self.vars.iter().filter(|v| v.2).cloned().collect();
                    if !l.is_empty() {
                        let v = l[self.r.n(l.len() as u64) as usize].clone();
                        let e = self.sum(v.1);
                        self.line(d, &format!("{} = {e}", v.0))
                    }
                }
                5 | 6 => {
                    let (i, e) = (self.index(), self.sum(wide));
                    self.line(d, &format!("{}[{i}] = {e}", if wide { "w" } else { "a" }))
                }
                7 => {
                    let e = self.sum(true);
                    self.line(d, &format!("h = h * 5 + {e}"))
                }
                8 if loops < 3 => {
                    if self.r.yes(50) {
                        let n = 2 + self.r.n(if loops == 0 { 14 } else { 4 });
                        self.line(d, &format!("for {x} in u16(0)..{n} {{"));
                        let k = self.vars.len();
                        self.vars.push((x, true, false));
                        self.block(d + 1, loops + 1);
                        self.vars.truncate(k);
                        self.line(d, "}")
                    } else {
                        let e = self.term(true);
                        self.line(d, &format!("var {x}: u16 = {e} & 7"));
                        let n = 5 + self.r.n(8);
                        self.line(d, &format!("while {x} < {} {{", n));
                        self.vars.push((x.clone(), true, false));
                        self.block(d + 1, loops + 1);
                        let n = 1 + self.r.n(3);
                        self.line(d + 1, &format!("{x} += {}", n));
                        self.line(d, "}")
                    }
                }
                // Set in both branches, needed behind them.
                9 => {
                    self.line(d, &format!("var {x}: {}", if wide { "u16" } else { "u8" }));
                    let c = self.sum(true);
                    let n = 1 + self.r.n(7);
                    self.line(d, &format!("if {c} & {} != 0 {{", n));
                    for k in 0..2 {
                        let e = self.sum(wide);
                        if self.r.yes(50) { self.block(d + 1, loops) }
                        self.line(d + 1, &format!("{x} = {e}"));
                        self.line(d, if k == 0 { "} else {" } else { "}" })
                    }
                    self.vars.push((x, wide, true))
                }
                10 => {
                    let e = self.term(true);
                    self.line(d, &format!("match {e} & 3 {{"));
                    for k in ["0", "2", "_"] {
                        self.line(d + 1, &format!("{k} => {{"));
                        self.block(d + 2, loops);
                        self.line(d + 1, "}")
                    }
                    self.line(d, "}")
                }
                _ => {
                    let (a, b) = (self.sum(wide), self.term(wide));
                    let n = ["<", ">=", "==", "!=", ">"][self.r.n(5) as usize];
                    self.line(d, &format!("if {a} {} {b} {{", n));
                    self.block(d + 1, loops);
                    if self.r.yes(40) {
                        self.line(d, "} else {");
                        self.block(d + 1, loops)
                    }
                    self.line(d, "}")
                }
            }
        }
        // All that the block has is needed at its end, or some of it.
        for k in was..self.vars.len() {
            if self.r.yes(50) {
                let v = self.vars[k].clone();
                self.line(d, &if v.1 { format!("h = h * 3 + {}", v.0) } else { format!("h = h * 3 + u16({})", v.0) })
            }
        }
        self.vars.truncate(was)
    }
}
pub fn program(seed: u64) -> String {
    let mut g = Gen { r: Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1), out: String::new(), vars: vec![], n: 0, left: 26 };
    g.out += "use con\nvar a: [16]u8\nvar w: [16]u16\nvar h: u16\nfn f(p: u16, q: u8) {\n";
    g.vars = vec![("p".into(), true, false), ("q".into(), false, false)];
    g.line(0, "for i in u16(0)..12 {");
    g.vars.push(("i".into(), true, false));
    g.block(1, 1);
    g.vars.pop();
    g.line(0, "}");
    g.block(0, 0);
    g.out += "}\nfn main() {\n for i in u16(0)..16 {\n  a[i] = u8(i * 37 + 11)\n  w[i] = i * 4099 + 5\n }\n f(3, 200)\n f(777, 9)\n for i in u16(0)..16 { h = h * 7 + w[i] + u16(a[i]) }\n con.putn(h)\n}\n";
    g.out
}
