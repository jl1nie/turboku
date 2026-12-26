//! Random programs whose closures read and write outer variables, worked out in Rust at the
//! same time.
struct R(u64);
impl R {
    fn n(&mut self, n: u64) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        ((self.0 >> 20) % n) as usize
    }
}
/// Variables a, b, c, d, the byte e, the field p.b; then parameters of closures and loops.
const NAMES: [&str; 6] = ["a", "b", "c", "d", "e", "p.b"];
#[derive(Debug, Clone)]
enum E { K(u16), V(usize), L(usize), Bin(u8, Box<E>, Box<E>), Map(Box<E>, usize, Vec<St>, Box<E>), Fun(usize, Box<E>) }
#[derive(Debug, Clone)]
enum St { Set(usize, E), Times(u16, usize, Vec<St>, bool), For(u16, usize, Vec<St>), If(E, Vec<St>, Vec<St>) }
struct G { r: R, locals: Vec<usize>, next: usize }
impl G {
    fn e(&mut self, d: u32) -> E {
        let k = if d == 0 { self.r.n(4) } else { self.r.n(12) };
        match k {
            0 => E::K(self.r.n(300) as u16),
            1 | 2 => E::V(self.r.n(6)),
            3 => if self.locals.is_empty() { E::V(0) } else { let n = self.r.n(self.locals.len() as u64); E::L(self.locals[n]) },
            4 if d > 1 => {
                let x = self.e(d - 1);
                let v = self.new();
                let b = self.b(1, d - 1);
                let r = self.e(d - 1);
                self.locals.pop();
                E::Map(Box::new(x), v, b, Box::new(r))
            }
            5 => E::Fun(self.r.n(2), Box::new(self.e(d - 1))),
            _ => E::Bin(self.r.n(5) as u8, Box::new(self.e(d - 1)), Box::new(self.e(d - 1))),
        }
    }
    fn new(&mut self) -> usize {
        self.next += 1;
        self.locals.push(self.next);
        self.next
    }
    fn b(&mut self, n: usize, d: u32) -> Vec<St> {
        (0..1 + self.r.n(n as u64)).map(|_| self.s(d)).collect()
    }
    fn s(&mut self, d: u32) -> St {
        match self.r.n(if d == 0 { 4 } else { 9 }) {
            0..=3 => St::Set(self.r.n(6), self.e(d.min(2))),
            4..=6 => {
                let v = self.new();
                let b = self.b(3, d - 1);
                self.locals.pop();
                let on = self.r.n(3) == 0;
                St::Times(self.r.n(4) as u16, v, b, on)
            }
            7 => {
                let v = self.new();
                let b = self.b(3, d - 1);
                self.locals.pop();
                St::For(1 + self.r.n(3) as u16, v, b)
            }
            _ => St::If(self.e(1), self.b(2, d - 1), self.b(2, d - 1)),
        }
    }
}
fn es(e: &E) -> String {
    match e {
        E::K(k) => format!("u16({k})"),
        E::V(4) => "u16(e)".into(),
        E::V(v) => NAMES[*v].into(),
        E::L(l) => format!("x{l}"),
        E::Bin(o, a, b) => format!("({} {} {})", es(a), ["+", "-", "^", "&", "*"][*o as usize], es(b)),
        E::Map(x, v, b, r) => format!("map({}, |x{v}| {{ {}\n return {} }})", es(x), bs(b), es(r)),
        E::Fun(n, x) => format!("table[{n}]({})", es(x)),
    }
}
fn bs(b: &[St]) -> String {
    b.iter().map(|s| match s {
        St::Set(4, e) => format!("e = u8({})", es(e)),
        St::Set(v, e) => format!("{} = {}", NAMES[*v], es(e)),
        St::Times(n, v, b, on) => format!("{}({n}, |x{v}| {{ {} }})", if *on { "on" } else { "times" }, bs(b)),
        St::For(n, v, b) => format!("for x{v} in 0..{n} {{ {} }}", bs(b)),
        St::If(c, t, e) => format!("if {} > 100 {{ {} }} else {{ {} }}", es(c), bs(t), bs(e)),
    }).collect::<Vec<_>>().join("\n ")
}
struct M { v: [u16; 6], l: Vec<u16>, fuel: u32 }
impl M {
    /// Calls happen first, from left to right, so an expression is split the same way.
    fn calls(&mut self, e: &E, done: &mut Vec<(*const E, u16)>) {
        match e {
            E::Bin(_, a, b) => {
                self.calls(a, done);
                self.calls(b, done)
            }
            E::Map(x, v, b, r) => {
                self.calls(x, done);
                let mut y = self.pure(x, done);
                for _ in 0..2 {
                    self.l[*v] = y;
                    self.b(b);
                    y = self.e(r)
                }
                done.push((e, y))
            }
            E::Fun(n, x) => {
                self.calls(x, done);
                let y = self.pure(x, done);
                done.push((e, if *n == 0 { y.wrapping_add(1) } else { y.wrapping_add(y) }))
            }
            _ => (),
        }
    }
    fn pure(&self, e: &E, done: &[(*const E, u16)]) -> u16 {
        match e {
            E::K(k) => *k,
            E::V(v) => self.v[*v],
            E::L(l) => self.l[*l],
            E::Bin(o, a, b) => {
                let (a, b) = (self.pure(a, done), self.pure(b, done));
                match o { 0 => a.wrapping_add(b), 1 => a.wrapping_sub(b), 2 => a ^ b, 3 => a & b, _ => a.wrapping_mul(b) }
            }
            _ => done.iter().find(|d| std::ptr::eq(d.0, e)).unwrap().1,
        }
    }
    fn e(&mut self, e: &E) -> u16 {
        let mut d = Vec::new();
        self.calls(e, &mut d);
        self.pure(e, &d)
    }
    fn b(&mut self, b: &[St]) {
        for s in b {
            if self.fuel == 0 {
                return;
            }
            self.fuel -= 1;
            match s {
                St::Set(v, e) => {
                    let x = self.e(e);
                    self.v[*v] = if *v == 4 { x & 255 } else { x }
                }
                St::Times(n, v, b, _) | St::For(n, v, b) => for i in 0..*n {
                    self.l[*v] = i;
                    self.b(b)
                },
                St::If(c, t, e) => {
                    let b = if self.e(c) > 100 { t } else { e };
                    self.b(b)
                }
            }
        }
    }
}
/// The body of a function, and what it returns; None when it takes too long.
pub fn body(seed: u64) -> Option<(String, u16)> {
    let mut g = G { r: R(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1), locals: vec![], next: 0 };
    let b: Vec<St> = (0..4).map(|_| g.s(3)).collect();
    let mut m = M { v: [1, 20, 300, 4000, 50, 6], l: vec![0; g.next + 1], fuel: 3000 };
    m.b(&b);
    if m.fuel == 0 {
        return None;
    }
    let want = m.v.iter().fold(0u16, |h, x| h.wrapping_mul(31).wrapping_add(*x));
    Some((format!("var a = 1\n var b = 20\n var c = 300\n var d = 4000\n var e: u8 = 50\n var p = P(0, 6, 0)\n {}\n return ((((a * 31 + b) * 31 + c) * 31 + d) * 31 + u16(e)) * 31 + p.b", bs(&b)), want))
}
