//! Small functions full of indexes whose checks may go away: guards, sums and differences of a
//! few numbers, loops, slices of any length. The numbers come from `given`, which is another one
//! for every run of the same program, so that each index is seen outside that can be outside.
use super::make::{flat, known};
use super::meaning::wrap;
use super::tree::*;
use crate::programs::Rng;

/// The first values of `given`: they stand nowhere else in a program, so that others can be put
/// in their place when it is compiled.
pub const MARK: [i64; 6] = [0x9E37, 0x79B9, 0x7F4A, 0x7C15, 0xF39C, 0x0C35];
struct Near {
    r: Rng,
    p: Prog,
    /// Numbers that the function is about.
    pool: Vec<i64>,
    /// Name, type, whether it can change.
    nums: Vec<(String, T, bool)>,
    /// Arrays, slices and lists to look into, and whether they can be changed.
    parts: Vec<(String, T, bool)>,
    names: usize,
    left: i32,
    loops: usize,
    /// The functions before this one: their parameters.
    funs: Vec<(String, Vec<T>, bool)>,
}
const TYPES: [T; 8] = [U16, U16, U16, U16, U8, U8, T::Int(16, true), T::Int(8, true)];
const EDGES: [i64; 14] = [0, 1, 7, 127, 128, 255, 256, 1000, 32000, 32767, 32767, 32768, 32768, 65535];
fn bx(e: Ex) -> Box<Ex> { Box::new(e) }
impl Near {
    fn e(&mut self, t: &T, k: K) -> Ex { self.p.ids += 1; Ex { t: t.clone(), k, id: self.p.ids } }
    fn s(&mut self, k: Sk) -> S { self.p.ids += 1; S { k, id: self.p.ids } }
    fn name(&mut self, p: &str) -> String { self.names += 1; format!("{p}{}", self.names) }
    fn var(&mut self, n: &str, t: &T) -> Ex { self.e(t, K::Var(n.into())) }
    fn bin(&mut self, op: Op, a: Ex, b: Ex) -> Ex {
        let t = if op.text().1 <= 4 { T::Bool } else { a.t.clone() };
        self.e(&t, K::Bin(op, bx(a), bx(b)))
    }
    /// One of the numbers that this is about, or one next to it.
    fn some(&mut self, t: &T) -> i64 {
        for _ in 0..8 {
            let n = *self.r.of(&self.pool) + *self.r.of(&[0, 0, 0, 0, 1, -1, 2]);
            if wrap(t, n) == n { return n }
        }
        1 + self.r.n(7) as i64
    }
    fn num(&mut self, t: &T, n: i64) -> Ex { self.e(t, K::Num(n)) }
    fn part(&mut self) -> (String, T, bool) { let l = self.parts.len() as u64; let i = if self.r.yes(50) { l - 1 } else { self.r.n(l) }; self.parts[i as usize].clone() }
    /// A length, or that of an array as a number.
    fn length(&mut self) -> Ex {
        let (n, t, _) = self.part();
        let v = self.var(&n, &t);
        self.e(&U16, K::Len(bx(v)))
    }
    fn to(&mut self, t: &T, e: Ex) -> Ex { if e.t == *t { e } else { self.e(t, K::Conv(false, bx(e))) } }
    fn one(&mut self, t: &T) -> Ex {
        let same: Vec<_> = self.nums.iter().filter(|v| v.1 == *t).cloned().collect();
        let v = if !same.is_empty() && self.r.yes(80) { self.r.of(&same).clone() } else { self.r.of(&self.nums).clone() };
        let e = self.var(&v.0, &v.1);
        self.to(t, e)
    }
    fn int(&mut self, t: &T, d: u32) -> Ex {
        if d == 0 || self.r.yes(25) {
            return match self.r.n(10) { 0 | 1 => { let n = self.some(t); self.num(t, n) } 2 => { let l = self.length(); self.to(t, l) } _ => self.one(t) };
        }
        match self.r.n(40) {
            0..=19 => {
                let a = self.int(t, d - 1);
                let op = *self.r.of(&[Op::Add, Op::Sub, Op::Sub, Op::Sub]);
                let b = if self.r.yes(60) { let n = self.some(t); self.num(t, n) } else { self.int(t, d - 1) };
                self.bin(op, a, b)
            }
            20..=27 => {
                let a = self.int(t, d - 1);
                let op = *self.r.of(&[Op::Div, Op::Rem]);
                let b = match self.r.n(5) {
                    // What is left of a large number.
                    4 => { let n = loop { let n = *self.r.of(&EDGES); if wrap(t, n) == n { break n } }; self.pool.push(n); let (n, v) = (self.num(t, n), self.one(t)); self.bin(Op::Sub, n, v) }
                    0 => { let l = self.length(); let l = self.to(t, l); if known(&l) == Some(0) { self.one(t) } else { l } }
                    1 => { let n = self.some(t); self.num(t, if n == 0 { 3 } else { n }) }
                    _ => self.one(t),
                };
                self.bin(op, a, b)
            }
            28..=31 => {
                let a = self.int(t, d - 1);
                let op = *self.r.of(&[Op::And, Op::And, Op::Mul, Op::Or]);
                let n = self.some(t);
                let b = self.num(t, n);
                self.bin(op, a, b)
            }
            32 | 33 => {
                let a = self.int(t, d - 1);
                let op = *self.r.of(&[Op::Shr, Op::Shr, Op::Shl]);
                let b = if self.r.yes(80) { let n = self.r.n(9) as i64; self.num(&U8, n) } else { self.one(&U8) };
                self.bin(op, a, b)
            }
            34 | 35 => {
                let (a, b) = (self.int(t, d - 1), self.int(t, d - 1));
                let k = if self.r.yes(70) { K::Min(bx(a), bx(b)) } else { K::Max(bx(a), bx(b)) };
                self.e(t, k)
            }
            36 => { let c = self.cond(0); let (a, b) = (self.int(t, d - 1), self.int(t, d - 1)); self.e(t, K::If(bx(c), bx(a), bx(b))) }
            37 | 38 => { let of = self.r.of(&TYPES).clone(); let a = self.int(&of, d - 1); self.to(t, a) }
            _ => self.changing(t, d),
        }
    }
    /// A value on whose way something else changes.
    fn changing(&mut self, t: &T, d: u32) -> Ex {
        let l: Vec<_> = self.nums.iter().filter(|v| v.2).cloned().collect();
        if l.is_empty() { return self.one(t) }
        let v = self.r.of(&l).clone();
        let p = self.var(&v.0, &v.1);
        let n = self.some(&v.1);
        let n = self.num(&v.1, n);
        if self.r.yes(40) {
            let e = self.e(&v.1, K::Replace(bx(p), bx(n)));
            return self.to(t, e);
        }
        let s = self.s(Sk::Set(p, None, n));
        let e = self.int(t, d.saturating_sub(1));
        self.e(t, K::Block(vec![s], bx(e)))
    }
    fn cond(&mut self, d: u32) -> Ex {
        if d > 0 && self.r.yes(35) {
            let (a, b) = (self.cond(d - 1), self.cond(d - 1));
            let op = *self.r.of(&[Op::All, Op::All, Op::Any]);
            return self.e(&T::Bool, K::Bin(op, bx(a), bx(b)));
        }
        if d > 0 && self.r.yes(8) { let a = self.cond(d - 1); return self.e(&T::Bool, K::Not(bx(a))) }
        let v = self.r.of(&self.nums).clone();
        let a = if self.r.yes(75) { self.var(&v.0, &v.1) } else { self.int(&v.1, 1) };
        let b = match self.r.n(12) {
            0..=4 => { let n = self.some(&v.1); self.num(&v.1, n) }
            5..=7 => { let l = self.length(); self.to(&v.1, l) }
            8 | 9 => self.one(&v.1),
            10 if self.r.yes(30) => self.changing(&v.1, 1),
            _ => self.int(&v.1, 1),
        };
        let op = *self.r.of(&[Op::Lt, Op::Lt, Op::Lt, Op::Le, Op::Le, Op::Gt, Op::Ge, Op::Ge, Op::Eq, Op::Ne, Op::Ne]);
        self.bin(op, a, b)
    }
    /// An index or an end of a cut.
    fn index(&mut self, room: Option<usize>) -> Ex {
        if self.r.yes(40) {
            let some = *self.r.of(&[4, 8, 33]);
            let v = self.r.of(&self.nums).clone();
            let most = self.some(&v.1);
            return self.tight(room.unwrap_or(some) as i64, v, most)
        }
        let t = if self.r.yes(70) { let v = self.r.of(&self.nums).clone(); v.1 } else { self.r.of(&TYPES).clone() };
        let d = *self.r.of(&[0, 1, 1, 1, 2, 2, 3]);
        let e = self.int(&t, d);
        // What is known to be outside is a mistake.
        match known(&e) { Some(n) if n < 0 || n >= room.unwrap_or(0) as i64 => self.one(&t), _ => e }
    }
    /// One that is just inside, or just not, if a number is as large as one that it was compared with.
    fn tight(&mut self, room: i64, v: (String, T, bool), most: i64) -> Ex {
        let t = v.1.clone();
        let e = self.var(&v.0, &t);
        let most = most.max(1);
        let near = *self.r.of(&[0, 0, 1, 1, -1]);
        let num = |g: &mut Self, n: i64| { let n = if wrap(&t, n) == n { n } else { 1 }; g.num(&t, n) };
        match self.r.n(8) {
            0..=2 => { let n = num(self, (most - room).max(0) + near); self.bin(Op::Sub, e, n) }
            3 | 4 => { let n = num(self, (most / room + near).max(1)); self.bin(Op::Div, e, n) }
            5 => { let mut k = 0; while most >> k > room { k += 1 } let k = self.num(&U8, (k + near).max(0)); self.bin(Op::Shr, e, k) }
            6 => { let n = num(self, most + near); self.bin(Op::Sub, n, e) }
            // How far two of them are apart, moved by something.
            _ => {
                let (a, b) = (num(self, most), self.one(&t));
                let n = self.some(&t);
                let n = num(self, n);
                let (a, b) = (self.bin(Op::Sub, e, a), self.bin(Op::Add, b, n));
                self.bin(Op::Sub, a, b)
            }
        }
    }
    fn look(&mut self) -> S { let l = self.part(); self.look_at(l, None) }
    /// A number next to one where signs or sizes end, and an index that fits if it is no larger.
    fn edge(&mut self) -> S {
        let v = self.r.of(&self.nums).clone();
        let most = loop { let n = *self.r.of(&EDGES); if wrap(&v.1, n) == n && n > 0 { break n } };
        let (a, b) = (self.var(&v.0, &v.1), self.num(&v.1, most));
        let op = *self.r.of(&[Op::Ne, Op::Ne, Op::Lt, Op::Le, Op::Gt, Op::Ge, Op::Eq]);
        let c = self.bin(op, a, b);
        let l = self.part();
        let room = match &l.1 { T::Arr(n, _) | T::List(n, _) => *n as i64, _ => *self.r.of(&[4, 8, 33]) };
        let i = self.tight(room, v, most);
        let a = self.look_at(l, Some(i));
        let b = if self.r.yes(40) { vec![self.look()] } else { vec![] };
        self.s(Sk::If(c, vec![a], b))
    }
    fn look_at(&mut self, (n, t, change): (String, T, bool), i: Option<Ex>) -> S {
        let (room, of) = match &t { T::Arr(n, of) => (Some(*n), of), T::List(n, of) => (Some(*n), of), T::Slice(_, of) => (None, of), _ => unreachable!() };
        let i = match i { Some(i) => i, None => self.index(room) };
        let a = self.var(&n, &t);
        let mut p = self.e(of, K::Index(bx(a), bx(i)));
        if let T::Struct(_) = **of {
            let l = self.p.fields(of);
            let n = self.r.n(l.len() as u64) as usize;
            p = self.e(&l[n], K::Field(bx(p), n))
        }
        if change && self.r.yes(40) {
            let v = 1 + self.r.n(8) as i64;
            let v = self.num(&p.t.clone(), v);
            let op = *self.r.of(&[None, None, Some(Op::Add), Some(Op::Sub), Some(Op::Xor), Some(Op::Mul), Some(Op::Shr), Some(Op::Div)]);
            return self.s(Sk::Set(p, op, v))
        }
        if flat(&p) { return self.s(Sk::Print(vec![(p, "")])) }
        let n = self.name("m");
        self.s(Sk::Let { change: false, name: n, typed: false, e: p })
    }
    fn cut(&mut self) -> Vec<S> {
        let (n, t, _) = self.part();
        let (T::Arr(_, of) | T::List(_, of) | T::Slice(_, of)) = t.clone() else { unreachable!() };
        let room = if let T::Slice(..) = t { None } else if let T::Arr(n, _) = t { Some(n + 1) } else { None };
        let x = if self.r.yes(60) { Some(bx(self.index(room))) } else { None };
        let y = if self.r.yes(60) || x.is_none() { Some(bx(self.index(room))) } else { None };
        // Both known, and the wrong way round.
        let y = if let (Some(a), Some(b)) = (&x, &y) && let (Some(a), Some(b)) = (known(a), known(b)) && a > b { None } else { y };
        let a = self.var(&n, &t);
        // A second way to write would be one too many.
        let t = T::Slice(false, of);
        let e = self.e(&t, K::Cut(bx(a), x, y));
        let n = self.name("s");
        let mut out = vec![self.s(Sk::Let { change: false, name: n.clone(), typed: self.names % 2 == 0, e })];
        // What it was cut from is only read as long as it is there.
        for p in &mut self.parts { p.2 = false }
        self.parts.push((n.clone(), t.clone(), false));
        if self.r.yes(40) { let v = self.var(&n, &t); let l = self.e(&U16, K::Len(bx(v))); out.push(self.s(Sk::Print(vec![(l, "")]))) }
        out
    }
    fn let_(&mut self, d: u32) -> S {
        let t = self.r.of(&TYPES).clone();
        let e = self.int(&t, d);
        let n = self.name("m");
        let change = self.r.yes(40);
        self.nums.push((n.clone(), t, change));
        self.s(Sk::Let { change, name: n, typed: true, e })
    }
    fn block(&mut self, d: u32, n: u64) -> Vec<S> {
        let was = (self.nums.len(), self.parts.clone());
        let mut out = vec![];
        for _ in 0..n { let s = self.stmt(d); out.extend(s) }
        self.nums.truncate(was.0);
        self.parts = was.1;
        out
    }
    fn stmt(&mut self, d: u32) -> Vec<S> {
        self.left -= 1;
        let deep = d < 3 && self.left > 0;
        match self.r.n(if deep { 34 } else { 14 }) {
            0..=4 => vec![self.look()],
            5 => vec![self.edge()],
            6 | 7 => self.cut(),
            8 | 9 => vec![self.let_(2)],
            10 | 11 => {
                let l: Vec<_> = self.nums.iter().filter(|v| v.2).cloned().collect();
                if l.is_empty() { return vec![self.look()] }
                let v = self.r.of(&l).clone();
                let p = self.var(&v.0, &v.1);
                if self.r.yes(60) {
                    let op = *self.r.of(&[Op::Add, Op::Sub, Op::Sub]);
                    let e = if self.r.yes(60) { let n = 1 + self.r.n(2) as i64; self.num(&v.1, n) } else { self.int(&v.1, 0) };
                    return vec![self.s(Sk::Set(p, Some(op), e))];
                }
                let e = self.int(&v.1, 1);
                vec![self.s(Sk::Set(p, None, e))]
            }
            12 => { let c = self.cond(1); vec![self.s(Sk::Assert(c))] }
            13 if self.funs.len() > 1 => {
                let f = self.funs[self.r.n(self.funs.len() as u64 - 1) as usize].clone();
                let l = f.1.iter().map(|t| if let T::Slice(..) = t { self.lend(t) } else { self.int(t, 1) }).collect();
                let e = self.e(&if f.2 { U16 } else { T::None }, K::Call(f.0, l));
                if !f.2 { return vec![self.s(Sk::Do(e))] }
                let n = self.name("m");
                self.nums.push((n.clone(), U16, false));
                vec![self.s(Sk::Let { change: false, name: n, typed: false, e })]
            }
            14..=22 => {
                let c = self.cond(2);
                let n = 1 + self.r.n(2);
                let mut a = self.block(d + 1, n);
                // The index right behind the guard.
                if self.r.yes(60) { let s = self.look(); a.insert(0, s) }
                let b = if self.r.yes(25) { self.block(d + 1, 1) } else { vec![] };
                vec![self.s(Sk::If(c, a, b))]
            }
            23 | 24 => { let c = self.cond(1); let r = self.leave(); let s = self.s(Sk::If(c, vec![r], vec![])); let l = self.look(); vec![s, l] }
            25..=28 if self.loops < 2 => {
                let t = self.r.of(&TYPES).clone();
                let (lo, hi) = (if self.r.yes(60) { let n = self.r.n(3) as i64; self.num(&t, n) } else { self.int(&t, 0) }, match self.r.n(3) { 0 => { let l = self.length(); self.to(&t, l) } _ => self.int(&t, 1) });
                if let (Some(a), Some(b)) = (known(&lo), known(&hi)) && a > b { return vec![self.look()] }
                let i = self.name("q");
                self.nums.push((i.clone(), t, false));
                let mut b = self.turn(d);
                let l = self.look();
                b.insert(0, l);
                self.nums.pop();
                vec![self.s(Sk::For(i, lo, hi, b))]
            }
            29..=31 if self.loops < 2 => {
                let t = self.r.of(&TYPES).clone();
                let i = self.name("q");
                let first = if self.r.yes(40) { let n = self.r.n(3) as i64; self.num(&t, n) } else { self.int(&t, 1) };
                let up = self.r.yes(50);
                let mut out = vec![self.s(Sk::Let { change: true, name: i.clone(), typed: true, e: first })];
                self.nums.push((i.clone(), t.clone(), true));
                let a = self.var(&i, &t);
                let c = if up { let h = match self.r.n(3) { 0 => self.int(&t, 0), 1 => { let n = self.some(&t); self.num(&t, n) } _ => { let l = self.length(); self.to(&t, l) } }; let op = *self.r.of(&[Op::Lt, Op::Lt, Op::Le, Op::Ne]); self.bin(op, a, h) } else { let n = self.r.n(2) as i64; let z = self.num(&t, n); let op = *self.r.of(&[Op::Gt, Op::Ge, Op::Ne]); self.bin(op, a, z) };
                let mut b = self.turn(d);
                let (p, n) = (self.var(&i, &t), 1 + self.r.n(8) as i64 / 7);
                let n = self.num(&t, n);
                let step = self.s(Sk::Set(p, Some(if up { Op::Add } else { Op::Sub }), n));
                if self.r.yes(if up { 80 } else { 35 }) { b.push(step) } else { b.insert(0, step) }
                let l = self.look();
                let at = self.r.n(b.len() as u64 + 1) as usize;
                b.insert(at, l);
                out.push(self.s(Sk::While(c, b)));
                out
            }
            _ => {
                let v = self.r.of(&self.nums).clone();
                let e = self.var(&v.0, &v.1);
                let n = self.some(&v.1);
                let a = self.block(d + 1, 2);
                let b = self.block(d + 1, 1);
                vec![self.s(Sk::Match(e, vec![(Pat::Nums(vec![n]), a), (Pat::Rest, b)]))]
            }
        }
    }
    fn turn(&mut self, d: u32) -> Vec<S> {
        self.loops += 1;
        let n = self.r.n(3);
        let b = self.block(d + 1, n);
        self.loops -= 1;
        b
    }
    fn leave(&mut self) -> S {
        let e = if self.funs.last().is_some_and(|f| f.0 == "now" && f.2) { let n = self.r.n(9) as i64; Some(self.num(&U16, n)) } else { None };
        self.s(Sk::Return(e))
    }
    fn lend(&mut self, t: &T) -> Ex {
        let T::Slice(_, of) = t else { unreachable!() };
        let l: Vec<_> = self.parts.iter().filter(|p| matches!(&p.1, T::Arr(_, t) | T::List(_, t) | T::Slice(_, t) if t == of)).cloned().collect();
        let (n, k, _) = self.r.of(&l).clone();
        let a = self.var(&n, &k);
        if let T::Slice(..) = k && self.r.yes(50) { return a }
        // Of any length, none too.
        let y = self.index(None);
        let l = self.var(&n, &k);
        let l = self.e(&U16, K::Len(bx(l)));
        let one = self.num(&U16, 1);
        let l = self.bin(Op::Add, l, one);
        let y = self.to(&U16, y);
        let y = self.bin(Op::Rem, y, l);
        self.e(t, K::Cut(bx(a), None, Some(bx(y))))
    }
    fn function(&mut self) {
        self.pool = (0..2 + self.r.n(3)).map(|_| if self.r.yes(45) { *self.r.of(&EDGES) } else if self.r.yes(30) { self.r.next() as u16 as i64 } else { self.r.n(12) as i64 }).collect();
        // How long the arrays are.
        let rooms: Vec<i64> = self.p.vars.iter().filter_map(|v| if let T::Arr(n, _) = v.2 { Some(n as i64) } else { None }).collect();
        self.pool.push(*self.r.of(&rooms));
        self.nums.clear();
        self.parts = self.p.vars[1..].iter().map(|v| (v.0.clone(), v.2.clone(), v.1)).collect();
        let mut params = vec![];
        for _ in 0..1 + self.r.n(3) { let t = self.r.of(&TYPES).clone(); let n = self.name("p"); self.nums.push((n.clone(), t.clone(), true)); params.push((n, t)) }
        if self.r.yes(60) { let n = self.name("s"); let t = T::Slice(false, Box::new(U8)); self.parts.push((n.clone(), t.clone(), false)); for p in &mut self.parts { p.2 = false } params.push((n, t)) }
        let gives = self.r.yes(40);
        // For `leave`; it does not call itself.
        self.funs.push(("now".into(), vec![], gives));
        self.left = 4 + self.r.n(7) as i32;
        let mut body = vec![];
        while self.left > 0 { let s = self.stmt(0); body.extend(s) }
        self.funs.pop();
        if gives { let e = self.int(&U16, 1); body.push(self.s(Sk::Return(Some(e)))) }
        let name = format!("f{}", self.p.funs.len());
        self.funs.push((name.clone(), params.iter().map(|p| p.1.clone()).collect(), gives));
        self.p.funs.push(Fun { name, open: self.names % 7 == 0, from: None, params, ret: if gives { U16 } else { T::None }, body })
    }
}
/// A program, and numbers that matter in it.
pub fn program(seed: u64) -> (Prog, Vec<i64>) {
    let mut r = Rng(seed.wrapping_mul(0xD6E8_FEB8_6659_FD93) | 1);
    for _ in 0..5 { r.next(); }
    let fields = vec![U8, T::Int(32, false), U16];
    let mut g = Near { r, p: Prog::default(), pool: vec![], nums: vec![], parts: vec![], names: 0, left: 0, loops: 0, funs: vec![] };
    g.p.types.push(Def::Struct(fields));
    let l = MARK.iter().map(|n| g.num(&U16, *n)).collect();
    let t = T::Arr(MARK.len(), Box::new(U16));
    let first = g.e(&t, K::Make(0, l));
    g.p.vars.push(("given".into(), true, t, Some(first)));
    for n in 0..1 + g.r.n(2) {
        let room = *g.r.of(&[1, 2, 3, 4, 5, 8, 8, 9, 16, 33, 40, 200, 256]);
        let t = T::Arr(room, Box::new(if n == 0 { U8 } else { g.r.of(&[U8, U16, U16, T::Int(32, false), T::Int(32, true), T::Struct(0), T::Struct(0)]).clone() }));
        g.p.vars.push((format!("t{n}"), true, t, None))
    }
    let mut pool = vec![];
    for _ in 0..1 + g.r.n(3) { g.function(); pool.extend(g.pool.clone()) }
    // Which function, and with what, is given.
    let mut arms = vec![];
    for (n, f) in g.funs.clone().into_iter().enumerate() {
        g.parts = vec![("t0".into(), g.p.vars[1].2.clone(), false)];
        let mut k = 1;
        let mut l = vec![];
        let mut at = |g: &mut Near| { let a = g.var("given", &T::Arr(6, Box::new(U16))); let i = g.num(&U16, k); k += 1; g.e(&U16, K::Index(bx(a), bx(i))) };
        for t in &f.1 {
            if let T::Slice(..) = t {
                let (a, n) = (g.var("t0", &g.p.vars[1].2.clone()), at(&mut g));
                let T::Arr(room, _) = g.p.vars[1].2 else { unreachable!() };
                let m = g.num(&U16, room as i64 + 1);
                let n = g.bin(Op::Rem, n, m);
                l.push(g.e(t, K::Cut(bx(a), None, Some(bx(n)))))
            } else { let e = at(&mut g); let e = g.to(t, e); l.push(e) }
        }
        let e = g.e(&if f.2 { U16 } else { T::None }, K::Call(f.0, l));
        let s = if f.2 { g.s(Sk::Print(vec![(e, "")])) } else { g.s(Sk::Do(e)) };
        arms.push((Pat::Nums(vec![n as i64]), vec![s]))
    }
    let last = arms.pop().unwrap().1;
    arms.push((Pat::Rest, last));
    let (a, i) = (g.var("given", &T::Arr(6, Box::new(U16))), g.num(&U16, 0));
    let which = g.e(&U16, K::Index(bx(a), bx(i)));
    let mut body = vec![g.s(Sk::Match(which, arms))];
    // What was written where.
    for n in 1..g.p.vars.len() {
        let (name, t) = (g.p.vars[n].0.clone(), g.p.vars[n].2.clone());
        let T::Arr(_, of) = &t else { unreachable!() };
        if let T::Struct(_) = **of { continue }
        let (h, x) = (format!("h{n}"), format!("x{n}"));
        let zero = g.num(&U16, 0);
        body.push(g.s(Sk::Let { change: true, name: h.clone(), typed: true, e: zero }));
        let (a, k, v) = (g.var(&h, &U16), g.num(&U16, 31), g.var(&x, of));
        let (a, v) = (g.bin(Op::Mul, a, k), g.to(&U16, v));
        let (e, to, all) = (g.bin(Op::Add, a, v), g.var(&h, &U16), g.var(&name, &t));
        let s = g.s(Sk::Set(to, None, e));
        body.push(g.s(Sk::Each(x, false, all, vec![s])));
        let h = g.var(&h, &U16);
        body.push(g.s(Sk::Print(vec![(h, "")])))
    }
    g.p.funs.push(Fun { name: "main".into(), open: false, from: None, params: vec![], ret: T::None, body });
    (g.p, pool)
}
/// Numbers to give for one run.
pub fn given(r: &mut Rng, pool: &[i64], funs: usize) -> [u16; 6] {
    std::array::from_fn(|n| if n == 0 { r.n(funs as u64) as u16 } else {
        match r.n(10) { 0..=2 => r.n(12) as u16, 3..=7 => (*r.of(pool) + r.n(5) as i64 - 2) as u16, 8 => (*r.of(&EDGES) + r.n(3) as i64 - 1) as u16, _ => r.next() as u16 }
    })
}
/// The same program with these in place of the marks.
pub fn with(p: &Prog, given: &[u16]) -> Prog {
    let mut p = p.clone();
    if let Some(Ex { k: K::Make(_, l), .. }) = &mut p.vars[0].3 { for (e, n) in l.iter_mut().zip(given) { e.k = K::Num(*n as i64) } }
    p
}
