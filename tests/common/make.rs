//! Makes whole programs by chance. The types fit, what is viewed is left alone nearly always,
//! and nothing is read before it has a value. Indexes are often outside at first; `settle` puts
//! most of those right that `meaning` runs into, one after the other, and takes out loops
//! without an end, so that a program gets far and its checks are still needed.
use super::meaning::{self, End, owns};
use super::tree::*;
use crate::programs::Rng;
use std::collections::BTreeSet;

#[derive(Clone)]
struct Var {
    name: String,
    t: T,
    /// It can be given another value.
    change: bool,
    global: bool,
    /// What it views, and whether it can write there.
    of: Vec<String>,
    writes: bool,
    /// Nothing but its loop changes it.
    fixed: bool,
    gone: bool,
}
#[derive(Clone)]
struct Info {
    name: String,
    params: Vec<T>,
    ret: T,
    reads: BTreeSet<String>,
    writes: BTreeSet<String>,
}
struct G {
    r: Rng,
    p: Prog,
    vars: Vec<Var>,
    /// Lent to a call that is being written.
    held: Vec<(String, bool)>,
    infos: Vec<Info>,
    reads: BTreeSet<String>,
    writes: BTreeSet<String>,
    ret: T,
    left: i32,
    loops: usize,
    /// Variables before this one cannot be given away here.
    floor: usize,
    closure: bool,
    /// Types of arrays, structs and so on to choose from.
    kinds: Vec<T>,
    names: usize,
    /// How often a rule about views is overlooked, in a thousand.
    careless: u64,
    /// Where it may leave with `return`.
    leave: bool,
}
const INTS: [T; 10] = [U8, U8, U8, U16, U16, U16, T::Int(8, true), T::Int(16, true), T::Int(32, false), T::Int(32, true)];
const SHORT: [T; 6] = [U8, U8, U16, U16, T::Int(8, true), T::Int(16, true)];
fn is_int(t: &T) -> bool { matches!(t, T::Int(..)) }
fn some(e: Ex) -> Box<Ex> { Box::new(e) }

/// Whether a value of that type is somewhere inside.
fn holds(p: &Prog, t: &T, want: &T, deep: usize) -> bool {
    t == want || deep > 0 && match t {
        T::Arr(_, t) | T::Slice(_, t) | T::List(_, t) => holds(p, t, want, deep - 1),
        T::Struct(_) | T::Tup(_) => p.fields(t).iter().any(|t| holds(p, t, want, deep - 1)),
        T::Ref(n) if matches!(**n, T::Struct(_)) => p.fields(n).iter().any(|t| holds(p, t, want, deep - 1)),
        _ => false,
    }
}
impl G {
    fn id(&mut self) -> u32 {
        self.p.ids += 1;
        self.p.ids
    }
    fn e(&mut self, t: &T, k: K) -> Ex { Ex { t: t.clone(), k, id: self.id() } }
    fn s(&mut self, k: Sk) -> S { S { k, id: self.id() } }
    fn name(&mut self, p: &str) -> String {
        self.names += 1;
        format!("{p}{}", self.names)
    }
    fn var(&mut self, n: &str, t: &T) -> Ex { self.e(t, K::Var(n.into())) }
    fn declare(&mut self, name: &str, t: &T, change: bool) {
        self.vars.push(Var { name: name.into(), t: t.clone(), change, global: false, of: vec![], writes: false, fixed: false, gone: false })
    }
    fn oops(&mut self) -> bool { self.careless > 0 && self.r.n(1000) < self.careless }
    fn may_read(&mut self, n: &str) -> bool {
        self.oops() || !self.vars.iter().any(|v| v.writes && v.of.iter().any(|o| o == n)) && !self.held.iter().any(|h| h.1 && h.0 == n)
    }
    fn may_write(&mut self, n: &str) -> bool {
        self.oops() || !self.vars.iter().any(|v| v.of.iter().any(|o| o == n)) && !self.held.iter().any(|h| h.0 == n)
    }
    fn used(&mut self, v: &Var, write: bool) {
        if v.global {
            if write { self.writes.insert(v.name.clone()); } else { self.reads.insert(v.name.clone()); }
        }
    }
    // ---- numbers ----
    fn value(&mut self, t: &T) -> i64 {
        let v = match self.r.n(12) {
            0..=6 => self.r.n(10) as i64,
            7 => *self.r.of(&[15, 16, 31, 100, 127, 128, 255, 256, 300, 32767, 32768, 65535, 65536]),
            8 => -(self.r.n(6) as i64),
            9 => -*self.r.of(&[127, 128, 129, 32767, 32768]),
            10 => self.r.n(256) as i64,
            _ => self.r.next() as i64,
        };
        meaning::wrap(t, v)
    }
    fn num(&mut self, t: &T, v: i64) -> Ex { self.e(t, K::Num(v)) }
    fn number(&mut self, t: &T) -> Ex {
        if self.r.yes(15) {
            let l: Vec<_> = self.p.consts.iter().filter(|c| match &c.1 { Some(k) => k == t, None => meaning::wrap(t, c.2) == c.2 }).cloned().collect();
            if !l.is_empty() {
                let c = self.r.of(&l).clone();
                return self.e(t, K::Const(c.0, c.2));
            }
        }
        let v = self.value(t);
        self.num(t, v)
    }
    fn int(&mut self, t: &T, d: u32) -> Ex {
        match self.r.n(if d == 0 { 7 } else { 30 }) {
            0 | 1 => self.number(t),
            2..=6 => self.place(t, false).unwrap_or_else(|| self.convert(t, d)),
            7..=14 => {
                let op = *self.r.of(&[Op::Add, Op::Add, Op::Add, Op::Sub, Op::Sub, Op::Sub, Op::Mul, Op::And, Op::Or, Op::Xor]);
                let a = self.int(t, d - 1);
                let b = if self.r.yes(45) { self.number(t) } else { self.int(t, d - 1) };
                self.e(t, K::Bin(op, some(a), some(b)))
            }
            15 | 16 => {
                let a = self.int(t, d - 1);
                let op = *self.r.of(&[Op::Div, Op::Rem]);
                // A 0 that the compiler sees is a mistake.
                let b = if self.r.yes(90) || !matches!(a.k, K::Num(_)) && self.r.yes(50) { let n = *self.r.of(&[1, 2, 3, 4, 7, 8, 10, 16, 100, -1, -3]); let n = if meaning::wrap(t, n) == n { n } else { 5 }; self.num(t, n) } else { self.place(t, false).unwrap_or(Ex { t: t.clone(), k: K::Num(3), id: 0 }) };
                self.e(t, K::Bin(op, some(a), some(b)))
            }
            17 | 18 => {
                let a = self.int(t, d - 1);
                let op = *self.r.of(&[Op::Shl, Op::Shr]);
                let b = if self.r.yes(75) { let n = if self.r.yes(80) { self.r.n(8) } else { self.r.n(32) } as i64; self.num(&U8, n) } else { self.place(&U8, false).unwrap_or(Ex { t: U8, k: K::Num(1), id: 0 }) };
                self.e(t, K::Bin(op, some(a), some(b)))
            }
            19 | 20 => self.convert(t, d),
            21 => {
                let a = self.int(t, d - 1);
                // KNOWN: the Rust version takes `-a.len` of an array for a number without a type.
                let k = if known(&a).is_some() && *t == U16 { 1 } else { *self.r.of(&[0, 1, 2]) };
                self.e(t, match k { 0 => K::Neg(some(a)), 1 => K::Com(some(a)), _ => K::Abs(some(a)) })
            }
            22 => {
                let (a, b) = (self.int(t, d - 1), self.int(t, d - 1));
                let low = self.r.yes(50);
                self.e(t, if low { K::Min(some(a), some(b)) } else { K::Max(some(a), some(b)) })
            }
            23 => {
                let c = self.cond(1);
                let (a, b) = self.aside(|g| (g.int(t, d - 1), g.int(t, d - 1)));
                self.e(t, K::If(some(c), some(a), some(b)))
            }
            24 if *t == U16 => self.length().unwrap_or_else(|| self.number(t)),
            25 => self.block_value(t, d),
            26 => self.chain(t).unwrap_or_else(|| self.number(t)),
            27 => self.pick(t, d),
            _ => self.call(t, d).unwrap_or_else(|| self.number(t)),
        }
    }
    fn convert(&mut self, t: &T, d: u32) -> Ex {
        let from = self.r.of(&INTS).clone();
        if from == *t { return self.number(t) }
        let a = if d == 0 { match self.place(&from, false) { Some(a) => a, None => return self.number(t) } } else { self.int(&from, d - 1) };
        let how = self.r.yes(15);
        self.e(t, K::Conv(how, some(a)))
    }
    fn block_value(&mut self, t: &T, d: u32) -> Ex {
        let was = self.vars.len();
        let n = self.name("b");
        let b = self.int(t, d - 1);
        let mut l = vec![self.s(Sk::Let { change: true, name: n.clone(), typed: true, e: b })];
        self.declare(&n, t, true);
        if self.r.yes(50) { let x = self.assign(); l.extend(x) }
        let e = self.int(t, d - 1);
        self.vars.truncate(was);
        self.e(t, K::Block(l, some(e)))
    }
    /// What may not happen gives nothing away: LANGUAGE.md does not say when that would be cleaned
    /// up on the other way.
    fn aside<X>(&mut self, f: impl FnOnce(&mut Self) -> X) -> X {
        let floor = std::mem::replace(&mut self.floor, self.vars.len());
        let x = f(self);
        self.floor = floor;
        x
    }
    /// A `match` that gives a number.
    fn pick(&mut self, t: &T, d: u32) -> Ex {
        let of = self.r.of(&SHORT).clone();
        let a = self.int(&of, d - 1);
        if matches!(a.k, K::Num(_)) { return self.number(t) }
        let mut seen = vec![];
        let mut arms = vec![];
        for _ in 0..1 + self.r.n(3) {
            let l: Vec<i64> = (0..1 + self.r.n(2)).map(|_| self.r.n(9) as i64).filter(|n| !seen.contains(n)).collect();
            let mut l: Vec<_> = l;
            l.dedup();
            if l.is_empty() || l.len() == 2 && l[0] == l[1] { continue }
            seen.extend(&l);
            arms.push((Pat::Nums(l), self.aside(|g| g.int(t, d - 1))))
        }
        arms.push((Pat::Rest, self.aside(|g| g.int(t, d - 1))));
        self.e(t, K::Match(some(a), arms))
    }
    fn length(&mut self) -> Option<Ex> {
        let a = self.collection(false)?;
        Some(self.e(&U16, K::Len(some(a))))
    }
    /// An array, a list or a slice.
    fn collection(&mut self, write: bool) -> Option<Ex> {
        let mut l: Vec<T> = vec![];
        for v in &self.vars { if matches!(v.t, T::Arr(..) | T::List(..) | T::Slice(..)) && !l.contains(&v.t) { l.push(v.t.clone()) } }
        if l.is_empty() { return None }
        // What moves or changes is more likely to be wrong.
        let k = self.r.n(100);
        if k < 45 { l.retain(|t| matches!(t, T::Slice(..))) } else if k < 60 { l.retain(|t| matches!(t, T::List(..))) }
        if l.is_empty() { return None }
        let t = self.r.of(&l).clone();
        self.place(&t, write && !matches!(t, T::Slice(..)))
    }
    // ---- places ----
    /// A place that holds that type: to read it, or to change it.
    fn place(&mut self, t: &T, write: bool) -> Option<Ex> {
        for _ in 0..4 {
            let l: Vec<usize> = (0..self.vars.len()).filter(|i| !self.vars[*i].gone && holds(&self.p, &self.vars[*i].t, t, 3)).collect();
            if l.is_empty() { return None }
            // Those that came last are used most.
            let i = if self.r.yes(50) { l[l.len() - 1 - self.r.n((l.len() as u64).min(5)) as usize] } else { *self.r.of(&l) };
            let v = self.vars[i].clone();
            if write && v.fixed && v.t == *t && !self.r.yes(4) { continue }
            let through = matches!(v.t, T::Slice(..) | T::Ref(_)) && v.t != *t;
            let good = if !write { self.may_read(&v.name) } else if through { matches!(v.t, T::Slice(true, _) | T::Ref(_)) && self.may_write(&v.name) } else { (v.change || self.oops()) && self.may_write(&v.name) };
            if !good { continue }
            if owns(&self.p, &v.t) && *t == v.t { continue }
            let e = self.var(&v.name, &v.t);
            let e = self.down(e, t, 3);
            if let Some(e) = e {
                self.used(&v, write);
                return Some(e)
            }
        }
        None
    }
    fn down(&mut self, e: Ex, t: &T, d: usize) -> Option<Ex> {
        if e.t == *t && (d == 0 || !matches!(e.t, T::Ref(_)) || self.r.yes(60)) { return Some(e) }
        if d == 0 { return None }
        match e.t.clone() {
            T::Arr(_, of) | T::Slice(_, of) | T::List(_, of) => {
                let mut i = self.index(&e);
                // What the compiler sees to be outside is a mistake.
                if let (Some(n), T::Arr(room, _) | T::List(room, _)) = (known(&i), &e.t) && (n < 0 || n >= *room as i64) { i = self.num(&U16, n.rem_euclid(*room as i64)) }
                let e = self.e(&of, K::Index(some(e), some(i)));
                self.down(e, t, d - 1)
            }
            T::Struct(_) | T::Tup(_) | T::Ref(_) => {
                let f = self.p.fields(&e.t);
                let l: Vec<usize> = (0..f.len()).filter(|i| holds(&self.p, &f[*i], t, d - 1)).collect();
                if l.is_empty() { return if e.t == *t { Some(e) } else { None } }
                let n = *self.r.of(&l);
                let e = self.e(&f[n], K::Field(some(e), n));
                self.down(e, t, d - 1)
            }
            _ => None,
        }
    }
    fn room(&self, t: &T) -> Option<i64> { if let T::Arr(n, _) = t { Some(*n as i64) } else { None } }
    fn counter(&mut self) -> Option<Ex> {
        let l: Vec<Var> = self.vars.iter().filter(|v| matches!(v.t, T::Int(8 | 16, _))).cloned().collect();
        if l.is_empty() { return None }
        let fixed: Vec<Var> = l.iter().filter(|v| v.fixed).cloned().collect();
        let v = if !fixed.is_empty() && self.r.yes(65) { self.r.of(&fixed).clone() } else { self.r.of(&l).clone() };
        if !self.may_read(&v.name) { return None }
        self.used(&v, false);
        Some(self.var(&v.name, &v.t))
    }
    fn index(&mut self, a: &Ex) -> Ex {
        let room = self.room(&a.t);
        let near = room.unwrap_or(4);
        let small = |g: &mut Self, t: &T, n: i64| { let n = if meaning::wrap(t, n) == n { n } else { 1 }; g.num(t, n) };
        match self.r.n(16) {
            0 | 1 => { let n = self.r.n(near as u64) as i64; self.num(&U16, n) }
            2..=9 => {
                let Some(v) = self.counter() else { let n = self.r.n(near as u64) as i64; return self.num(&U16, n) };
                let t = v.t.clone();
                let k = 1 + self.r.n(3) as i64;
                match self.r.n(14) {
                    0 | 1 => { let k = small(self, &t, k); self.e(&t, K::Bin(Op::Add, some(v), some(k))) }
                    2 | 3 => { let k = small(self, &t, k); self.e(&t, K::Bin(Op::Sub, some(v), some(k))) }
                    4 => { let k = self.num(&U8, k); self.e(&t, K::Bin(Op::Shr, some(v), some(k))) }
                    5 => { let k = small(self, &t, near - 1); self.e(&t, K::Bin(Op::Sub, some(k), some(v))) }
                    6 => {
                        let Some(w) = self.counter() else { return v };
                        if w.t != t { return w }
                        let op = *self.r.of(&[Op::Add, Op::Sub, Op::Mul, Op::Rem, Op::And]);
                        self.e(&t, K::Bin(op, some(v), some(w)))
                    }
                    7 => { let k = small(self, &t, k + 1); self.e(&t, K::Bin(Op::Mul, some(v), some(k))) }
                    8 => { let to = self.r.of(&SHORT).clone(); if to == t { v } else { self.e(&to, K::Conv(false, some(v))) } }
                    _ => v,
                }
            }
            10 => {
                let t = self.r.of(&SHORT).clone();
                let e = self.int(&t, 1);
                let n = *self.r.of(&[near - 1, near - 1, near, (near as u64).next_power_of_two() as i64, (near as u64 + 1).next_power_of_two() as i64 - 1]);
                let n = small(self, &t, n);
                self.e(&t, K::Bin(Op::And, some(e), some(n)))
            }
            11 => {
                let t = self.r.of(&SHORT).clone();
                let e = self.int(&t, 1);
                let n = *self.r.of(&[near, near, near + 1, near - 1]);
                let n = small(self, &t, n.max(1));
                self.e(&t, K::Bin(Op::Rem, some(e), some(n)))
            }
            12 if clean(a) => {
                let n = self.e(&U16, K::Len(some(a.clone())));
                let k = self.r.n(4) as i64;
                let k = self.num(&U16, k);
                self.e(&U16, K::Bin(Op::Sub, some(n), some(k)))
            }
            13 => {
                let t = self.r.of(&SHORT).clone();
                let e = self.int(&t, 1);
                let n = self.r.n(2) as i64;
                let n = small(self, &t, near - n);
                self.e(&t, K::Min(some(e), some(n)))
            }
            _ => {
                let t = self.r.of(&SHORT).clone();
                let e = self.int(&t, 1);
                if let K::Num(n) | K::Const(_, n) = &e.k && (*n < 0 || *n >= near) { let n = n.rem_euclid(near); return self.num(&U16, n) }
                e
            }
        }
    }
    // ---- conditions ----
    /// What a number is compared with where indexes matter: a length or something near it.
    fn bound(&mut self, t: &T) -> Ex {
        let k = self.r.n(10);
        if k < 5 {
            if let Some(l) = self.length() {
                let l = if self.r.yes(25) { let n = 1 + self.r.n(2) as i64; let n = self.num(&U16, n); let op = *self.r.of(&[Op::Add, Op::Sub]); self.e(&U16, K::Bin(op, some(l), some(n))) } else { l };
                return if *t == U16 { l } else { self.e(t, K::Conv(false, some(l))) };
            }
        }
        if k < 8 {
            let l: Vec<i64> = self.vars.iter().filter_map(|v| match &v.t { T::Arr(n, _) | T::List(n, _) => Some(*n as i64), _ => None }).collect();
            if !l.is_empty() {
                let n = *self.r.of(&l) + *self.r.of(&[0, 0, 0, -1, 1]);
                if meaning::wrap(t, n) == n { return self.num(t, n) }
            }
        }
        self.int(t, 1)
    }
    fn cond(&mut self, d: u32) -> Ex {
        let b = T::Bool;
        match self.r.n(if d == 0 { 7 } else { 12 }) {
            0..=4 => {
                let (v, w) = match self.counter() {
                    Some(v) => { let t = v.t.clone(); (v, self.bound(&t)) }
                    None => { let t = self.r.of(&INTS).clone(); (self.int(&t, 1), self.int(&t, 0)) }
                };
                let op = *self.r.of(&[Op::Lt, Op::Lt, Op::Lt, Op::Le, Op::Gt, Op::Ge, Op::Eq, Op::Ne]);
                self.e(&b, K::Bin(op, some(v), some(w)))
            }
            5 => {
                let t = self.r.of(&INTS).clone();
                let (v, w) = (self.int(&t, d.max(1)), self.int(&t, 0));
                let op = *self.r.of(&[Op::Lt, Op::Le, Op::Gt, Op::Ge, Op::Eq, Op::Ne]);
                self.e(&b, K::Bin(op, some(v), some(w)))
            }
            6 => self.place(&b, false).unwrap_or_else(|| self.e(&b.clone(), K::Num(1))),
            7..=9 => {
                let (x, y) = (self.cond(d - 1), self.aside(|g| g.cond(d - 1)));
                let op = *self.r.of(&[Op::All, Op::All, Op::Any]);
                self.e(&b, K::Bin(op, some(x), some(y)))
            }
            10 => { let x = self.cond(d - 1); self.e(&b, K::Not(some(x))) }
            _ => self.call(&b, 1).unwrap_or_else(|| self.e(&b.clone(), K::Num(0))),
        }
    }
    // ---- values of any type ----
    fn any(&mut self, t: &T, d: u32) -> Option<Ex> {
        if is_int(t) { return Some(self.int(t, d)) }
        if *t == T::Bool { return Some(self.cond(d.min(2))) }
        if *t == T::Own {
            return Some(match self.r.n(4) {
                0 => match self.give(t) { Some(e) => e, None => self.open() },
                1 => match self.call(t, d) { Some(e) => e, None => self.open() },
                _ => self.open(),
            });
        }
        let own = owns(&self.p, t);
        if own && self.r.yes(35) && let Some(e) = self.give(t) { return Some(e) }
        if !own && self.r.yes(if d == 0 { 70 } else { 35 }) && let Some(e) = self.place(t, false) { return Some(e) }
        if d > 0 && self.r.yes(30) && let Some(e) = self.call(t, d) { return Some(e) }
        if d > 0 && !own && self.r.yes(10) {
            let c = self.cond(1);
            let (a, b) = self.aside(|g| Some((g.any(t, d - 1)?, g.any(t, d - 1)?)))?;
            return Some(self.e(t, K::If(some(c), some(a), some(b))));
        }
        let d = d.saturating_sub(1);
        match t {
            T::Struct(_) | T::Tup(_) => {
                let f = self.p.fields(t);
                let l = f.iter().map(|f| self.any(f, d)).collect::<Option<Vec<_>>>()?;
                Some(self.e(t, K::Make(0, l)))
            }
            T::Opt(of) => {
                let e = self.r.yes(if d == 0 && matches!(**of, T::Ref(_)) { 30 } else { 70 });
                if !e { return Some(self.e(t, K::Make(0, vec![]))) }
                if self.r.yes(25) && let Some(l) = self.place(&T::List(6, of.clone()), true) { return Some(self.e(t, K::Pop(some(l)))) }
                let v = self.any(of, d)?;
                Some(self.e(t, K::Make(1, vec![v])))
            }
            T::Enum(_) => {
                let l = self.p.variants(t);
                let n = self.r.n(l.len() as u64) as usize;
                let a = l[n].iter().map(|f| self.any(f, d)).collect::<Option<Vec<_>>>()?;
                Some(self.e(t, K::Make(n, a)))
            }
            T::Ref(of) => {
                let (n, f) = if let T::Struct(_) = **of { (0, self.p.fields(of)) } else { let l = self.p.variants(of); let n = self.r.n(if d == 0 { 1 } else { l.len() as u64 }) as usize; (n, l[n].clone()) };
                let a = f.iter().map(|f| self.any(f, d)).collect::<Option<Vec<_>>>()?;
                Some(self.e(t, K::New(n, a)))
            }
            T::Slice(m, of) => self.slice(*m, of, d).map(|s| s.0),
            T::Arr(..) => self.place(t, false),
            _ => None,
        }
    }
    fn open(&mut self) -> Ex {
        let n = self.int(&U8, 1);
        self.e(&T::Own, K::Call("open".into(), vec![n]))
    }
    /// A variable that is given away.
    fn give(&mut self, t: &T) -> Option<Ex> {
        if self.closure { return None }
        let l: Vec<usize> = (self.floor..self.vars.len()).filter(|i| { let v = &self.vars[*i]; !v.gone && !v.global && v.t == *t }).collect();
        if l.is_empty() { return None }
        let i = *self.r.of(&l);
        let n = self.vars[i].name.clone();
        if !self.may_write(&n) { return None }
        self.vars[i].gone = true;
        Some(self.var(&n, t))
    }
    /// A slice, and what it views.
    fn slice(&mut self, write: bool, of: &T, d: u32) -> Option<(Ex, Vec<String>)> {
        for _ in 0..4 {
            if d > 0 && self.r.yes(12) && let Some(e) = self.call(&T::Slice(write, Box::new(of.clone())), d) {
                let r = roots(&e);
                let more: Vec<String> = self.vars.iter().filter(|v| r.contains(&v.name)).flat_map(|v| v.of.clone()).collect();
                return Some((e, r.into_iter().chain(more).collect()));
            }
            let l: Vec<Var> = self.vars.iter().filter(|v| match &v.t { T::Arr(_, t) | T::List(_, t) => **t == *of && (!write || v.change), T::Slice(m, t) => **t == *of && (!write || *m), _ => false }).cloned().collect();
            if l.is_empty() { return None }
            let v = self.r.of(&l).clone();
            if if write { !self.may_write(&v.name) } else { !self.may_read(&v.name) } { continue }
            self.used(&v, write);
            let a = self.var(&v.name, &v.t);
            let mut r = vec![v.name.clone()];
            r.extend(v.of.clone());
            let t = T::Slice(write, Box::new(of.clone()));
            if v.t == t && self.r.yes(30) { return Some((a, r)) }
            let room = self.room(&v.t);
            let from = if self.r.yes(50) { Some(some(self.end(&a, room, true))) } else { None };
            let to = if self.r.yes(50) { Some(some(self.end(&a, room, false))) } else { None };
            // What the compiler sees to be wrong is a mistake.
            let max = match &v.t { T::Arr(n, _) | T::List(n, _) => *n as i64, _ => 1000 };
            let seen = |e: &Option<Box<Ex>>| e.as_ref().and_then(|e| known(e));
            let from = if seen(&from).is_some_and(|n| n < 0 || n > max) { None } else { from };
            let to = if seen(&to).is_some_and(|n| n < 0 || n > max) { None } else { to };
            let (from, to) = match (seen(&from), seen(&to)) { (Some(a), Some(b)) if a > b => (to, from), _ => (from, to) };
            return Some((self.e(&t, K::Cut(some(a), from, to)), r));
        }
        None
    }
    /// One end of a cut.
    fn end(&mut self, a: &Ex, room: Option<i64>, low: bool) -> Ex {
        let near = room.unwrap_or(if low { 2 } else { 5 });
        match self.r.n(8) {
            0..=2 => { let n = if low { self.r.n(near as u64 / 2 + 1) } else { near as u64 / 2 + self.r.n(near as u64 - near as u64 / 2 + 1) } as i64; self.num(&U16, n) }
            3 | 4 => self.counter().unwrap_or(Ex { t: U16, k: K::Num(1), id: 0 }),
            5 if clean(a) => {
                let n = self.e(&U16, K::Len(some(a.clone())));
                let k = self.r.n(3) as i64;
                let k = self.num(&U16, k);
                self.e(&U16, K::Bin(Op::Sub, some(n), some(k)))
            }
            _ => { let i = self.index(a); if let K::Num(_) = i.k { return self.num(&U16, 1) } i }
        }
    }
    // ---- calls ----
    fn call(&mut self, ret: &T, d: u32) -> Option<Ex> {
        let l: Vec<Info> = self.infos.iter().filter(|f| f.ret == *ret).cloned().collect();
        if l.is_empty() || d == 0 { return None }
        let f = self.r.of(&l).clone();
        self.call_of(&f, d)
    }
    fn call_of(&mut self, f: &Info, d: u32) -> Option<Ex> {
        for n in &f.writes { if !self.may_write(n) { return None } }
        for n in &f.reads { if !self.may_read(n) { return None } }
        let was = self.held.len();
        // What it uses itself is not lent to it.
        for n in &f.writes { self.held.push((n.clone(), true)) }
        let args = self.args(&f.params, d, f);
        self.held.truncate(was);
        let args = args?;
        self.reads.extend(f.reads.iter().cloned());
        self.writes.extend(f.writes.iter().cloned());
        Some(self.e(&f.ret.clone(), K::Call(f.name.clone(), args)))
    }
    fn args(&mut self, params: &[T], d: u32, f: &Info) -> Option<Vec<Ex>> {
        let mut out = vec![];
        for t in params {
            let e = match t {
                T::Lent(m, of) => match &**of {
                    T::Fun(a, r) => {
                        if self.r.yes(30) && let Some(g) = { let l: Vec<Info> = self.infos.iter().filter(|i| i.params == *a && i.ret == **r).cloned().collect(); if l.is_empty() { None } else { Some(self.r.of(&l).clone()) } } {
                            if g.writes.iter().any(|n| self.held.iter().any(|h| h.0 == *n)) { return None }
                            self.reads.extend(g.reads.iter().cloned());
                            self.writes.extend(g.writes.iter().cloned());
                            let v = self.var(&g.name, of);
                            self.e(t, K::Lend(some(v)))
                        } else {
                            self.closure(a, r, t)
                        }
                    }
                    _ => {
                        let l = self.place(of, *m)?;
                        if *m && let K::Var(_) = l.k { } else if *m && roots(&l).iter().any(|n| f.reads.contains(n)) { return None }
                        for n in roots(&l) { if f.reads.contains(&n) && *m { return None } self.held.push((n, *m)) }
                        self.e(t, K::Lend(some(l)))
                    }
                },
                T::Slice(m, of) => {
                    let whole = if self.r.yes(40) {
                        let l: Vec<T> = self.vars.iter().filter(|v| matches!(&v.t, T::Arr(_, t) | T::List(_, t) if *t == *of)).map(|v| v.t.clone()).collect();
                        if l.is_empty() { None } else { let t = self.r.of(&l).clone(); self.place(&t, *m) }
                    } else { None };
                    let e = match whole { Some(a) => self.e(t, K::Lend(some(a))), None => self.slice(*m, of, d - 1)?.0 };
                    let mut r = roots(&e);
                    r.extend(self.vars.iter().filter(|v| r.contains(&v.name)).flat_map(|v| v.of.clone()).collect::<Vec<_>>());
                    for n in r { if f.reads.contains(&n) && *m { return None } self.held.push((n, *m)) }
                    e
                }
                t => self.any(t, d - 1)?,
            };
            out.push(e)
        }
        Some(out)
    }
    fn closure(&mut self, a: &[T], r: &T, t: &T) -> Ex {
        let (was, inside, left) = (self.vars.len(), std::mem::replace(&mut self.closure, true), self.left);
        let ret = std::mem::replace(&mut self.ret, r.clone());
        let loops = std::mem::replace(&mut self.loops, 0);
        let leave = std::mem::replace(&mut self.leave, true);
        let l: Vec<(String, T)> = a.iter().map(|t| (self.name("c"), t.clone())).collect();
        for (n, t) in &l { self.declare(n, t, true) }
        self.left = self.left.min(3);
        let mut b = if self.r.yes(50) || *r == T::None { let n = 1 + self.r.n(2); (0..n).flat_map(|_| self.stmt(1)).collect() } else { vec![] };
        if *r != T::None {
            let e = self.any(r, 1).unwrap();
            b.push(self.s(Sk::Return(Some(e))))
        } else if b.is_empty() { b.push(self.s(Sk::Return(None))) }
        self.vars.truncate(was);
        (self.closure, self.ret, self.loops, self.left, self.leave) = (inside, ret, loops, left, leave);
        self.e(t, K::Closure(l, b))
    }
    fn small_closure(&mut self, a: &[T], r: &T) -> Ex {
        let was = self.vars.len();
        let inside = std::mem::replace(&mut self.closure, true);
        let l: Vec<(String, T)> = a.iter().map(|t| (self.name("c"), t.clone())).collect();
        for (n, t) in &l { self.declare(n, t, false) }
        let e = self.any(r, 1).unwrap();
        self.vars.truncate(was);
        self.closure = inside;
        let b = vec![self.s(Sk::Return(Some(e)))];
        self.e(&T::Fun(a.to_vec(), Box::new(r.clone())), K::Closure(l, b))
    }
    // ---- chains ----
    /// Where it starts, its steps, and the type of what comes out.
    fn steps(&mut self) -> Option<(Ex, Vec<Link>, T)> {
        let (from, mut t) = if self.r.yes(25) {
            let t = self.r.of(&SHORT).clone();
            let n = self.r.n(4) as i64;
            let (a, b) = (self.num(&t, n), if self.r.yes(60) { let k = n + self.r.n(9) as i64; self.num(&t, k) } else { let e = self.int(&t, 0); let m = self.num(&t, 7); self.e(&t, K::Bin(Op::And, some(e), some(m))) });
            let none = self.e(&T::None, K::Text(String::new()));
            (self.e(&T::None, K::Cut(some(none), Some(some(a)), Some(some(b)))), t)
        } else {
            let e = self.collection(false)?;
            let t = match &e.t { T::Arr(n, t) if *n < 40 => (**t).clone(), T::Slice(_, t) | T::List(_, t) => (**t).clone(), _ => return None };
            if !is_int(&t) { return None }
            (e, t)
        };
        // A slice to write through counts as written.
        for n in roots(&from) { self.held.push((n, matches!(from.t, T::Slice(true, _)))) }
        let mut l = vec![];
        if self.r.yes(20) { l.push(Link { name: "rev", args: vec![] }) }
        if self.r.yes(20) { let n = 1 + self.r.n(3) as i64; let n = self.num(&U8, n); l.push(Link { name: "step_by", args: vec![n] }) }
        for _ in 0..self.r.n(3) {
            match self.r.n(4) {
                0 | 1 if is_int(&t) => {
                    let to = self.r.of(&INTS).clone();
                    let c = self.small_closure(&[t.clone()], &to);
                    l.push(Link { name: "map", args: vec![c] });
                    t = to
                }
                2 if is_int(&t) => { let c = self.small_closure(&[t.clone()], &T::Bool); l.push(Link { name: "filter", args: vec![c] }) }
                _ if is_int(&t) => {
                    if let Some(o) = self.collection(false) && let T::Arr(_, of) | T::Slice(_, of) | T::List(_, of) = o.t.clone() && is_int(&of) {
                        if matches!(o.t, T::Slice(true, _)) && roots(&o).iter().any(|n| self.held.iter().any(|h| h.0 == *n)) { continue }
                        for n in roots(&o) { self.held.push((n, matches!(o.t, T::Slice(true, _)))) }
                        l.push(Link { name: "zip", args: vec![o] });
                        t = T::Tup(vec![t, *of])
                    }
                }
                _ => (),
            }
        }
        if is_int(&t) && self.r.yes(20) {
            l.push(Link { name: "enumerate", args: vec![] });
            t = T::Tup(vec![U16, t])
        }
        Some((from, l, t))
    }
    /// A chain that ends in a number.
    fn chain(&mut self, t: &T) -> Option<Ex> {
        let was = self.held.len();
        let r = self.chain_(t);
        self.held.truncate(was);
        r
    }
    fn chain_(&mut self, t: &T) -> Option<Ex> {
        let (from, mut l, mut of) = self.steps()?;
        if let T::Tup(_) = of {
            let c = self.name("c");
            let T::Tup(k) = of.clone() else { unreachable!() };
            // Only its parts are looked at.
            let n = self.r.n(2) as usize;
            let v = self.var(&c, &of);
            let e = self.e(&k[n], K::Field(some(v), n));
            let b = vec![self.s(Sk::Return(Some(e)))];
            let e = self.e(&T::None, K::Closure(vec![(c, of.clone())], b));
            l.push(Link { name: "map", args: vec![e] });
            of = k[n].clone()
        }
        // Bytes are added as words.
        let added = match of { U8 => U16, T::Int(8, _) => T::Int(16, true), _ => of.clone() };
        let end = if added == *t && self.r.yes(50) { Link { name: "sum", args: vec![] } } else if *t == U16 && self.r.yes(40) { Link { name: "count", args: vec![] } } else {
            let first = self.number(t);
            let c = self.small_closure(&[t.clone(), of], t);
            Link { name: "fold", args: vec![first, c] }
        };
        // The first value of a fold comes before what it is made of.
        Some(self.e(t, K::Chain(some(from), l, Box::new(end))))
    }
    // ---- statements ----
    fn block(&mut self, d: u32, n: u64) -> Vec<S> {
        let was = self.vars.len();
        let mut out = vec![];
        let floor = std::mem::replace(&mut self.floor, was);
        for _ in 0..n { if self.left > 0 { let s = self.stmt(d); out.extend(s) } }
        self.floor = floor;
        if self.loops > 0 && self.r.yes(6) { let k = if self.r.yes(50) { Sk::Break } else { Sk::Continue }; out.push(self.s(k)) }
        else if self.leave && d < 3 && self.r.yes(4) && let Some(s) = self.back() { out.push(s) }
        self.vars.truncate(was);
        out
    }
    fn back(&mut self) -> Option<S> {
        let t = self.ret.clone();
        let e = match t { T::None => None, T::Slice(..) => return None, t => Some(self.any(&t, 2)?) };
        Some(self.s(Sk::Return(e)))
    }
    fn assign(&mut self) -> Vec<S> {
        let t = if self.r.yes(75) { self.r.of(&INTS).clone() } else if self.r.yes(20) { T::Bool } else { self.r.of(&self.kinds.clone()).clone() };
        if owns(&self.p, &t) { return vec![] }
        let Some(p) = self.place(&t, true) else { return vec![] };
        let int = is_int(&t);
        if int && self.r.yes(50) {
            let op = *self.r.of(&[Op::Add, Op::Add, Op::Add, Op::Sub, Op::Sub, Op::Xor, Op::Mul, Op::And, Op::Or, Op::Shl, Op::Shr, Op::Div, Op::Rem]);
            let e = match op {
                Op::Shl | Op::Shr => { let n = self.r.n(9) as i64; self.num(&U8, n) }
                Op::Div | Op::Rem => { let n = 1 + self.r.n(9) as i64; self.num(&t, n) }
                _ => if self.r.yes(45) { let n = 1 + self.r.n(3) as i64; self.num(&t, n) } else { self.int(&t, 2) },
            };
            return vec![self.s(Sk::Set(p, Some(op), e))];
        }
        let Some(e) = self.any(&t, 2) else { return vec![] };
        vec![self.s(Sk::Set(p, None, e))]
    }
    fn let_(&mut self, t: &T, e: Ex, change: bool) -> S {
        let n = self.name("v");
        self.declare(&n, t, change);
        let typed = matches!(e.k, K::Make(..)) || matches!(t, T::Opt(_) | T::Slice(true, _)) || self.r.yes(50);
        self.s(Sk::Let { change, name: n, typed, e })
    }
    fn stmt(&mut self, d: u32) -> Vec<S> {
        self.left -= 1;
        let out = match self.r.n(if d < 3 { 35 } else { 17 }) {
            0..=2 => {
                let t = if self.r.yes(70) { self.r.of(&INTS).clone() } else { self.r.of(&self.kinds.clone()).clone() };
                if let T::Arr(..) = t && self.r.yes(80) { return vec![] }
                let Some(e) = self.any(&t, 2) else { return vec![] };
                if let T::Tup(l) = &t && !matches!(e.k, K::Make(..)) && self.r.yes(50) {
                    let names = l.iter().map(|t| self.r.yes(85).then(|| { let n = self.name("v"); self.declare(&n, t, false); n })).collect();
                    return vec![self.s(Sk::Apart(names, e))]
                }
                let c = self.r.yes(65);
                vec![self.let_(&t, e, c)]
            }
            3..=6 => self.assign(),
            7 => self.array(),
            8 | 9 => {
                let ofs: Vec<T> = self.vars.iter().filter_map(|v| match &v.t { T::Arr(_, t) | T::List(_, t) | T::Slice(_, t) if !owns(&self.p, t) => Some((**t).clone()), _ => None }).collect();
                if ofs.is_empty() { return vec![] }
                let of = self.r.of(&ofs).clone();
                let w = self.r.yes(50);
                let Some((e, r)) = self.slice(w, &of, 2) else { return vec![] };
                let c = self.r.yes(50);
                let t = e.t.clone();
                let s = self.let_(&t, e, c);
                let v = self.vars.last_mut().unwrap();
                (v.of, v.writes) = (r, w);
                vec![s]
            }
            10 => {
                // The same slice, cut again.
                let l: Vec<Var> = self.vars.iter().filter(|v| v.change && !v.global && matches!(v.t, T::Slice(..))).cloned().collect();
                if l.is_empty() || self.closure { return vec![] }
                let v = self.r.of(&l).clone();
                if !self.may_write(&v.name) { return vec![] }
                let a = self.var(&v.name, &v.t);
                let (x, y) = if self.r.yes(60) { (Some(some(self.end(&a, None, true))), None) } else { (None, Some(some(self.end(&a, None, false)))) };
                let to = self.var(&v.name, &v.t);
                let e = self.e(&v.t, K::Cut(some(a), x, y));
                let s = self.s(Sk::Set(to, None, e));
                if self.r.yes(70) {
                    let a = self.var(&v.name, &v.t);
                    let n = self.e(&U16, K::Len(some(a)));
                    let z = self.num(&U16, 0);
                    let c = self.e(&T::Bool, K::Bin(Op::Gt, some(n), some(z)));
                    vec![self.s(Sk::If(c, vec![s], vec![]))]
                } else { vec![s] }
            }
            11 | 12 => self.print(),
            13 => self.lists(),
            14 => {
                let l: Vec<Info> = self.infos.iter().filter(|f| !matches!(f.ret, T::Slice(..))).cloned().collect();
                if l.is_empty() { return vec![] }
                let f = self.r.of(&l).clone();
                let Some(e) = self.call_of(&f, 2) else { return vec![] };
                if f.ret == T::None { vec![self.s(Sk::Do(e))] } else { vec![self.let_(&f.ret, e, false)] }
            }
            15 => self.owned(),
            16 => {
                if !matches!(self.ret, T::Opt(_)) || !self.leave { return vec![] }
                let t = self.r.of(&SHORT).clone();
                let Some(e) = self.any(&T::Opt(Box::new(t.clone())), 2) else { return vec![] };
                if matches!(e.k, K::Make(..) | K::If(..)) { return vec![] }
                let e = self.e(&t, K::Try(some(e)));
                vec![self.let_(&t, e, true)]
            }
            17..=21 => {
                let c = self.cond(2);
                let n = 1 + self.r.n(3);
                let a = self.block(d + 1, n);
                let b = if self.r.yes(40) { let n = 1 + self.r.n(2); self.block(d + 1, n) } else { vec![] };
                vec![self.s(Sk::If(c, a, b))]
            }
            22..=25 if self.loops < 2 => self.count(d),
            26 | 27 if self.loops < 2 => self.while_(d),
            28 if self.loops < 2 => self.each(d),
            29..=32 => self.pattern(d),
            33 if self.r.yes(60) => { let c = self.cond(1); vec![self.s(Sk::Assert(c))] }
            _ => { let b = self.block(d + 1, 3); vec![self.s(Sk::Block(b))] }
        };
        out
    }
    fn array(&mut self) -> Vec<S> {
        let of = if self.r.yes(80) { self.r.of(&SHORT).clone() } else { T::Bool };
        if self.r.yes(35) {
            let t = T::List(if self.r.yes(60) { 6 } else { 2 + self.r.n(9) as usize }, Box::new(of.clone()));
            let n = self.r.n(3);
            let l = (0..n).map(|_| self.any(&of, 1).unwrap()).collect();
            let e = self.e(&t, K::Make(0, l));
            return vec![self.let_(&t, e, true)];
        }
        let n = 1 + self.r.n(11) as usize;
        let t = T::Arr(n, Box::new(of.clone()));
        let l = if self.r.yes(50) { vec![self.number_or(&of)] } else { (0..n).map(|_| self.number_or(&of)).collect() };
        let e = self.e(&t, K::Make(0, l));
        vec![self.let_(&t, e, true)]
    }
    fn number_or(&mut self, t: &T) -> Ex { if *t == T::Bool { let n = self.r.n(2) as i64; self.e(t, K::Num(n)) } else { self.number(t) } }
    fn print(&mut self) -> Vec<S> {
        let n = 1 + self.r.n(2);
        let l = (0..n).map(|_| {
            if self.r.yes(8) { let e = loop { let e = self.cond(1); if flat(&e) { break e } }; return (e, "") }
            let t = self.r.of(&INTS).clone();
            let e = loop { let e = self.int(&t, 1); if flat(&e) { break e } };
            let how = if t == U8 || t == U16 { *self.r.of(&["", "", "", ":5", ":05", ":x", ":04x"]) } else { "" };
            (e, how)
        }).collect();
        vec![self.s(Sk::Print(l))]
    }
    fn lists(&mut self) -> Vec<S> {
        let l: Vec<Var> = self.vars.iter().filter(|v| matches!(v.t, T::List(..)) && v.change).cloned().collect();
        if l.is_empty() { return vec![] }
        let v = self.r.of(&l).clone();
        if !self.may_write(&v.name) { return vec![] }
        self.used(&v, true);
        let T::List(_, of) = &v.t else { unreachable!() };
        let a = self.var(&v.name, &v.t);
        if self.loops < 2 && self.r.yes(12) {
            // Until nothing is in it, and nobody puts more into it.
            let e = self.e(&T::Opt(of.clone()), K::Pop(some(a)));
            let was = (self.vars.len(), self.held.len());
            self.held.push((v.name.clone(), false));
            let names = self.names(std::slice::from_ref(of), None);
            let b = self.body(1);
            self.vars.truncate(was.0);
            self.held.truncate(was.1);
            return vec![self.s(Sk::WhileLet(Pat::Of(vec![1], names), e, b))]
        }
        if self.r.yes(65) {
            let Some(e) = self.any(of, 1) else { return vec![] };
            let e = self.e(&T::Bool, K::Push(some(a), some(e)));
            if self.r.yes(80) { vec![self.s(Sk::Do(e))] } else { vec![self.let_(&T::Bool, e, false)] }
        } else {
            let e = self.e(&T::Opt(of.clone()), K::Pop(some(a)));
            vec![self.s(Sk::Do(e))]
        }
    }
    fn owned(&mut self) -> Vec<S> {
        if !self.p.owner { return vec![] }
        match self.r.n(5) {
            0 => { let e = self.any(&T::Own, 1).unwrap(); let c = self.r.yes(60); vec![self.let_(&T::Own, e, c)] }
            1 => { let Some(f) = self.give(&T::Own) else { return vec![] }; let e = self.e(&T::None, K::Call("close".into(), vec![f])); vec![self.s(Sk::Do(e))] }
            2 => {
                let l: Vec<Var> = self.vars.iter().filter(|v| v.t == T::Own && !v.gone && v.change).cloned().collect();
                if l.is_empty() { return vec![] }
                let v = self.r.of(&l).clone();
                if !self.may_write(&v.name) { return vec![] }
                let p = self.var(&v.name, &T::Own);
                if self.r.yes(50) { let e = self.open(); return vec![self.s(Sk::Set(p, None, e))] }
                let l = self.e(&T::Lent(true, Box::new(T::Own)), K::Lend(some(p)));
                let n = self.int(&U8, 1);
                let e = self.e(&T::None, K::Call("renumber".into(), vec![l, n]));
                vec![self.s(Sk::Do(e))]
            }
            3 => {
                let t = T::Opt(Box::new(T::Own));
                let l: Vec<Var> = self.vars.iter().filter(|v| v.t == t && !v.gone && v.change).cloned().collect();
                if l.is_empty() { let Some(e) = self.any(&t, 2) else { return vec![] }; return vec![self.let_(&t, e, true)] }
                let v = self.r.of(&l).clone();
                if !self.may_write(&v.name) { return vec![] }
                self.used(&v, true);
                let Some(e) = self.any(&t, 2) else { return vec![] };
                if e_names(&e).contains(&v.name) { return vec![] }
                let p = self.var(&v.name, &t);
                let e = self.e(&t, K::Replace(some(p), some(e)));
                vec![self.let_(&t, e, false)]
            }
            _ => {
                let l: Vec<Var> = self.vars.iter().filter(|v| v.t == T::Own && !v.gone).cloned().collect();
                if l.is_empty() { return vec![] }
                let v = self.r.of(&l).clone();
                if !self.may_read(&v.name) { return vec![] }
                let p = self.var(&v.name, &T::Own);
                let l = self.e(&T::Lent(false, Box::new(T::Own)), K::Lend(some(p)));
                let e = self.e(&U8, K::Call("number".into(), vec![l]));
                vec![self.let_(&U8, e, false)]
            }
        }
    }
    /// The body of a loop, whose own variable stays as it is.
    fn body(&mut self, d: u32) -> Vec<S> {
        self.loops += 1;
        let floor = std::mem::replace(&mut self.floor, self.vars.len());
        let n = 1 + self.r.n(3);
        let mut b = self.block(d + 1, n);
        self.floor = floor;
        self.loops -= 1;
        if b.is_empty() { b = self.print() }
        b
    }
    fn count(&mut self, d: u32) -> Vec<S> {
        let t = self.r.of(&SHORT).clone();
        let lo = if self.r.yes(75) { let n = self.r.n(3) as i64; self.num(&t, n) } else { self.int(&t, 0) };
        let hi = self.bound(&t);
        // Both ends are numbers: the compiler wants them in order.
        if let (K::Num(a), K::Num(b)) = (&lo.k, &hi.k) && a > b { return vec![] }
        let i = self.name("q");
        let was = self.vars.len();
        self.declare(&i, &t, false);
        self.vars.last_mut().unwrap().fixed = true;
        let b = self.body(d);
        self.vars.truncate(was);
        vec![self.s(Sk::For(i, lo, hi, b))]
    }
    /// Loops that count for themselves, up or down.
    fn while_(&mut self, d: u32) -> Vec<S> {
        let t = self.r.of(&SHORT).clone();
        let i = self.name("q");
        let kind = self.r.n(7);
        let first = match kind { 0 | 1 => { let n = self.r.n(3) as i64; self.num(&t, n) } _ => self.bound(&t) };
        let mut out = vec![self.s(Sk::Let { change: true, name: i.clone(), typed: true, e: first })];
        self.declare(&i, &t, true);
        self.vars.last_mut().unwrap().fixed = true;
        let v = |g: &mut Self| g.var(&i, &t);
        let step = |g: &mut Self, op: Op| { let n = if g.r.yes(80) { 1 } else { 2 }; let (p, n) = (g.var(&i, &t), g.num(&t, n)); g.s(Sk::Set(p, Some(op), n)) };
        let cmp = |g: &mut Self, op: Op, n: i64| { let (a, b) = (g.var(&i, &t), g.num(&t, n)); g.e(&T::Bool, K::Bin(op, some(a), some(b))) };
        let s = match kind {
            0 | 1 => {
                let (a, hi) = (v(self), self.bound(&t));
                let op = *self.r.of(&[Op::Lt, Op::Lt, Op::Lt, Op::Le, Op::Ne]);
                let mut c = self.e(&T::Bool, K::Bin(op, some(a), some(hi)));
                if self.r.yes(25) { let more = self.cond(0); c = self.e(&T::Bool, K::Bin(Op::All, some(c), some(more))) }
                let mut b = self.body(d);
                let s = step(self, Op::Add);
                if self.r.yes(85) { while matches!(b.last().map(|s| &s.k), Some(Sk::Break | Sk::Continue | Sk::Return(_))) { b.pop(); } b.push(s) } else { b.insert(0, s) }
                Sk::While(c, b)
            }
            2 | 3 => {
                let op = *self.r.of(&[Op::Gt, Op::Ne]);
                let c = cmp(self, op, 0);
                let mut b = self.body(d);
                let s = step(self, Op::Sub);
                if self.r.yes(80) { b.insert(0, s) } else { while matches!(b.last().map(|s| &s.k), Some(Sk::Break | Sk::Continue | Sk::Return(_))) { b.pop(); } b.push(s) }
                Sk::While(c, b)
            }
            4 => {
                let n = self.r.n(2) as i64;
                let c = cmp(self, Op::Ge, n);
                let mut b = self.body(d);
                while matches!(b.last().map(|s| &s.k), Some(Sk::Break | Sk::Continue | Sk::Return(_))) { b.pop(); }
                let s = step(self, Op::Sub);
                b.push(s);
                Sk::While(c, b)
            }
            _ => {
                let mut b = self.body(d);
                while matches!(b.last().map(|s| &s.k), Some(Sk::Break | Sk::Continue | Sk::Return(_))) { b.pop(); }
                let c = cmp(self, Op::Eq, 0);
                let k = self.s(Sk::Break);
                b.push(self.s(Sk::If(c, vec![k], vec![])));
                let s = step(self, Op::Sub);
                b.push(s);
                Sk::Loop(b)
            }
        };
        out.push(self.s(s));
        self.vars.last_mut().unwrap().fixed = false;
        out
    }
    fn each(&mut self, d: u32) -> Vec<S> {
        let was = (self.vars.len(), self.held.len());
        let i = self.name("x");
        let r = if self.r.yes(30) {
            self.steps().map(|(from, l, t)| {
                let of = roots(&from).into_iter().chain(l.iter().flat_map(|l| &l.args).flat_map(roots)).collect::<Vec<_>>();
                let end = Box::new(Link { name: "", args: vec![] });
                let n = if let T::Tup(k) = &t {
                    let j = self.name("x");
                    self.declare(&i, &k[0], false);
                    self.vars.last_mut().unwrap().of = of.clone();
                    self.declare(&j, &k[1], false);
                    format!("({i}, {j})")
                } else { self.declare(&i, &t, false); i.clone() };
                self.vars.last_mut().unwrap().of = of;
                (n, false, self.e(&t, K::Chain(some(from), l, end)))
            })
        } else {
            let places = self.r.yes(40);
            match self.collection(places) {
                Some(e) if !matches!(e.t, T::Arr(n, _) if n > 40) => {
                    let (of, write) = match &e.t { T::Slice(m, t) => ((**t).clone(), *m), T::Arr(_, t) | T::List(_, t) => ((**t).clone(), true), _ => unreachable!() };
                    if owns(&self.p, &of) || !places && !is_int(&of) && of != T::Bool { return vec![] }
                    let n = if places { format!("{i}.*") } else { i };
                    let mut r = roots(&e);
                    if places && r.iter().any(|r| !self.may_write(r)) { return vec![] }
                    r.extend(self.vars.iter().filter(|v| r.contains(&v.name)).flat_map(|v| v.of.clone()).collect::<Vec<_>>());
                    self.declare(&n, &of, places && write);
                    let v = self.vars.last_mut().unwrap();
                    (v.of, v.writes) = (r, places);
                    Some((n, places, e))
                }
                _ => None,
            }
        };
        self.held.truncate(was.1);
        let Some((n, places, e)) = r else { self.vars.truncate(was.0); return vec![] };
        let b = self.body(d);
        self.vars.truncate(was.0);
        vec![self.s(Sk::Each(n, places, e, b))]
    }
    /// Names for what is in a variant.
    fn names(&mut self, l: &[T], from: Option<&Ex>) -> Vec<Option<(By, String)>> {
        // By where it is only in a place that is there to stay.
        let r = from.map(roots).unwrap_or_default();
        let whole: Vec<Var> = self.vars.iter().filter(|v| r.contains(&v.name)).cloned().collect();
        let deep = from.is_some_and(|e| through_ref(e));
        l.iter().map(|t| {
            if self.r.yes(20) { return None }
            let n = self.name("n");
            let own = owns(&self.p, t);
            let by = if from.is_none() || deep || whole.len() != 1 { By::Value } else {
                let v = &whole[0];
                let may = (v.change || matches!(v.t, T::Slice(true, _))) && self.may_write(&v.name);
                if own { By::View } else { match self.r.n(4) { 0 if may => By::Change, 1 => By::View, _ => By::Value } }
            };
            self.declare(&n, t, by != By::View);
            if by != By::Value {
                let v = self.vars.last_mut().unwrap();
                v.of = whole[0].of.clone();
                v.of.push(whole[0].name.clone());
                v.writes = by == By::Change
            }
            Some((by, n))
        }).collect()
    }
    fn pattern(&mut self, d: u32) -> Vec<S> {
        let was = self.vars.len();
        let l: Vec<T> = self.kinds.iter().filter(|t| matches!(t, T::Enum(_) | T::Opt(_)) || matches!(t, T::Ref(e) if matches!(**e, T::Enum(_)))).cloned().collect();
        if l.is_empty() || self.r.yes(20) {
            // By numbers.
            let t = self.r.of(&SHORT).clone();
            let e = self.int(&t, 1);
            if matches!(e.k, K::Num(_) | K::Const(..)) { return vec![] }
            let mut seen = vec![];
            let mut arms = vec![];
            for _ in 0..1 + self.r.n(4) {
                let n = if self.r.yes(80) { self.r.n(9) as i64 } else { self.value(&t) };
                if seen.contains(&n) || n < 0 { continue }
                seen.push(n);
                let b = self.block(d + 1, 2);
                arms.push((Pat::Nums(vec![n]), b))
            }
            let b = self.block(d + 1, 2);
            arms.push((Pat::Rest, b));
            return vec![self.s(Sk::Match(e, arms))];
        }
        let t = self.r.of(&l).clone();
        let own = owns(&self.p, &t);
        // A variable with an owner is given away, or only looked at.
        let there = if self.r.yes(80) {
            let l: Vec<Var> = self.vars.iter().filter(|v| v.t == t && !v.gone).cloned().collect();
            if own { if l.is_empty() { None } else { let v = self.r.of(&l).clone(); if self.may_read(&v.name) { self.used(&v, false); self.used(&v, true); Some(self.var(&v.name, &t)) } else { None } } } else { self.place(&t, false) }
        } else { None };
        let place = there.is_some();
        let e = match there { Some(e) => e, None => { let Some(e) = self.any(&t, 2) else { return vec![] }; e } };
        if own && !place && matches!(e.k, K::Var(_)) { return vec![] }
        if let K::Make(..) | K::New(..) | K::If(..) = e.k { return vec![] }
        if let Some(n) = roots(&e).first() && place && !own { let n = n.clone(); if self.vars.iter().any(|v| v.name == n && v.global) { self.writes.insert(n); } }
        let of = self.p.variants(&t);
        let from = if place { Some(e.clone()) } else { None };
        match self.r.n(5) {
            0 | 1 => {
                let n = self.r.n(of.len() as u64) as usize;
                let names = self.names(&of[n], from.as_ref());
                let c = if self.r.yes(30) { Some(self.cond(1)) } else { None };
                let a = self.block(d + 1, 3);
                self.vars.truncate(was);
                let b = if self.r.yes(40) { self.block(d + 1, 2) } else { vec![] };
                vec![self.s(Sk::IfLet(Pat::Of(vec![n], names), e, c, a, b))]
            }
            2 if self.leave && !matches!(self.ret, T::Slice(..)) && !own => {
                // One that has something in it.
                let l: Vec<usize> = (0..of.len()).filter(|n| !of[*n].is_empty()).collect();
                if l.is_empty() { return vec![] }
                let n = *self.r.of(&l);
                let mut b = self.print();
                let k = if self.loops > 0 && self.r.yes(60) { Sk::Break } else { match self.back() { Some(s) => s.k, None => return vec![] } };
                b.push(self.s(k));
                let mut names = self.names(&of[n], None);
                for (n, name) in names.iter_mut().flatten() {
                    *n = By::Value;
                    // It is a `let`.
                    self.vars.iter_mut().find(|v| v.name == *name).unwrap().change = false
                }
                vec![self.s(Sk::LetElse(Pat::Of(vec![n], names), e, b))]
            }
            _ => {
                let mut arms = vec![];
                let mut left: Vec<usize> = (0..of.len()).collect();
                while !left.is_empty() {
                    if arms.len() > 0 && self.r.yes(25) { let b = self.block(d + 1, 2); arms.push((Pat::Rest, b)); break }
                    let n = left.remove(self.r.n(left.len() as u64) as usize);
                    let mut l = vec![n];
                    let same: Vec<usize> = left.iter().copied().filter(|k| of[*k] == of[n]).collect();
                    if !same.is_empty() && self.r.yes(40) { let k = *self.r.of(&same); left.retain(|n| *n != k); l.push(k) }
                    let names = self.names(&of[n], from.as_ref());
                    let b = self.block(d + 1, 2);
                    self.vars.truncate(was);
                    arms.push((Pat::Of(l, names), b))
                }
                vec![self.s(Sk::Match(e, arms))]
            }
        }
    }
    // ---- the whole ----
    fn function(&mut self, main: bool) {
        let was = self.vars.len();
        (self.reads, self.writes) = Default::default();
        let mut params = vec![];
        let ret = if main { T::None } else {
            for _ in 0..1 + self.r.n(4) {
                let t = match self.r.n(20) {
                    0..=8 => self.r.of(&INTS).clone(),
                    9..=12 => { let m = self.r.yes(55); let t = self.r.of(&SHORT).clone(); T::Slice(m, Box::new(t)) }
                    13 | 14 => { let m = self.r.yes(60); let t = if self.r.yes(50) { self.r.of(&SHORT).clone() } else { self.r.of(&self.kinds.clone()).clone() }; if matches!(t, T::Slice(..) | T::Ref(_)) || matches!(t, T::Arr(n, _) if n > 40) { t } else { T::Lent(m, Box::new(t)) } }
                    15 | 16 => { let a = self.r.of(&SHORT).clone(); let r = if self.r.yes(30) { T::None } else { self.r.of(&SHORT).clone() }; T::Lent(false, Box::new(T::Fun(vec![a], Box::new(r)))) }
                    17 if self.p.owner => T::Own,
                    _ => self.r.of(&self.kinds.clone()).clone(),
                };
                if matches!(t, T::Arr(n, _) if n > 40) { continue }
                params.push((self.name("p"), t))
            }
            // A slice comes back only out of the one that came in.
            let slices: Vec<T> = params.iter().filter(|p| matches!(p.1, T::Slice(..))).map(|p| p.1.clone()).collect();
            if slices.len() == 1 && self.r.yes(35) { slices[0].clone() } else if self.r.yes(20) { T::None } else if self.r.yes(65) { self.r.of(&INTS).clone() } else { let t = self.r.of(&self.kinds.clone()).clone(); if let T::Arr(..) = t { U8 } else { t } }
        };
        for (n, t) in &params {
            match t {
                T::Lent(m, of) => self.declare(n, of, *m),
                t => self.declare(n, t, true),
            }
        }
        (self.ret, self.loops, self.floor, self.leave) = (ret.clone(), 0, was, true);
        // Many functions are small: those are put in where they are called.
        let small = !main && self.r.yes(50);
        self.left = if main { 12 } else if small { self.r.n(3) as i32 } else { 7 + self.r.n(9) as i32 };
        let mut body = vec![];
        // Something to work with.
        if !main && !small { for _ in 0..1 + self.r.n(2) { body.extend(self.array()) } }
        for _ in 0..if small { self.r.n(2) } else { 2 + self.r.n(3) } { let t = self.r.of(&SHORT).clone(); let e = self.int(&t, 1); let s = self.let_(&t, e, true); body.push(s) }
        while self.left > 0 { let s = self.stmt(0); body.extend(s) }
        if main {
            for _ in 0..2 {
                for f in self.infos.clone() {
                    if matches!(f.ret, T::Slice(..)) { continue }
                    let Some(e) = self.call_of(&f, 2) else { continue };
                    if f.ret == T::None { body.push(self.s(Sk::Do(e))) } else {
                        let own = owns(&self.p, &f.ret);
                        let s = self.let_(&f.ret, e, false);
                        body.push(s);
                        if !own { let n = self.vars.last().unwrap().name.clone(); let v = self.var(&n, &f.ret); let l = self.show(v, &f.ret); body.extend(l) }
                    }
                }
            }
            // What is in the global variables in the end, two to a function: main is long enough.
            let l: Vec<_> = self.p.vars.iter().filter(|v| v.1 && !owns(&self.p, &v.2)).map(|v| (v.0.clone(), v.2.clone())).collect();
            for (n, two) in l.chunks(2).enumerate() {
                let mut b = vec![];
                for (n, t) in two { let v = self.var(n, t); let s = self.show(v, t); b.extend(s) }
                let name = format!("end{n}");
                self.p.funs.push(Fun { name: name.clone(), open: false, from: None, params: vec![], ret: T::None, body: b });
                let e = self.e(&T::None, K::Call(name, vec![]));
                body.push(self.s(Sk::Do(e)))
            }
        } else if let T::Slice(m, of) = &ret {
            // Only of the parameter.
            let (n, t) = params.iter().find(|p| p.1 == ret).unwrap().clone();
            let v = self.vars.iter().filter(|v| v.name == n).cloned().collect::<Vec<_>>();
            self.vars.truncate(was);
            self.vars.extend(v);
            let a = self.var(&n, &t);
            let (x, y) = (if self.r.yes(60) { Some(some(self.end(&a, None, true))) } else { None }, if self.r.yes(40) { Some(some(self.end(&a, None, false))) } else { None });
            let e = self.e(&T::Slice(*m, of.clone()), K::Cut(some(a), x, y));
            body.push(self.s(Sk::Return(Some(e))))
        } else if ret != T::None {
            let e = self.any(&ret, 2).unwrap_or_else(|| panic!("no {ret:?}"));
            body.push(self.s(Sk::Return(Some(e))))
        }
        self.vars.truncate(was);
        let name = if main { "main".into() } else { format!("f{}", self.infos.len()) };
        let open = !main && self.r.yes(20);
        self.infos.push(Info { name: name.clone(), params: params.iter().map(|p| p.1.clone()).collect(), ret: ret.clone(), reads: self.reads.clone(), writes: self.writes.clone() });
        let from = if let T::Slice(..) = ret && (self.r.yes(40) || params.iter().filter(|p| matches!(p.1, T::Slice(..) | T::Lent(..))).count() > 1) { params.iter().find(|p| p.1 == ret).map(|p| p.0.clone()) } else { None };
        self.p.funs.push(Fun { name, open, from, params, ret, body })
    }
    /// All that is in a value, printed or added up.
    fn show(&mut self, e: Ex, t: &T) -> Vec<S> {
        if is_int(t) || *t == T::Bool { return vec![self.s(Sk::Print(vec![(e, "")]))] }
        match t {
            T::Arr(..) | T::List(..) | T::Slice(..) => {
                let (T::Arr(_, of) | T::List(_, of) | T::Slice(_, of)) = t else { unreachable!() };
                let (h, x) = (self.name("h"), self.name("x"));
                let plain = is_int(of) || **of == T::Bool;
                let x = if plain { x } else { format!("{x}.*") };
                let zero = self.num(&U16, 0);
                let mut out = vec![self.s(Sk::Let { change: true, name: h.clone(), typed: true, e: zero })];
                let v = self.var(&x, of);
                let b = if is_int(of) {
                    let (a, k) = (self.var(&h, &U16), self.num(&U16, 31));
                    let a = self.e(&U16, K::Bin(Op::Mul, some(a), some(k)));
                    let v = if **of == U16 { v } else { self.e(&U16, K::Conv(false, some(v))) };
                    let e = self.e(&U16, K::Bin(Op::Add, some(a), some(v)));
                    let h = self.var(&h, &U16);
                    vec![self.s(Sk::Set(h, None, e))]
                } else { self.show(v, of) };
                out.push(self.s(Sk::Each(x, !plain, e, b)));
                let h = self.var(&h, &U16);
                out.push(self.s(Sk::Print(vec![(h, "")])));
                out
            }
            T::Struct(_) | T::Tup(_) => self.p.fields(t).iter().enumerate().flat_map(|(i, f)| { let a = self.e(f, K::Field(some(e.clone()), i)); self.show(a, f) }).collect(),
            T::Enum(_) | T::Opt(_) => {
                let of = self.p.variants(t);
                let arms = of.iter().enumerate().map(|(n, l)| {
                    let names: Vec<String> = l.iter().map(|_| self.name("n")).collect();
                    let k = self.num(&U8, n as i64);
                    let mut b = vec![self.s(Sk::Print(vec![(k, "")]))];
                    for (n, t) in names.iter().zip(l) { let v = self.var(n, t); let s = self.show(v, t); b.extend(s) }
                    (Pat::Of(vec![n], names.into_iter().map(|n| Some((By::Value, n))).collect()), b)
                }).collect();
                vec![self.s(Sk::Match(e, arms))]
            }
            // One node, not where it leads.
            T::Ref(of) if matches!(**of, T::Struct(_)) => self.p.fields(of).iter().enumerate().filter(|f| is_int(f.1)).flat_map(|(i, f)| { let a = self.e(f, K::Field(some(e.clone()), i)); self.show(a, f) }).collect(),
            _ => vec![],
        }
    }
}
/// The variables that a place or a slice starts from.
pub fn roots(e: &Ex) -> Vec<String> {
    match &e.k {
        K::Var(n) => vec![n.clone()],
        K::Field(a, _) | K::Index(a, _) | K::Cut(a, ..) | K::Lend(a) => roots(a),
        K::Call(_, l) => l.iter().filter(|a| matches!(a.t, T::Slice(..) | T::Lent(..))).flat_map(roots).collect(),
        _ => vec![],
    }
}
fn through_ref(e: &Ex) -> bool {
    matches!(e.t, T::Ref(_)) || match &e.k { K::Field(a, _) | K::Index(a, _) | K::Cut(a, ..) => through_ref(a), _ => false }
}
fn e_names(e: &Ex) -> Vec<String> {
    let mut l = vec![];
    walk_ex(&mut e.clone(), &mut |e| { if let K::Var(n) = &e.k { l.push(n.clone()) } false }, &mut |_| false);
    l
}
/// Whether it can be written twice: nothing in it does something.
pub fn clean(e: &Ex) -> bool {
    !walk_ex(&mut e.clone(), &mut |e| matches!(e.k, K::Call(..) | K::Push(..) | K::Pop(_) | K::Try(_) | K::Block(..) | K::Closure(..) | K::New(..) | K::Replace(..) | K::Chain(..)), &mut |_| true)
}
/// Its value, if there is nothing in it that may change.
pub fn known(e: &Ex) -> Option<i64> {
    let two = |a: &Ex, b: &Ex| Some((known(a)?, known(b)?));
    Some(match &e.k {
        K::Num(n) | K::Const(_, n) => *n,
        K::Len(a) => if let T::Arr(n, _) = a.t { n as i64 } else { return None },
        K::Neg(a) => meaning::wrap(&e.t, -known(a)?),
        K::Com(a) => meaning::wrap(&e.t, !known(a)?),
        K::Abs(a) => meaning::wrap(&e.t, known(a)?.abs()),
        K::Conv(_, a) => meaning::wrap(&e.t, known(a)?),
        K::Bin(Op::And, a, b) if known(a) == Some(0) || known(b) == Some(0) => 0,
        K::Bin(op, a, b) if op.text().1 > 3 => { let (x, y) = two(a, b)?; meaning::calc(*op, &a.t, x, y) }
        K::Min(a, b) => { let (x, y) = two(a, b)?; x.min(y) }
        K::Max(a, b) => { let (x, y) = two(a, b)?; x.max(y) }
        K::If(c, a, b) => if known(c)? != 0 { known(a)? } else { known(b)? },
        _ => return None,
    })
}
/// Whether it stays on one line.
pub fn flat(e: &Ex) -> bool {
    !walk_ex(&mut e.clone(), &mut |e| matches!(e.k, K::Block(..)) || matches!(&e.k, K::Closure(_, b) if !matches!(b[..], [S { k: Sk::Return(Some(_)), .. }])), &mut |_| false)
}
/// What a kind of program is made of.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Kind {
    pub owner: bool,
    pub nodes: bool,
    /// How often a rule about views is overlooked, in a thousand.
    pub careless: u64,
    /// How many of the indexes outside are left as they are, in a hundred.
    pub outside: u64,
}
pub fn program(seed: u64, kind: Kind) -> Prog {
    let mut r = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    for _ in 0..5 { r.next(); }
    let mut g = G { r, p: Prog::default(), vars: vec![], held: vec![], infos: vec![], reads: Default::default(), writes: Default::default(), ret: T::None, left: 0, loops: 0, floor: 0, closure: false, kinds: vec![], names: 0, careless: kind.careless, leave: true };
    g.p.owner = kind.owner;
    for n in 0..g.r.n(4) {
        let t = if g.r.yes(50) { Some(g.r.of(&SHORT).clone()) } else { None };
        let v = g.value(t.as_ref().unwrap_or(&T::Int(16, true)));
        g.p.consts.push((format!("{}{n}", if t.is_some() { "K" } else { "N" }), t, v))
    }
    // Types, each made of those before it.
    let arr = T::Arr(2 + g.r.n(4) as usize, Box::new(g.r.of(&SHORT).clone()));
    for n in 0..1 + g.r.n(3) as usize {
        let mut l: Vec<T> = (0..1 + g.r.n(3)).map(|_| if g.r.yes(80) { g.r.of(&INTS).clone() } else { T::Bool }).collect();
        if n > 0 && g.r.yes(40) { let t = g.r.of(&g.kinds.clone()).clone(); l.push(t) }
        if g.r.yes(35) { l.push(arr.clone()) }
        g.p.types.push(Def::Struct(l));
        g.kinds.push(T::Struct(n))
    }
    for _ in 0..1 + g.r.n(2) {
        let n = g.p.types.len();
        let mut l: Vec<Vec<T>> = vec![vec![]];
        for _ in 0..1 + g.r.n(3) {
            let mut v: Vec<T> = (0..g.r.n(3)).map(|_| if g.r.yes(80) { g.r.of(&INTS).clone() } else { g.r.of(&g.kinds.clone()).clone() }).collect();
            if g.r.yes(30) && l.len() > 1 { v = l.last().unwrap().clone() }
            l.push(v)
        }
        g.p.types.push(Def::Enum(l));
        g.kinds.push(T::Enum(n))
    }
    let t = g.r.of(&SHORT).clone();
    g.kinds.push(T::Opt(Box::new(t)));
    let t = g.r.of(&g.kinds.clone()).clone();
    if !matches!(t, T::Opt(_)) { g.kinds.push(T::Opt(Box::new(t))) }
    let (a, b) = (g.r.of(&INTS).clone(), g.r.of(&INTS).clone());
    g.kinds.push(T::Tup(vec![a, b]));
    if kind.owner { g.kinds.push(T::Opt(Box::new(T::Own))) }
    if kind.nodes {
        let n = g.p.types.len();
        let me = T::Ref(Box::new(T::Struct(n)));
        let l = vec![g.r.of(&INTS).clone(), T::Opt(Box::new(me.clone())), g.r.of(&g.kinds.clone()[..1]).clone()];
        g.p.types.push(Def::Struct(l));
        g.p.nodes.push(n);
        let e = T::Ref(Box::new(T::Enum(n + 1)));
        let l = vec![vec![g.r.of(&INTS).clone()], vec![e.clone(), e.clone()], vec![U8, me.clone()]];
        g.p.types.push(Def::Enum(l));
        g.p.nodes.push(n + 1);
        g.kinds.extend([me.clone(), T::Opt(Box::new(me)), e])
    }
    // Global variables. One array of the kind in the structs is always there to read.
    let many = 3 + g.r.n(5);
    for n in 0..many + 1 {
        let t = if n == 0 { arr.clone() } else {
            match g.r.n(10) {
                0..=2 => g.r.of(&INTS).clone(),
                3..=6 => { let of = if g.r.yes(80) { g.r.of(&INTS).clone() } else { g.r.of(&g.kinds.clone()).clone() }; let n = if g.r.yes(90) { 1 + g.r.n(12) } else { *g.r.of(&[100, 128, 200, 255, 256, 257, 300]) } as usize; if owns(&g.p, &of) || has_ref(&g.p, &of) { continue } T::Arr(if is_int(&of) { n } else { n.min(6) }, Box::new(of)) }
                7 => { let of = g.r.of(&SHORT).clone(); T::List(if g.r.yes(60) { 6 } else { 1 + g.r.n(9) as usize }, Box::new(of)) }
                _ => g.r.of(&g.kinds.clone()).clone(),
            }
        };
        if matches!(t, T::Ref(_)) { continue }
        let change = n != 0 && g.r.yes(88);
        let first = match &t {
            T::Int(..) if !change || g.r.yes(60) => { let v = g.value(&t); Some(g.num(&t, v)) }
            T::Arr(k, of) if is_int(of) && *k < 20 && (!change || g.r.yes(60)) => { let l = (0..*k).map(|_| { let v = g.value(of); g.num(of, v) }).collect(); Some(g.e(&t, K::Make(0, l))) }
            _ => None,
        };
        let change = change || first.is_none();
        let name = format!("g{n}");
        g.p.vars.push((name.clone(), change, t.clone(), first));
        g.vars.push(Var { name, t, change, global: true, of: vec![], writes: false, fixed: false, gone: false })
    }
    for _ in 0..2 + g.r.n(4) { g.function(false) }
    g.function(true);
    let mut p = g.p;
    settle(&mut p, &mut g.r, kind.outside);
    p
}
fn has_ref(p: &Prog, t: &T) -> bool {
    match t { T::Ref(_) => true, T::Opt(t) | T::Arr(_, t) => has_ref(p, t), T::Tup(l) => l.iter().any(|t| has_ref(p, t)), T::Struct(_) => p.fields(t).iter().any(|t| has_ref(p, t)), T::Enum(_) => p.variants(t).iter().flatten().any(|t| has_ref(p, t)), _ => false }
}
/// Puts most indexes right that are outside, and takes out what has no end.
fn settle(p: &mut Prog, r: &mut Rng, outside: u64) {
    let mut before = BTreeSet::new();
    for _ in 0..80 {
        match meaning::run(p).end {
            End::Long(id) => if !remove(p, id) { return },
            End::Panic(id) => if r.yes(outside / 2) || !remove(p, id) { return },
            End::Range(id) => {
                let again = !before.insert(id);
                if !again && r.yes(outside) { return }
                if again && p.funs.iter_mut().any(|f| walk(&mut f.body, &mut |_| false, &mut |b| { let n = b.len(); b.retain(|s| !matches!(&s.k, Sk::Set(to, ..) if inside(to, id))); b.len() < n })) { continue }
                if !mend(p, id, again) { return }
            }
            _ => return,
        }
    }
}
pub fn remove(p: &mut Prog, id: u32) -> bool {
    p.funs.iter_mut().any(|f| walk(&mut f.body, &mut |_| false, &mut |b| { let n = b.len(); b.retain(|s| s.id != id); b.len() < n }))
}
fn inside(e: &Ex, id: u32) -> bool { walk_ex(&mut e.clone(), &mut |e| e.id == id, &mut |_| false) }
/// `again`: it was tried before, and there is nothing in it at all.
fn mend(p: &mut Prog, id: u32, again: bool) -> bool {
    let mut next = p.ids;
    let mut e = |t: &T, k: K| { next += 1; Ex { t: t.clone(), k, id: next } };
    let done = p.funs.iter_mut().any(|f| walk(&mut f.body, &mut |x| {
        // Nothing can be lent where nothing is.
        if again && let K::Lend(a) = &x.k && inside(a, id) { return true }
        if x.id != id { return false }
        match &mut x.k {
            K::Cut(_, a, b) => (*a, *b) = (None, None),
            K::Index(..) if again && (is_int(&x.t) || x.t == T::Bool) => x.k = K::Num(1),
            // It is right already, and still there is nothing.
            K::Index(..) if again => return false,
            K::Index(a, i) => {
                let n = match &a.t { T::Arr(n, _) => e(&U16, K::Num(*n as i64)), _ if clean(a) => { let a = a.clone(); e(&U16, K::Len(a)) } _ => return false };
                let was = std::mem::replace(&mut **i, e(&U16, K::Num(0)));
                let (t, n) = if let (T::Int(_, false), K::Num(k)) = (&was.t, &n.k) && meaning::wrap(&was.t, *k) == *k { (was.t.clone(), e(&was.t.clone(), n.k)) } else { (U16, n) };
                let was = if was.t == t { was } else { e(&t, K::Conv(false, Box::new(was))) };
                **i = e(&t, K::Bin(Op::Rem, Box::new(was), Box::new(n)))
            }
            _ => return false,
        }
        true
    }, &mut |_| false));
    p.ids = next;
    done
}
