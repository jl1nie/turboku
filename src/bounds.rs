//! Which indexes are inside for sure. `sema` puts a `Check` around every index and end of a part
//! that is not a plain number; what is known of the variables on the way there takes most of
//! them away again. The rest stops the program at run time.
//!
//! Known are, for integers and the lengths of slices in local variables, the least and the most
//! that they can be, and of two of them how far apart they are at least (`Gap`). Values here are
//! those of mathematics: a sum that may not fit in its type is not known.
//!
//! What a parameter can be is known of functions that only their own file can call (`Reach`):
//! all calls are there. So a file is still translated with nothing but the public parts of others.
use crate::ast::{BinOp, Lend, UnOp};
use crate::codegen::Range;
use crate::ir::V;
use crate::sema::{FnCx, LVar, TE, TEK, TS, Ty};
use std::collections::{HashMap, HashSet};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum Key {
    Var(V),
    Len(V),
}
use Key::*;
#[derive(Debug, Clone, Default, PartialEq)]
struct State {
    span: HashMap<Key, (i64, i64)>,
    /// (a, b): d means a + d <= b.
    gap: HashMap<(Key, Key), i64>,
}
/// None: nothing gets here.
type At = Option<State>;

struct Turn {
    leave: At,
    again: At,
}
struct Bounds<'a, 'b> {
    f: &'a FnCx<'b>,
    st: At,
    turns: Vec<Turn>,
    /// The last time through: checks go away, and calls count.
    last: bool,
    /// Only the calls are wanted.
    calls: Option<Vec<(usize, Vec<Span>)>>,
}
/// The least and the most that a number or the length of a slice can be; `None`: no matter what.
type Span = Option<(i64, i64)>;

/// Take away the checks of a function that are not needed, or all. `given`: what its parameters
/// can be; nothing for a closure.
pub(crate) fn clear(f: &FnCx, body: &mut Vec<TS>, which: Range, given: &[Span]) {
    match which {
        Range::All => return,
        Range::None => return strip(body),
        Range::Open => (),
    }
    Bounds { f, st: Some(State::given(f, given)), turns: vec![], last: true, calls: None }.block(body)
}
/// The calls in it that can happen, and what they give.
fn calls(f: &FnCx, body: &mut Vec<TS>, given: &[Span]) -> Vec<(usize, Vec<Span>)> {
    let mut b = Bounds { f, st: Some(State::given(f, given)), turns: vec![], last: true, calls: Some(vec![]) };
    b.block(body);
    b.calls.unwrap()
}
/// A function whose calls are all known.
#[derive(Default)]
struct Known {
    /// Nothing calls it, as far as is known.
    idle: bool,
    given: Vec<Span>,
    /// Numbers in it, where what grows may stop, and how often it grew.
    stops: Vec<i64>,
    grew: u32,
}
/// What the parameters of the functions of a program can be.
#[derive(Default)]
pub(crate) struct Reach(HashMap<usize, Known>);
impl Reach {
    /// `all`: every function with its number; `closed`: those that only calls in `all` can reach.
    pub fn new(all: &mut [(usize, &FnCx, Vec<&mut Vec<TS>>)], closed: &HashSet<usize>) -> Reach {
        let mut r = Reach::default();
        for (id, f, bodies) in all.iter_mut() {
            if closed.contains(id) && f.vars.iter().any(|v| v.param && v.level == 0 && counts(f, v)) {
                let mut stops = vec![];
                bodies.iter_mut().for_each(|b| numbers(b, &mut stops));
                stops.sort();
                stops.dedup();
                r.0.insert(*id, Known { idle: true, stops, ..Known::default() });
            }
        }
        if r.0.is_empty() {
            return r;
        }
        let mut todo: Vec<usize> = (0..all.len()).filter(|n| !r.0.contains_key(&all[*n].0)).collect();
        let at: HashMap<usize, usize> = all.iter().enumerate().map(|(n, f)| (f.0, n)).collect();
        loop {
            while let Some(n) = todo.pop() {
                let (id, f, bodies) = &mut all[n];
                let given = r.of(*id).to_vec();
                let last = bodies.len() - 1;
                for (k, b) in bodies.iter_mut().enumerate() {
                    for (g, v) in calls(f, b, if k == last { &given } else { &[] }) {
                        if r.0.get_mut(&g).is_some_and(|k| k.called(v)) && !todo.contains(&at[&g]) {
                            todo.push(at[&g])
                        }
                    }
                }
            }
            // What nothing calls may still be called from somewhere else.
            let Some((id, k)) = r.0.iter_mut().filter(|k| k.1.idle).min_by_key(|k| *k.0) else { return r };
            k.idle = false;
            todo.push(at[id])
        }
    }
    pub fn of(&self, id: usize) -> &[Span] {
        self.0.get(&id).map_or(&[], |k| &k.given)
    }
}
impl Known {
    /// One more call; whether it says something new.
    fn called(&mut self, v: Vec<Span>) -> bool {
        if std::mem::take(&mut self.idle) {
            self.given = v;
            return true;
        }
        let was = self.given.clone();
        self.grew += 1;
        let far = self.grew > 4;
        for (a, b) in self.given.iter_mut().zip(v) {
            let (Some(x), Some(y)) = (*a, b) else {
                *a = None;
                continue;
            };
            let lo = if y.0 >= x.0 { Some(x.0) } else if far { self.stops.iter().rev().find(|n| **n <= y.0).copied() } else { Some(y.0) };
            let hi = if y.1 <= x.1 { Some(x.1) } else if far { self.stops.iter().find(|n| **n >= y.1).copied() } else { Some(y.1) };
            *a = match (lo, hi) {
                (None, None) => None,
                (lo, hi) => Some((lo.unwrap_or(ANY.0), hi.unwrap_or(ANY.1))),
            }
        }
        self.given != was
    }
}
/// Whether something is known of such a parameter.
fn counts(f: &FnCx, v: &LVar) -> bool {
    let t = f.res(&v.ty);
    v.lent == Lend::No && (t.int() && !t.wide() || matches!(t, Ty::Slice(..)))
}
/// All numbers in it, and those next to them.
fn numbers(b: &mut [TS], out: &mut Vec<i64>) {
    fn ex(e: &mut TE, out: &mut Vec<i64>) {
        if let TEK::Int(n) = e.k {
            out.extend([n - 1, n, n + 1])
        }
        if let TEK::Do(b, _) = &mut e.k {
            numbers(b, out)
        }
        crate::moves::parts_of(e).into_iter().for_each(|e| ex(e, out))
    }
    for s in b {
        let (e, b) = crate::moves::inside_of(s);
        e.into_iter().for_each(|e| ex(e, out));
        b.into_iter().for_each(|b| numbers(b, out))
    }
}
fn strip(b: &mut [TS]) {
    fn ex(e: &mut TE) {
        if let TEK::Do(b, _) = &mut e.k {
            strip(b)
        }
        crate::moves::parts_of(e).into_iter().for_each(ex);
        if let TEK::Check(v, ..) = &mut e.k {
            *e = (**v).clone()
        }
    }
    for s in b {
        let (e, b) = crate::moves::inside_of(s);
        e.into_iter().for_each(ex);
        b.into_iter().for_each(|b| strip(b))
    }
}
/// Of a number of which nothing is known.
const ANY: (i64, i64) = (-1 << 40, 1 << 40);
/// What holds on both ways.
fn join(a: At, b: At) -> At {
    let (Some(a), Some(b)) = (&a, &b) else { return a.or(b) };
    let mut out = State::default();
    for (k, x) in &a.span {
        if let Some(y) = b.span.get(k) {
            out.span.insert(*k, (x.0.min(y.0), x.1.max(y.1)));
        }
    }
    // What only one of them says may follow from the numbers of the other one.
    for k in a.gap.keys().chain(b.gap.keys()) {
        if let (Some(x), Some(y)) = (a.follows(*k), b.follows(*k)) {
            let known = out.span.get(&k.1).zip(out.span.get(&k.0)).is_some_and(|(b, a)| b.0 - a.1 >= x.min(y));
            if !known {
                out.gap.insert(*k, x.min(y));
            }
        }
    }
    Some(out)
}
/// What is left of `a` behind a turn: nothing new, so that it comes to an end.
fn less(a: &At, b: At) -> At {
    let mut out = join(a.clone(), b);
    if let (Some(a), Some(o)) = (a, &mut out) {
        o.gap.retain(|k, _| a.gap.contains_key(k))
    }
    out
}
fn flip(op: BinOp) -> BinOp {
    match op {
        BinOp::Lt => BinOp::Ge,
        BinOp::Ge => BinOp::Lt,
        BinOp::Gt => BinOp::Le,
        BinOp::Le => BinOp::Gt,
        BinOp::Eq => BinOp::Ne,
        _ => BinOp::Eq,
    }
}
impl State {
    /// At the start of a function.
    fn given(f: &FnCx, given: &[Span]) -> State {
        let mut s = State::default();
        for (v, r) in given.iter().enumerate() {
            if let Some(r) = r {
                s.span.insert(if f.res(&f.vars[v].ty).int() { Var(v) } else { Len(v) }, *r);
            }
        }
        s
    }
    fn forget(&mut self, k: Key) {
        // What its numbers say of others stays true.
        if let Some(x) = self.span.remove(&k) {
            for ((a, b), d) in &self.gap {
                if *a == k {
                    let y = self.span.entry(*b).or_insert(ANY);
                    y.0 = y.0.max(x.0 + d)
                }
                if *b == k {
                    let y = self.span.entry(*a).or_insert(ANY);
                    y.1 = y.1.min(x.1 - d)
                }
            }
        }
        self.gap.retain(|(a, b), _| *a != k && *b != k)
    }
    /// a + d <= b, as well as it is known.
    fn apart(&self, a: Key, b: Key) -> Option<i64> {
        if a == b {
            return Some(0);
        }
        let far = self.gap.iter().filter(|(k, _)| k.0 == a && k.1 != b).filter_map(|(k, d)| Some(d + self.gap.get(&(k.1, b))?));
        self.gap.get(&(a, b)).copied().into_iter().chain(far).max()
    }
    fn follows(&self, (a, b): (Key, Key)) -> Option<i64> {
        let far = self.span.get(&b).zip(self.span.get(&a)).map(|(b, a)| b.0 - a.1);
        self.apart(a, b).max(far)
    }
    fn part(&mut self, a: Key, b: Key, d: i64) {
        if a != b {
            let x = self.gap.entry((a, b)).or_insert(d);
            *x = (*x).max(d)
        }
    }
}
impl Bounds<'_, '_> {
    /// Whether nobody else can change it.
    fn mine(&self, v: V) -> bool {
        let x = &self.f.vars[v];
        !x.addr_taken && !x.caught
    }
    fn full(&self, k: Key) -> (i64, i64) {
        match k {
            Var(v) => self.f.cx.machine.range(&self.f.res(&self.f.vars[v].ty)),
            Len(_) => (0, 65535),
        }
    }
    fn span_of(&self, k: Key) -> (i64, i64) {
        let mut r = self.full(k);
        let Some(st) = &self.st else { return r };
        if let Some(x) = st.span.get(&k) {
            r = (r.0.max(x.0), r.1.min(x.1))
        }
        // What is below something has room for as much.
        for ((a, b), d) in &st.gap {
            if *a == k {
                r.1 = r.1.min(self.full(*b).1 - d)
            }
            if *b == k {
                r.0 = r.0.max(self.full(*a).0 + d)
            }
        }
        r
    }
    fn range(&self, e: &TE) -> (i64, i64) {
        match self.f.res(&e.ty) {
            Ty::Bool => (0, 1),
            t if t.int() => self.f.cx.machine.range(&t),
            _ => (i64::MIN / 4, i64::MAX / 4),
        }
    }
    fn key(&self, e: &TE) -> Option<Key> {
        match &e.k {
            TEK::Local(v) if self.mine(*v) && self.f.res(&e.ty).int() && !self.f.res(&e.ty).wide() => Some(Var(*v)),
            TEK::Half(s, false) => match s.k {
                TEK::Local(v) if self.mine(v) => Some(Len(v)),
                _ => None,
            },
            _ => None,
        }
    }
    /// The least and the most it can be.
    fn span(&self, e: &TE) -> (i64, i64) {
        let all = self.range(e);
        if let Some(k) = self.key(e) {
            return self.span_of(k);
        }
        let fits = |r: (i64, i64)| if r.0 >= all.0 && r.1 <= all.1 { r } else { all };
        match &e.k {
            TEK::Int(v) => (*v, *v),
            TEK::Cast(a) if self.f.res(&a.ty).int() || self.f.res(&a.ty) == Ty::Bool => fits(self.span(a)),
            TEK::Check(v, n, le) => {
                let (a, b) = (if stirs(v, n) { all } else { self.span(v) }, self.span(n));
                let m = b.1 - !*le as i64;
                if a.0 >= 0 { (a.0, a.1.min(m).max(a.0)) } else { (0, m.max(0)) }
            }
            TEK::Do(_, a) => self.span(a),
            // What a was is no longer known.
            TEK::Bin(_, a, b) if stirs(a, b) => all,
            TEK::Bin(op, a, b) => {
                let (x, y) = (self.span(a), self.span(b));
                match op {
                    BinOp::Add => fits((x.0 + y.0, x.1 + y.1)),
                    BinOp::Sub => match (self.term(a), self.term(b)) {
                        // What is known of the two together is more.
                        (Some((k, c)), Some((l, d))) if let Some(g) = self.st.as_ref().and_then(|s| s.apart(l, k)) => fits(((x.0 - y.1).max(g + c - d), x.1 - y.0)),
                        _ => fits((x.0 - y.1, x.1 - y.0)),
                    },
                    BinOp::Mul if x.0 >= 0 && y.0 >= 0 => fits((x.0 * y.0, x.1.saturating_mul(y.1))),
                    BinOp::And if x.0 >= 0 || y.0 >= 0 => (0, if x.0 < 0 { y.1 } else if y.0 < 0 { x.1 } else { x.1.min(y.1) }),
                    BinOp::Rem if x.0 >= 0 && y.0 > 0 => (0, x.1.min(y.1 - 1)),
                    BinOp::Div if x.0 >= 0 && y.0 > 0 => (x.0 / y.1, x.1 / y.0),
                    BinOp::Shr if x.0 >= 0 && y.0 >= 0 => (x.0 >> y.1.min(40), x.1 >> y.0.min(40)),
                    BinOp::Shl if x.0 >= 0 && y.0 >= 0 && y.1 <= 16 => fits((x.0 << y.0, x.1 << y.1)),
                    _ => all,
                }
            }
            _ => all,
        }
    }
    /// It as one of the known ones and a number.
    fn term(&self, e: &TE) -> Option<(Key, i64)> {
        if let Some(k) = self.key(e) {
            return Some((k, 0));
        }
        match &e.k {
            TEK::Cast(a) => {
                let (s, r) = (self.span(a), self.range(e));
                if s.0 >= r.0 && s.1 <= r.1 { self.term(a) } else { None }
            }
            TEK::Check(a, b, _) if stirs(a, b) => None,
            TEK::Check(a, ..) | TEK::Do(_, a) => self.term(a),
            TEK::Bin(op @ (BinOp::Add | BinOp::Sub), a, b) => {
                let (x, y) = (&**a, &**b);
                let (t, c) = match (&x.k, op, &y.k) {
                    (_, BinOp::Add, TEK::Int(c)) => (x, *c),
                    (_, BinOp::Sub, TEK::Int(c)) => (x, -c),
                    (TEK::Int(c), BinOp::Add, _) => (y, *c),
                    _ => return None,
                };
                let (k, d) = self.term(t)?;
                let (s, r) = (self.span(t), self.range(e));
                (s.0 + c >= r.0 && s.1 + c <= r.1).then_some((k, d + c))
            }
            _ => None,
        }
    }
    /// Whether e < n (or e <= n) for sure, and e not below 0.
    fn inside(&self, e: &TE, n: &TE, le: bool) -> bool {
        if stirs(e, n) {
            return false;
        }
        let (a, b) = (self.span(e), self.span(n));
        let more = !le as i64;
        a.0 >= 0
            && (a.1 + more <= b.0
                || matches!((self.term(e), self.term(n)), (Some((k, c)), Some((l, d))) if self.st.as_ref().and_then(|s| s.apart(k, l)).is_some_and(|g| c + more <= g + d)))
    }
    /// From here on a `op` b is true.
    fn learn(&mut self, a: &TE, op: BinOp, b: &TE) {
        if stirs(a, b) || stirs(b, a) {
            return;
        }
        let op = match op {
            BinOp::Gt => return self.learn(b, BinOp::Lt, a),
            BinOp::Ge => return self.learn(b, BinOp::Le, a),
            BinOp::Eq => {
                self.learn(a, BinOp::Le, b);
                return self.learn(b, BinOp::Le, a);
            }
            op => op,
        };
        let (x, y) = (self.span(a), self.span(b));
        let (k, l) = (self.term(a), self.term(b));
        let Some(st) = &mut self.st else { return };
        let mut set = |t: Option<(Key, i64)>, s: (i64, i64)| {
            if let Some((k, c)) = t {
                if s.0 > s.1 {
                    return false;
                }
                st.span.insert(k, (s.0 - c, s.1 - c));
            }
            true
        };
        let ok = match op {
            BinOp::Ne => {
                let off = |s: (i64, i64), o: (i64, i64)| if o.0 != o.1 { s } else { (s.0 + (s.0 == o.0) as i64, s.1 - (s.1 == o.0) as i64) };
                set(k, off(x, y)) && set(l, off(y, x))
            }
            _ => {
                let one = (op == BinOp::Lt) as i64;
                let ok = set(k, (x.0, x.1.min(y.1 - one))) && set(l, (y.0.max(x.0 + one), y.1));
                if let (Some((k, c)), Some((l, d))) = (k, l) {
                    st.part(k, l, c + one - d)
                }
                ok
            }
        };
        if !ok {
            self.st = None
        }
    }
    /// The least and the most elements of a slice.
    fn length(&self, e: &TE) -> (i64, i64) {
        match &e.k {
            TEK::Slice(_, n) => self.span(n),
            TEK::Local(v) if self.mine(*v) => self.span_of(Len(*v)),
            _ => (0, 65535),
        }
    }
    /// The variable gets this value.
    fn give(&mut self, k: Key, e: &TE) {
        let n = match k {
            Var(_) => self.span(e),
            Len(_) => self.length(e),
        };
        let (t, op) = match (k, &e.k) {
            (Var(_), TEK::Bin(BinOp::Shr | BinOp::And | BinOp::Div | BinOp::Rem, a, b)) if stirs(a, b) => (None, false),
            // All bits are 1 then.
            (Var(_), TEK::Bin(BinOp::Div, _, b)) if self.span(b).0 <= 0 => (None, false),
            (Var(_), TEK::Bin(op @ (BinOp::Shr | BinOp::And | BinOp::Div | BinOp::Rem), a, b)) => {
                // It is no more than what it is made of.
                let other = if *op == BinOp::And { self.term(b).filter(|_| self.span(b).0 >= 0) } else { None };
                (self.term(a).filter(|_| self.span(a).0 >= 0).or(other), true)
            }
            (Var(_), _) => (self.term(e), false),
            (Len(_), TEK::Slice(_, n)) => (self.term(n), false),
            (Len(_), TEK::Local(v)) if self.mine(*v) => (Some((Len(*v), 0)), false),
            _ => (None, false),
        };
        let all = self.full(k);
        let Some(st) = &mut self.st else { return };
        let mut gap = vec![];
        if let Some((from, c)) = t {
            for ((a, b), d) in &st.gap {
                if *a == from && *b != k {
                    gap.push(((k, *b), d - c))
                }
                if *b == from && *a != k && !op {
                    gap.push(((*a, k), d + c))
                }
            }
            if from != k {
                gap.push(((k, from), -c));
                if !op {
                    gap.push(((from, k), c))
                }
            }
        }
        st.forget(k);
        st.gap.extend(gap);
        st.span.insert(k, (n.0.max(all.0), n.1.min(all.1)));
    }
    fn lose(&mut self, v: V) {
        if let Some(s) = &mut self.st {
            s.forget(Var(v));
            s.forget(Len(v))
        }
    }
    /// Something is written there.
    fn write(&mut self, to: &TE, e: Option<&TE>) {
        match &to.k {
            TEK::Local(v) => {
                let t = self.f.res(&to.ty);
                match e {
                    Some(e) if self.mine(*v) && t.int() && !t.wide() => self.give(Var(*v), e),
                    Some(e) if self.mine(*v) && matches!(t, Ty::Slice(..)) => self.give(Len(*v), e),
                    _ => self.lose(*v),
                }
            }
            TEK::Field(b, _) | TEK::Index(b, _, true) => self.write(b, None),
            _ => (),
        }
    }
    // ---- expressions ----
    fn ex(&mut self, e: &mut TE) {
        match &mut e.k {
            TEK::Do(b, v) => {
                self.block(b);
                self.ex(v)
            }
            TEK::Bin(BinOp::LAnd | BinOp::LOr, ..) | TEK::Un(UnOp::LNot, _) => {
                let (a, b) = self.cond(e);
                self.st = join(a, b)
            }
            TEK::Check(v, n, le) => {
                self.ex(v);
                self.ex(n);
                let le = *le;
                // Where nothing gets, nothing fails.
                if self.st.is_none() || self.inside(v, n, le) {
                    if self.last && self.calls.is_none() {
                        *e = (**v).clone()
                    }
                    return;
                }
                if stirs(v, n) {
                    return;
                }
                let zero = TE { k: TEK::Int(0), ..(**v).clone() };
                self.learn(&zero, BinOp::Le, v);
                self.learn(v, if le { BinOp::Le } else { BinOp::Lt }, n)
            }
            TEK::Replace(p, v) => {
                self.ex(p);
                self.ex(v);
                self.write(p, None)
            }
            TEK::Panic(a) => {
                self.ex(a);
                self.st = None
            }
            TEK::Call(g, a) => {
                // What a variable can be at its turn: a later one may change it.
                let mut v = vec![];
                for a in a {
                    self.ex(a);
                    v.push(match self.f.res(&a.ty) {
                        t if t.int() && !t.wide() => Some(self.span(a)),
                        Ty::Slice(..) => Some(self.length(a)),
                        _ => None,
                    })
                }
                if self.last && self.st.is_some() && let Some(c) = &mut self.calls {
                    c.push((*g, v))
                }
            }
            _ => crate::moves::parts_of(e).into_iter().for_each(|e| self.ex(e)),
        }
    }
    /// What is known when it is true, and when not.
    fn cond(&mut self, e: &mut TE) -> (At, At) {
        match &mut e.k {
            TEK::Bin(BinOp::LAnd, a, b) => {
                let (yes, no) = self.cond(a);
                self.st = yes;
                let (yes, no2) = self.cond(b);
                (yes, join(no, no2))
            }
            TEK::Bin(BinOp::LOr, a, b) => {
                let (yes, no) = self.cond(a);
                self.st = no;
                let (yes2, no) = self.cond(b);
                (join(yes, yes2), no)
            }
            TEK::Un(UnOp::LNot, a) => {
                let (yes, no) = self.cond(a);
                (no, yes)
            }
            TEK::Do(b, v) => {
                self.block(b);
                self.cond(v)
            }
            TEK::Int(v) => {
                let st = self.st.take();
                if *v != 0 { (st, None) } else { (None, st) }
            }
            TEK::Bin(op @ (BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge), a, b) if self.f.res(&a.ty).int() => {
                self.ex(a);
                self.ex(b);
                let was = self.st.clone();
                self.learn(a, *op, b);
                let yes = std::mem::replace(&mut self.st, was);
                self.learn(a, flip(*op), b);
                (yes, self.st.take())
            }
            _ => {
                self.ex(e);
                (self.st.clone(), self.st.take())
            }
        }
    }
    // ---- statements ----
    fn block(&mut self, b: &mut [TS]) {
        b.iter_mut().for_each(|s| self.stmt(s))
    }
    /// A loop: `turn` goes once from its head to where the next turn starts, and gives what
    /// is known when it ends there.
    fn loops(&mut self, turn: &mut dyn FnMut(&mut Self) -> At) {
        let last = std::mem::replace(&mut self.last, false);
        let mut head = self.st.clone();
        for n in 0.. {
            self.st = head.clone();
            self.turns.push(Turn { leave: None, again: None });
            turn(self);
            self.turns.pop();
            let mut next = less(&head, self.st.take());
            if next == head {
                break;
            }
            // What moves on goes all the way.
            if let (Some(a), Some(b), true) = (&head, &mut next, n > 0) {
                for (k, s) in b.span.iter_mut() {
                    let was = a.span.get(k).copied().unwrap_or(*s);
                    let all = self.full(*k);
                    *s = (if s.0 < was.0 { all.0 } else { s.0 }, if s.1 > was.1 { all.1 } else { s.1 })
                }
                b.gap.retain(|k, d| a.gap.get(k).is_some_and(|x| *d >= *x))
            }
            head = next
        }
        self.last = last;
        self.st = head;
        self.turns.push(Turn { leave: None, again: None });
        let end = turn(self);
        let t = self.turns.pop().unwrap();
        self.st = join(end, t.leave)
    }
    fn again(&mut self) {
        let a = self.turns.last_mut().unwrap().again.take();
        self.st = join(self.st.take(), a)
    }
    fn arms<'x>(&mut self, arms: impl Iterator<Item = (Vec<V>, &'x mut Vec<TS>)>, other: &mut Vec<TS>, full: bool) {
        let was = self.st.clone();
        let mut end = None;
        for (v, b) in arms {
            self.st = was.clone();
            v.into_iter().for_each(|v| self.lose(v));
            self.block(b);
            end = join(end, self.st.take())
        }
        if !full {
            self.st = was;
            self.block(other);
            end = join(end, self.st.take())
        }
        self.st = end
    }
    fn stmt(&mut self, s: &mut TS) {
        match s {
            TS::Init(l, e) | TS::Set(l, e) => {
                self.ex(e);
                self.ex(l);
                self.write(l, Some(e))
            }
            TS::Update(l, e) => {
                // e is l and something else, which comes first.
                if let TEK::Bin(_, a, b) = &mut e.k {
                    self.ex(b);
                    self.ex(a)
                } else {
                    self.ex(e)
                }
                self.ex(l);
                self.write(l, Some(e))
            }
            TS::Expr(e) => self.ex(e),
            TS::If(c, a, b) => {
                let (yes, no) = self.cond(c);
                self.st = yes;
                self.block(a);
                let end = std::mem::replace(&mut self.st, no);
                self.block(b);
                self.st = join(end, self.st.take())
            }
            TS::While(c, b) => self.loops(&mut |s| {
                let (yes, no) = s.cond(c);
                s.st = yes;
                s.block(b);
                s.again();
                no
            }),
            TS::Loop(b, _) => self.loops(&mut |s| {
                s.block(b);
                s.again();
                None
            }),
            TS::Steps(c, first, b, step) => {
                let first = *first;
                self.loops(&mut |s| {
                    let mut end = None;
                    if let (Some(c), true) = (&mut *c, first) {
                        (s.st, end) = s.cond(c)
                    }
                    s.block(b);
                    s.again();
                    s.block(step);
                    if let (Some(c), false) = (&mut *c, first) {
                        (s.st, end) = s.cond(c)
                    }
                    end
                })
            }
            TS::For(v, lo, hi, b) => {
                self.ex(lo);
                let from = self.span(lo);
                self.ex(hi);
                let v = *v;
                let to = self.span(hi);
                // The end is worked out once; what it is made of may change in the loop.
                let end = self.term(hi).filter(|(k, _)| !sets(b, match k { Var(v) | Len(v) => *v }));
                let start = self.term(lo).filter(|(k, _)| !stirs(lo, hi) && !sets(b, match k { Var(v) | Len(v) => *v }));
                let mine = self.mine(v);
                self.loops(&mut |s| {
                    let out = s.st.clone();
                    s.lose(v);
                    if to.1 <= from.0 {
                        s.st = None
                    }
                    if mine && let Some(st) = &mut s.st {
                        st.span.insert(Var(v), (from.0, to.1 - 1));
                        if let Some((k, c)) = end {
                            st.part(Var(v), k, 1 - c)
                        }
                        if let Some((k, c)) = start {
                            st.part(k, Var(v), c)
                        }
                    }
                    s.block(b);
                    s.again();
                    s.lose(v);
                    out
                })
            }
            TS::Each(p, v, a, _, b) => {
                self.ex(a);
                let (p, v) = (*p, *v);
                self.loops(&mut |s| {
                    let out = s.st.clone();
                    s.lose(p);
                    v.into_iter().for_each(|v| s.lose(v));
                    s.block(b);
                    s.again();
                    out
                })
            }
            TS::Match(e, arms, o, full) => {
                self.ex(e);
                self.arms(arms.iter_mut().map(|a| (vec![], &mut a.1)), o, *full)
            }
            TS::MatchE(e, arms, o, full) => {
                self.ex(e);
                self.arms(arms.iter_mut().map(|a| (a.1.iter().map(|x| x.0).collect(), &mut a.2)), o, *full)
            }
            TS::Break => {
                let st = self.st.take();
                if let Some(t) = self.turns.last_mut() {
                    t.leave = join(t.leave.take(), st)
                }
            }
            TS::Continue => {
                let st = self.st.take();
                if let Some(t) = self.turns.last_mut() {
                    t.again = join(t.again.take(), st)
                }
            }
            TS::Return(e) => {
                e.iter_mut().for_each(|e| self.ex(e));
                self.st = None
            }
            TS::Take(e, v) => {
                self.ex(e);
                v.iter().for_each(|v| self.lose(v.0))
            }
            TS::Never => self.st = None,
            TS::Decl(v) => self.lose(*v),
            TS::End(_) | TS::Fail | TS::Point(_) => (),
        }
    }
}
/// Whether b, which comes behind a, changes a variable that a was read from: what is known then is
/// not about what a was.
fn stirs(a: &TE, b: &TE) -> bool {
    fn read(e: &mut TE, out: &mut Vec<V>) {
        if let TEK::Local(v) = e.k {
            out.push(v)
        }
        crate::moves::parts_of(e).into_iter().for_each(|e| read(e, out))
    }
    if !b.acts() {
        return false;
    }
    let mut v = vec![];
    read(&mut a.clone(), &mut v);
    let mut b = [TS::Expr(b.clone())];
    v.into_iter().any(|v| sets(&mut b, v))
}
/// Whether the variable, or a part of it, gets another value there.
fn sets(b: &mut [TS], v: V) -> bool {
    fn root(e: &TE, v: V) -> bool {
        match &e.k {
            TEK::Local(x) => *x == v,
            TEK::Field(b, _) | TEK::Index(b, _, true) => root(b, v),
            _ => false,
        }
    }
    fn ex(e: &mut TE, v: V) -> bool {
        if let TEK::Do(b, _) = &mut e.k
            && sets(b, v)
        {
            return true;
        }
        if let TEK::Replace(p, _) = &e.k
            && root(p, v)
        {
            return true;
        }
        crate::moves::parts_of(e).into_iter().any(|e| ex(e, v))
    }
    b.iter_mut().any(|s| {
        if matches!(s, TS::Init(l, _) | TS::Set(l, _) | TS::Update(l, _) if root(l, v)) {
            return true;
        }
        let (e, b) = crate::moves::inside_of(s);
        e.into_iter().any(|e| ex(e, v)) || b.into_iter().any(|b| sets(b, v))
    })
}
