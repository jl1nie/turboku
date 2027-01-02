//! What a block does with the variables of the function: which ones it changes, by themselves or by way of what leads to
//! them. Only for what the compiler has made, and for what closures have from outside: everything else says it by its
//! type. `unfold` asks it, and `trace` for the closures.
use super::unfold::{inside, parts};
use crate::ast::{BinOp, Lend};
use crate::ir::V;
use crate::sema::{FnCx, Kind, TE, TEK, TS, Ty as T};
use std::collections::{HashMap, HashSet};

/// What a function or a closure does with its variables.
#[derive(Default)]
pub(super) struct Uses {
    /// It, or what it leads to, is changed.
    pub changed: HashSet<V>,
    /// What it leads to is.
    pub leads: HashSet<V>,
    /// It gets another value, or a part of it does, or it is lent to be changed.
    pub set: HashSet<V>,
    /// It is given away as a whole.
    pub given: HashSet<V>,
    /// A reference to the variable itself is made.
    pub lent: HashSet<V>,
}
/// The variables that this expression changes.
pub(crate) fn changed(f: &FnCx, e: &TE) -> HashSet<V> {
    let b = [TS::Expr(e.clone())];
    Changes::new(f, &b).of(&b).changed
}
pub(super) struct Changes<'a, 'b> {
    f: &'a FnCx<'b>,
    /// What the names of the compiler began with.
    inits: HashMap<V, &'a TE>,
}
impl<'a, 'b> Changes<'a, 'b> {
    pub fn new(f: &'a FnCx<'b>, body: &'a [TS]) -> Self {
        let mut c = Changes { f, inits: HashMap::new() };
        c.names(body);
        f.clos.iter().for_each(|k| c.names(&k.body));
        c
    }
    fn names(&mut self, b: &'a [TS]) {
        for s in b {
            if let TS::Init(l, e) | TS::Set(l, e) = s && let TEK::Local(v) = l.k && (self.f.vars[v].kind != Kind::Named || self.walks(v, e)) {
                self.inits.entry(v).or_insert(e);
            }
            let (e, b) = inside(s);
            e.into_iter().for_each(|e| self.names_in(e));
            b.into_iter().for_each(|b| self.names(b))
        }
    }
    fn names_in(&mut self, e: &'a TE) {
        if let TEK::Do(b, _) = &e.k {
            self.names(b)
        }
        parts(e).into_iter().for_each(|e| self.names_in(e))
    }
    /// A name for each element, which the compiler moves on.
    fn walks(&self, v: V, e: &TE) -> bool {
        matches!((self.f.res(&self.f.vars[v].ty), self.f.res(&e.ty)), (T::Lent(..), T::Ptr(_)))
    }
    /// What is done in this block, which is that of the function or of a closure in it.
    pub fn of(&self, b: &[TS]) -> Uses {
        let mut u = Uses::default();
        self.use_list(b, &mut u);
        u
    }
    fn use_list(&self, b: &[TS], u: &mut Uses) {
        b.iter().for_each(|s| self.use_stmt(s, u))
    }
    fn use_stmt(&self, s: &TS, u: &mut Uses) {
        match s {
            TS::Init(l, e) | TS::Set(l, e) => {
                let named = matches!(l.k, TEK::Local(v) if self.f.vars[v].kind == Kind::Named);
                let made = matches!(l.k, TEK::Local(v) if self.f.vars[v].kind != Kind::Named);
                if let (TS::Init(..), true, TEK::Local(v)) = (s, made && e.place(), &l.k) && self.inits.get(v).is_some_and(|x| std::ptr::eq(*x, e)) {
                    // What is done with it by that name says what is done to it.
                    self.use_place(e, u)
                } else {
                    self.use_val(e, !named && made, u)
                }
                if let (TS::Init(..), TEK::Local(v)) = (s, &l.k) && matches!(self.f.res(&self.f.vars[*v].ty), T::Lent(_, true)) && self.walks(*v, e) {
                    // All that it walks over is lent for writing, also where nothing is written.
                    self.lead(l, u)
                }
                if !matches!((s, &l.k), (TS::Init(..), TEK::Local(_))) {
                    self.change(l, u);
                    self.use_place(l, u)
                }
            }
            TS::Update(l, e) => {
                self.use_val(e, false, u);
                self.change(l, u)
            }
            TS::Each(p, _, a, ..) => {
                if matches!(self.f.res(&self.f.vars[*p].ty), T::Lent(_, true)) {
                    self.all_change(a, u)
                }
                if a.place() { self.use_place(a, u) } else { self.use_val(a, true, u) }
                let (_, b) = inside(s);
                b.into_iter().for_each(|b| self.use_list(b, u));
                // What walks over it may be for writing.
                if u.leads.contains(p) {
                    self.all_change(a, u)
                }
            }
            TS::Take(e, names) => self.use_names(e, names, u),
            TS::MatchE(e, arms, o, _) => {
                for (_, names, b) in arms {
                    self.use_names(e, names, u);
                    self.use_list(b, u)
                }
                self.use_list(o, u);
                self.use_place(e, u)
            }
            s => {
                let (e, b) = inside(s);
                e.into_iter().for_each(|e| self.use_val(e, false, u));
                b.into_iter().for_each(|b| self.use_list(b, u))
            }
        }
    }
    fn use_names(&self, e: &TE, names: &[(V, usize)], u: &mut Uses) {
        for (v, _) in names {
            match self.f.vars[*v].lent {
                Lend::Write => self.change(e, u),
                Lend::Read => (),
                Lend::No if self.f.cx.solo(&self.f.res(&self.f.vars[*v].ty)) => self.change(e, u),
                Lend::No => (),
            }
        }
        self.use_place(e, u)
    }
    /// The places and values in it, which is a place itself.
    fn use_place(&self, e: &TE, u: &mut Uses) {
        match &e.k {
            TEK::Local(_) | TEK::Global(_) => (),
            TEK::Deref(a) | TEK::Field(a, _) | TEK::Half(a, _) | TEK::Addr(a, _) => self.use_place(a, u),
            TEK::Index(a, i, _) => {
                self.use_place(a, u);
                self.use_val(i, false, u)
            }
            TEK::Do(b, x) if x.place() => {
                self.use_list(b, u);
                self.use_place(x, u)
            }
            _ => self.use_val(e, true, u),
        }
    }
    /// `lend`: it is only lent to who gets it.
    fn use_val(&self, e: &TE, lend: bool, u: &mut Uses) {
        let t = self.f.res(&e.ty);
        if e.place() {
            if self.f.cx.solo(&t) {
                self.lead(e, u);
                if let TEK::Local(v) = e.k && !lend {
                    u.given.insert(v);
                }
            }
            return self.use_place(e, u);
        }
        match &e.k {
            TEK::Addr(a, m) => {
                if *m {
                    self.change(a, u)
                }
                if let TEK::Local(v) = a.k {
                    u.lent.insert(v);
                }
                self.use_place(a, u)
            }
            TEK::Slice(p, n) => {
                if let T::Slice(_, true) = t {
                    self.lead(p, u)
                }
                self.use_val(p, true, u);
                self.use_val(n, false, u)
            }
            TEK::Half(a, _) => self.use_place(a, u),
            TEK::Replace(p, v) => {
                self.change(p, u);
                self.use_place(p, u);
                self.use_val(v, false, u)
            }
            TEK::Do(b, x) => {
                self.use_list(b, u);
                self.use_val(x, lend, u)
            }
            TEK::Closure(n) => self.use_list(&self.f.clos[*n].body, u),
            TEK::Call(_, a) | TEK::CallP(_, a) | TEK::Show(_, _, a) => {
                if let TEK::CallP(f, _) | TEK::Show(f, ..) = &e.k {
                    self.use_val(f, true, u)
                }
                a.iter().for_each(|a| self.use_val(a, true, u))
            }
            // Only whether there is something.
            TEK::Cast(a) if a.place() && matches!(self.f.res(&a.ty), T::Enum(..)) => self.use_place(a, u),
            _ => parts(e).into_iter().for_each(|e| self.use_val(e, false, u)),
        }
    }
    /// This place gets another value, or a part of it does.
    fn change(&self, e: &TE, u: &mut Uses) {
        match &e.k {
            TEK::Local(v) => {
                u.changed.insert(*v);
                u.set.insert(*v);
            }
            TEK::Field(a, _) | TEK::Index(a, _, true) => self.change(a, u),
            TEK::Index(a, _, false) | TEK::Deref(a) => self.lead(a, u),
            TEK::Addr(a, _) => self.change(a, u),
            _ => self.lead(e, u),
        }
    }
    /// Elements of this are changed.
    fn all_change(&self, e: &TE, u: &mut Uses) {
        if let T::Slice(..) = self.f.res(&e.ty) { self.lead(e, u) } else { self.change(e, u) }
    }
    /// What this view or pointer leads to is changed, or what is found in it does.
    fn lead(&self, e: &TE, u: &mut Uses) {
        match &e.k {
            _ if matches!(self.f.res(&e.ty), T::Ref(_)) => (),
            TEK::Local(v) => {
                u.changed.insert(*v);
                if u.leads.insert(*v) && let Some(i) = self.inits.get(v) {
                    self.lead(i, u)
                }
            }
            TEK::Addr(a, _) => self.change(a, u),
            TEK::Field(a, _) | TEK::Index(a, ..) | TEK::Deref(a) | TEK::Half(a, _) | TEK::Slice(a, _) | TEK::Bin(BinOp::Add | BinOp::Sub, a, _) | TEK::Do(_, a) | TEK::Plain(a) | TEK::Cast(a) => self.lead(a, u),
            _ => (),
        }
    }
}
