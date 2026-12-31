//! What a value looks at (docs/LANGUAGE.md 26; Small.lean, where this is `gets`).
//!
//! Every variable has loans: the places that the slices, references and closures in it lead to. A loan has a
//! depth: 0 is where they lead themselves, 1 is where what lies there leads, and so on. So `x.s` out of a
//! `&S` has what the `&S` has from 1 on, and nothing of the reference itself.
//! What lies in a global variable or in a node leads to others of those: that is what `life` sees to, and no
//! loan is needed for it.
use super::calls::{By, Callee};
use super::trace::{Do, Ev, Part, Place, Root, Step, Trace, Who};
use super::types::{ANY, drops, giver, has_mark, puts, shares, views};
use crate::ast::Lend;
use crate::ir::V;
use crate::sema::{Cx, FnCx, Kind, Ty};
use std::collections::{BTreeSet, HashMap};

/// A place as far as anybody watches it: up to where a `&T`, a node or a pointer leads away from it.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub(crate) struct Spot {
    pub root: Root,
    pub way: Vec<Step>,
    /// How many references to change something it follows.
    pub far: usize,
    /// There is more behind it, which is only read there or is nobody's.
    pub more: bool,
}
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Of {
    Place(Spot),
    /// What the caller has lent by this parameter, or, for a closure, what a variable around it leads to;
    /// whether it is what that has in it.
    Caller(V, bool),
    /// What this one gave besides what it got: something global.
    Given(Callee, By),
    /// Something that stays: in a node, or where something global leads. Nobody watches it.
    Stays,
    /// Where a pointer of the source leads: who follows one answers for it.
    Raw,
    /// A node of this type that was got while this mark was held.
    Held(V, usize, Got),
}
/// How a node was got.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Got {
    /// It was made here, and so has nothing else of that time in it.
    Made,
    /// It was there, or a function gave it.
    There,
    /// This one gave a view, which may lead into a node, or put something behind what it was lent.
    Shown(Callee, By),
}
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub(crate) struct Loan {
    pub of: Of,
    pub line: u32,
}
/// What may be done by a loan.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(crate) enum May {
    Read,
    /// Of who has no name in the source and stands for this place: nothing changes now, but what is done by way
    /// of it is done there.
    Stand,
    Change,
}
impl May {
    fn and(self, change: bool) -> May {
        if change { self } else { May::Read }
    }
}
/// The number of a loan, how deep, and what may be done by it.
pub(crate) type Has = BTreeSet<(usize, u8, May)>;
pub(crate) type State = HashMap<V, Has>;
/// The numbers of `Of::Stays` and `Of::Raw`.
const STAYS: usize = 0;
const RAW: usize = 1;
/// From here on all depths are one.
const DEEP: u8 = 3;

#[derive(Clone, Copy, PartialEq)]
pub(crate) enum Way {
    Change,
    Read,
    /// A pointer that the compiler made for a loop or a chain.
    Hidden,
    /// A node, or where a pointer of the source leads.
    Away,
}
pub(crate) struct Origin<'a, 'b> {
    pub f: &'a FnCx<'b>,
    pub t: &'a Trace,
    /// The closure this is, 0 for the function itself.
    pub level: usize,
    pub loans: Vec<Loan>,
    known: HashMap<Loan, usize>,
    /// The variables that have a mark, or by which the function reaches one that is outside: only with one is it of
    /// interest where a `Shared` comes from.
    pub marks: Vec<V>,
    /// The variables by which the function gives something besides its result: what they lead to, or, around a
    /// closure, what is in them.
    pub outs: Vec<V>,
    pub marked: bool,
    /// Which functions and closures the variables may be.
    pub codes: &'a [BTreeSet<Callee>],
}
fn shift(d: u8, by: usize) -> u8 {
    (d as usize + by).min(DEEP as usize) as u8
}
impl<'a, 'b> Origin<'a, 'b> {
    pub fn new(f: &'a FnCx<'b>, t: &'a Trace, codes: &'a [BTreeSet<Callee>], level: usize) -> Self {
        let mut o = Origin { f, t, level, loans: vec![], known: HashMap::new(), marks: vec![], outs: vec![], marked: false, codes };
        o.loan(Of::Stays, 0);
        o.loan(Of::Raw, 0);
        o
    }
    pub fn hidden(&self, v: V) -> bool {
        self.f.vars.get(v).is_none_or(|x| x.kind != Kind::Named)
    }
    /// Whether this variable can have a loan at all.
    pub fn looks(&self, v: V) -> bool {
        self.marked && has_mark(self.f.cx, &self.t.types[v]).is_some() || self.matters(&self.t.types[v]) && (!matches!(self.t.types[v], Ty::Ptr(_)) || self.hidden(v))
    }
    /// The nodes that this leads to, if that matters here.
    pub fn node(&self, t: &Ty) -> Option<usize> {
        if self.marked { giver(self.f.cx, t).or_else(|| shares(self.f.cx, t).then_some(ANY)) } else { None }
    }
    pub fn matters(&self, t: &Ty) -> bool {
        views(self.f.cx, t) || matches!(t, Ty::Ptr(_)) || self.node(t).is_some() || self.marked && self.f.cx.node(t)
    }
    /// How the reference leads on that lies there.
    fn way(&self, root: Root, at: usize, t: &Ty) -> Way {
        match t {
            Ty::Slice(_, true) | Ty::Lent(_, true) => Way::Change,
            // What may be done there was asked before it got here.
            Ty::Slice(..) | Ty::Lent(..) if at == 0 && matches!(root, Root::Var(v) if self.stands(v)) => Way::Change,
            Ty::Slice(_, false) | Ty::Lent(_, false) => Way::Read,
            Ty::Ptr(_) if at == 0 && matches!(root, Root::Var(v) if self.hidden(v)) => Way::Hidden,
            Ty::Ptr(_) | Ty::Ref(_) => Way::Away,
            Ty::U8 | Ty::I8 | Ty::U16 | Ty::I16 | Ty::U32 | Ty::I32 | Ty::Usize | Ty::Bool | Ty::Void | Ty::Arr(..) | Ty::Struct(..)
            | Ty::Enum(..) | Ty::List(..) | Ty::Fn(_) | Ty::Clo(_) | Ty::Param(_) | Ty::Var(_) => unreachable!("nothing leads out of {t:?}"),
        }
    }
    /// The references that a place follows, the first one first.
    pub fn ways(&self, p: &Place) -> Vec<Way> {
        p.way.iter().enumerate().filter(|(_, s)| s.0 == Step::To).map(|(i, s)| self.way(p.root, i, &s.1)).collect()
    }
    pub fn spot(&self, p: &Place) -> Spot {
        let mut out = Spot { root: p.root, way: vec![], far: 0, more: false };
        for (i, (s, t)) in p.way.iter().enumerate() {
            if *s == Step::To {
                match self.way(p.root, i, t) {
                    Way::Change | Way::Hidden => out.far += 1,
                    Way::Read | Way::Away => {
                        out.more = true;
                        break;
                    }
                }
            }
            out.way.push(*s)
        }
        out
    }
    pub fn loan(&mut self, of: Of, line: u32) -> usize {
        let l = Loan { of, line };
        *self.known.entry(l.clone()).or_insert_with(|| {
            self.loans.push(l);
            self.loans.len() - 1
        })
    }
    fn of_root<'s>(&self, s: &'s State, r: Root) -> impl Iterator<Item = (usize, u8, May)> + 's {
        let v = if let Root::Var(v) = r { s.get(&v) } else { None };
        v.into_iter().flatten().copied()
    }
    /// What a place is that nobody watches any more.
    fn away(&self, p: &Place) -> usize {
        let first = p.way.iter().find_map(|w| match w {
            (Step::To, Ty::Ref(_)) => Some(STAYS),
            (Step::To, Ty::Ptr(_)) => Some(RAW),
            _ => None,
        });
        first.unwrap_or(STAYS)
    }
    /// What is in a place, for who gets a copy or the thing itself.
    fn take(&self, s: &State, p: &Place) -> Has {
        let w = self.ways(p);
        if w.contains(&Way::Away) || matches!(p.root, Root::Global(_)) {
            return (0..=DEEP).map(|d| (self.away(p), d, May::Change)).collect();
        }
        self.of_root(s, p.root).filter(|l| l.1 as usize >= w.len() || l.1 == DEEP).flat_map(|(l, d, c)| (if d == DEEP { DEEP.saturating_sub(w.len() as u8)..=DEEP } else { d - w.len() as u8..=d - w.len() as u8 }).map(move |d| (l, d, c))).collect()
    }
    /// The place itself, and what it was reached by. What is in it is one deeper.
    fn lend(&mut self, s: &State, p: &Place, change: bool, line: u32) -> Has {
        let w = self.ways(p);
        let mut out: Has = self.take(s, p).into_iter().map(|(l, d, c)| (l, shift(d, 1), c.and(change))).collect();
        let spot = self.spot(p);
        if !spot.more {
            out.insert((self.loan(Of::Place(spot), line), 0, May::Change.and(change)));
        }
        if w.contains(&Way::Away) {
            out.insert((self.away(p), 0, May::Change.and(change)));
        }
        for (at, w) in w.iter().enumerate().rev() {
            if *w == Way::Away {
                break;
            }
            let there: Vec<(usize, May)> = self.of_root(s, p.root).filter(|l| l.1 as usize == at || l.1 == DEEP && at > DEEP as usize).map(|l| (l.0, l.2)).collect();
            for (l, c) in there {
                let c = if c == May::Stand { May::Change } else { c };
                out.insert((self.behind(l, p, at), 0, c.and(change)));
            }
            if *w == Way::Read {
                break;
            }
        }
        out
    }
    /// A slice or reference without a name in the source: it is only there while the place it was made from is used.
    pub fn stands(&self, v: V) -> bool {
        self.f.vars.get(v).is_none_or(|x| x.kind == Kind::Made) && matches!(self.t.types[v], Ty::Slice(..) | Ty::Lent(..))
    }
    /// The loan is of what the reference at `at` leads to. What is reached by another one there is not that
    /// itself: it stays when that gets another value.
    fn behind(&mut self, l: usize, p: &Place, at: usize) -> usize {
        let here = p.way.iter().enumerate().filter(|w| w.1.0 == Step::To).nth(at).unwrap().0;
        let all = self.spot(p);
        let rest = all.way.get(here + 1..).unwrap_or(&[]);
        let Some(last) = rest.iter().rposition(|s| *s == Step::To) else { return l };
        if let Of::Caller(v, false) = self.loans[l].of {
            return self.loan(Of::Caller(v, true), self.loans[l].line);
        }
        let Of::Place(spot) = &self.loans[l].of else { return l };
        // In a loop it could go on without an end.
        if spot.more || spot.way.len() > 8 {
            return l;
        }
        let mut spot = spot.clone();
        spot.way.extend(&rest[..=last]);
        spot.far += rest[..=last].iter().filter(|s| **s == Step::To).count();
        self.loan(Of::Place(spot), self.loans[l].line)
    }
    /// A variable without a name in the source gets what is there only for a time, and one that only reads
    /// leaves it where it is: both look at it.
    pub fn less(&self, p: &Place, to: V) -> Option<Place> {
        if (self.stands(to) && self.f.vars.get(to).is_some() || matches!(self.t.types[to], Ty::Slice(_, false) | Ty::Lent(_, false))) && let Ty::Slice(t, true) | Ty::Lent(t, true) = &p.ty { Some(p.clone().then(Step::To, t)) } else { None }
    }
    pub fn part(&mut self, s: &State, p: &Part, to: V, held: &[V], line: u32) -> Has {
        match p {
            Part::Take(p) => match self.less(p, to) {
                Some(q) => self.at(s, &q, false, to, line),
                None => {
                    let mut h = self.take(s, p);
                    if let Some(n) = self.node(&p.ty) && !self.old(p) {
                        h.extend(self.got(n, Got::There, held, line))
                    }
                    h
                }
            },
            Part::Lend(p, change) | Part::Uses(p, change) => {
                let mut h = self.at(s, p, *change, to, line);
                h.extend(self.within(s, p, held, line));
                h
            }
            Part::New => self.node(&self.t.types[to].clone()).map_or_else(Has::new, |n| self.got(n, Got::Made, held, line)),
            Part::Code(_) => Has::new(),
        }
    }
    /// A loan for this variable.
    fn at(&mut self, s: &State, p: &Place, change: bool, to: V, line: u32) -> Has {
        if change || !self.stands(to) {
            return self.lend(s, p, change, line);
        }
        let own = self.spot(p);
        self.lend(s, p, true, line).into_iter().map(|(l, d, c)| (l, d, if matches!(&self.loans[l].of, Of::Place(p) if *p == own) { May::Stand } else { c })).collect()
    }
    /// Only what its type allows.
    fn fits(&self, v: V, h: Has) -> Has {
        if !self.looks(v) {
            return Has::new();
        }
        let t = &self.t.types[v];
        if !views(self.f.cx, t) && !matches!(t, Ty::Ptr(_)) {
            return h.into_iter().filter(|l| matches!(self.loans[l.0].of, Of::Held(..))).collect();
        }
        let solo = self.f.cx.solo(t) || matches!(t, Ty::Clo(_) | Ty::Ptr(_));
        if self.stands(v) { h } else { h.into_iter().map(|(l, d, c)| (l, d, if c == May::Change { c.and(solo) } else { May::Read })).collect() }
    }
    /// What is known when it starts: what the caller has lent.
    pub fn start(&mut self, around: &[V]) -> State {
        let mut s = State::new();
        for v in 0..self.f.vars.len() {
            let x = &self.f.vars[v];
            if (x.param && x.level == self.level || around.contains(&v)) && self.looks(v) {
                let line = x.line;
                let h = (0..=DEEP).map(|d| (self.loan(Of::Caller(v, d > 0), line), d, May::Change)).collect();
                let h = self.fits(v, h);
                s.insert(v, h);
            }
        }
        s
    }
    /// Who else has what is put into this place: those that lead there.
    pub fn holders(&self, s: &State, p: &Place) -> Vec<(usize, usize)> {
        let w = self.ways(p);
        if w.contains(&Way::Away) {
            return vec![];
        }
        self.of_root(s, p.root).filter(|l| (l.1 as usize) < w.len()).map(|l| (l.0, w.len() - 1 - l.1 as usize)).collect()
    }
    fn store(&self, s: &mut State, p: &Place, t: V) {
        let new = s.get(&t).cloned().unwrap_or_default();
        let n = self.ways(p).len();
        let there = self.holders(s, p);
        // What goes where it stays is not followed: it leads to something global.
        let near = |l: usize| match &self.loans[l].of {
            Of::Given(..) | Of::Stays | Of::Raw | Of::Held(..) => false,
            Of::Caller(v, _) => self.outs.contains(v),
            Of::Place(p) => p.far == 0 && matches!(p.root, Root::Var(_)),
        };
        if n > 0 && !there.iter().any(|h| near(h.0)) {
            return;
        }
        let mut to = vec![];
        if let Root::Var(v) = p.root {
            to.push((v, n))
        }
        for (l, n) in there {
            to.extend(self.home(l).map(|(w, at)| (w, at + n)))
        }
        for (v, n) in to {
            if self.looks(v) {
                s.entry(v).or_default().extend(new.iter().map(|(l, d, c)| (*l, shift(*d, n), *c)))
            }
        }
    }
    /// The variable that this loan is of, and how deep in it that lies.
    pub fn home(&self, l: usize) -> Option<(V, usize)> {
        match &self.loans[l].of {
            Of::Place(Spot { root: Root::Var(w), far, .. }) => Some((*w, *far)),
            Of::Caller(v, _) => Some((*v, 1)),
            Of::Place(_) | Of::Given(..) | Of::Stays | Of::Raw | Of::Held(..) => None,
        }
    }
    /// Whether something may be put into this variable, or behind it.
    pub fn gets(&self, v: V) -> bool {
        let t = &self.t.types[v];
        self.looks(v) && (puts(self.f.cx, t) || views(self.f.cx, t) || self.marked && shares(self.f.cx, t))
    }
    /// The variables in which, or behind which, a call may put something by what it gets, and how deep. Whatever it may
    /// be, a view, a `Shared` or a mark, it goes this way; `is` says whether that can be put there.
    pub fn lent_to(&self, s: &State, args: &[V], is: fn(&Cx, &Ty) -> bool) -> Vec<(V, usize)> {
        let mut out: Vec<(V, usize)> = args.iter().filter(|a| is(self.f.cx, &self.t.types[**a])).filter_map(|a| s.get(a)).flatten().filter(|l| l.2 != May::Read).filter_map(|l| self.home(l.0)).collect();
        out.sort();
        out.dedup();
        out
    }
    /// Who puts it there: those that are called, and the closures that they get.
    pub fn putters(&self, who: Who, args: &[V]) -> Vec<Callee> {
        let mut out = self.who(who);
        out.extend(args.iter().flat_map(|a| &self.codes[*a]).copied());
        out.sort();
        out.dedup();
        out
    }
    /// What a call gives besides its result.
    fn put_by(&mut self, s: &mut State, who: Who, args: &[V], held: &[V], later: &[V], line: u32) {
        let mut all = args.to_vec();
        if let Who::Value(v) = who {
            all.push(v)
        }
        for (v, at) in self.lent_to(s, &all, puts) {
            if !later.contains(&v) || !self.looks(v) {
                continue;
            }
            let t = match &self.t.types[v] {
                Ty::Lent(t, _) | Ty::Slice(t, _) if at > 0 => (**t).clone(),
                t => t.clone(),
            };
            let (view, node) = (views(self.f.cx, &t), self.marked && shares(self.f.cx, &t));
            let may = May::Change.and(self.f.cx.solo(&t));
            for c in self.putters(who, args) {
                let l = self.loan(Of::Given(c, By::Lent), line);
                let got = if view || node { self.got(ANY, Got::Shown(c, By::Lent), held, line) } else { Has::new() };
                let to = s.entry(v).or_default();
                for d in at.min(DEEP as usize) as u8..=DEEP {
                    if view {
                        to.insert((l, d, may));
                    }
                    to.extend(got.iter().map(|g| (g.0, d, g.2)))
                }
            }
        }
    }
    /// The variable gets this. What was lent of where it led before is not by way of it any more, also not what it
    /// gets itself: `s = &mut s[1..]`.
    fn def(&self, s: &mut State, v: V, h: Has) {
        let gone: Vec<usize> = (0..self.loans.len()).filter(|l| matches!(&self.loans[*l].of, Of::Place(p) if p.root == Root::Var(v) && p.far > 0)).collect();
        s.insert(v, self.fits(v, h));
        if !gone.is_empty() {
            s.values_mut().for_each(|h| h.retain(|l| !gone.contains(&l.0)))
        }
    }
    fn ends(&self, s: &mut State, v: &[V]) {
        v.iter().for_each(|v| _ = s.remove(v));
        let of = |l: usize| matches!(&self.loans[l].of, Of::Place(p) if matches!(p.root, Root::Var(w) if v.contains(&w)));
        s.values_mut().for_each(|h| h.retain(|l| !of(l.0)))
    }
    /// What the variables have behind this event.
    /// `held` are the marks that are held before it, `gone` what is cleaned up there.
    /// Behind it these are still used that something may be put into.
    pub fn after(&mut self, e: &Ev, s: &mut State, held: &[V], gone: &[V], later: &[V]) {
        // What cleans one up may put something behind what that leads to.
        for v in gone {
            let mut by = vec![];
            drops(self.f.cx, &self.t.types[*v], &mut by);
            by.into_iter().for_each(|d| self.put_by(s, Who::Fn(d), &[*v], held, later, e.line))
        }
        // The old one goes before another one takes its name.
        self.gone(s, gone);
        self.marks(e, s);
        match &e.what {
            Do::Join | Do::Either | Do::Head | Do::Out(_) | Do::Look(..) | Do::Aim(_) | Do::Tag(_) | Do::Change(_) | Do::Drop(_) => (),
            Do::Begin(v) => self.ends(s, &[*v]),
            Do::Def(v, parts) => {
                let h = parts.iter().flat_map(|p| self.part(s, p, *v, held, e.line)).collect();
                self.def(s, *v, h)
            }
            Do::Put(p, t) => match p.all_of() {
                Some(v) => {
                    let h = s.get(t).cloned().unwrap_or_default();
                    self.def(s, v, h)
                }
                None => self.store(s, p, *t),
            },
            Do::Swap(old, p, t) => {
                let h = self.take(s, p);
                match p.all_of() {
                    Some(v) => {
                        let h = s.get(t).cloned().unwrap_or_default();
                        self.def(s, v, h)
                    }
                    None => self.store(s, p, *t),
                }
                self.def(s, *old, h)
            }
            Do::Fill(p, t) => self.filled(s, p, *t),
            Do::Open(_, names, _) => {
                let all: Vec<(V, Has)> = names.iter().map(|(v, p)| (*v, self.part(s, p, *v, held, e.line))).collect();
                all.into_iter().for_each(|(v, h)| self.def(s, v, h))
            }
            Do::Call(r, who, args) => {
                let mut h = self.call(s, *r, *who, args, e.line);
                let by: Vec<V> = args.iter().map(|a| a.0).collect();
                self.put_by(s, *who, &by, held, later, e.line);
                let ty = self.t.types[*r].clone();
                if let Some(n) = self.node(&ty) {
                    h.extend(self.got(n, Got::There, held, e.line))
                }
                if self.marked && views(self.f.cx, &ty) {
                    for c in self.who(*who) {
                        h.extend(self.got(ANY, Got::Shown(c, By::Result), held, e.line))
                    }
                }
                self.def(s, *r, h)
            }
            Do::End(v) | Do::Turn(v) | Do::Fail(v) => self.ends(s, v),
            Do::Return(_) => (),
            Do::Point(_) => (),
        }
        if !matches!(e.what, Do::Put(..)) {
            self.ends(s, gone)
        }
    }
    /// Whom this call may reach.
    pub fn who(&self, who: Who) -> Vec<Callee> {
        match who {
            Who::Fn(f) => vec![Callee::Fn(f)],
            Who::Value(v) if matches!(self.t.types[v], Ty::Clo(_)) && !self.codes[v].is_empty() => self.codes[v].iter().copied().collect(),
            Who::Value(_) => vec![Callee::Value],
        }
    }
    /// What a function gives leads to what it got, as far as it says, or to something global.
    fn call(&mut self, s: &State, r: V, who: Who, args: &[(V, Lend)], line: u32) -> Has {
        if !self.looks(r) {
            return Has::new();
        }
        let from = if let Who::Fn(f) = who { self.f.cx.froms[f].clone() } else { None };
        let mut by: Vec<V> = from.map_or_else(|| args.iter().map(|a| a.0).collect(), |f| f.iter().map(|i| args[*i].0).collect());
        if let Who::Value(v) = who {
            by.push(v)
        }
        let solo = self.f.cx.solo(&self.t.types[r]);
        let mut all: Vec<(usize, May)> = by.iter().flat_map(|v| s.get(v).into_iter().flatten()).map(|l| (l.0, l.2.and(solo))).collect();
        for c in self.who(who) {
            all.push((self.loan(Of::Given(c, By::Result), line), May::Change.and(solo)))
        }
        all.into_iter().flat_map(|(l, c)| (0..=DEEP).map(move |d| (l, d, c))).collect()
    }
}
