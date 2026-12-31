//! Marks (docs/LANGUAGE.md 28.10; Marks.lean): when a mark goes, what was got while it was held is not used any
//! more.
//!
//! A `Shared`, and what leads into its node, has the marks that were held when this function got it (`Of::Held`).
//! A mark that moves takes that along. It is wrong if the node lies in the arena of the mark: if its memory is from
//! the function that the mark names, and both have to do with the same global variable. That is known with the
//! whole program.
use super::calls::Past;
use super::origin::{Got, Has, May, Of, Origin, State};
use super::trace::{Do, Ev, Part, Place, Root, Step};
use super::types::{givers, has_mark, mark, room};
use super::views::View;
use crate::ir::V;
use crate::moves::{inside_of, parts_of};
use crate::sema::{FnCx, TE, TEK, TS, Ty};
use std::collections::{BTreeSet, HashMap};

/// By which calls a mark may have been made, and the global variables lent to those.
pub(crate) type Made = (BTreeSet<usize>, BTreeSet<usize>);
/// How many variables of a function may be marks. The ku version has a bit for each.
const MARKS: usize = 8;

/// Whether this body has a mark.
pub(crate) fn marked(f: &FnCx, level: usize) -> bool {
    f.vars.iter().any(|v| v.level == level && !v.param && has_mark(f.cx, &f.res(&v.ty)).is_some())
}
impl Origin<'_, '_> {
    /// The variable that this mark is in: a mark that is a part of something is there as long as all of it.
    fn mark_of(&self, p: &Place) -> Option<V> {
        let Root::Var(v) = p.root else { return None };
        (!p.way.iter().any(|w| w.0 == Step::To) && has_mark(self.f.cx, &p.ty).is_some()).then_some(v)
    }
    /// A node that comes from somewhere: it may be from the time of all marks that are held.
    pub fn got(&mut self, node: usize, how: Got, held: &[V], line: u32) -> Has {
        held.iter().map(|m| (self.loan(Of::Held(*m, node, how), line), 0, May::Read)).collect()
    }
    /// A copy of a variable is as old as that. What lies in anything else is got now.
    pub fn old(&self, p: &Place) -> bool {
        if super::without("marks-got") {
            return true;
        }
        matches!(p.root, Root::Var(v) if self.node(&self.t.types[v]).is_some()) && !p.way.iter().any(|w| w.0 == Step::To)
    }
    /// What leads into a node is as old as the `Shared` by which it was reached.
    pub fn within(&mut self, s: &State, p: &Place, held: &[V], line: u32) -> Has {
        if super::without("marks-within") {
            return Has::new();
        }
        let Some(at) = p.way.iter().rposition(|w| w.0 == Step::To && matches!(w.1, Ty::Ref(_))) else { return Has::new() };
        let Some(node) = self.node(&p.way[at].1) else { return Has::new() };
        let by = Place { root: p.root, way: p.way[..at].to_vec(), ty: p.way[at].1.clone() };
        if !self.old(&by) {
            return self.got(node, Got::There, held, line);
        }
        let Root::Var(v) = p.root else { return Has::new() };
        s.get(&v).into_iter().flatten().filter(|l| matches!(self.loans[l.0].of, Of::Held(..))).copied().collect()
    }
    /// A new node leads to more than itself from now on.
    pub fn filled(&mut self, s: &mut State, p: &Place, t: V) {
        if super::without("marks-filled") {
            return;
        }
        let Root::Var(v) = p.root else { return };
        let Some(node) = self.node(&self.t.types[v]) else { return };
        let of: Vec<(V, u32)> = s.get(&t).into_iter().flatten().filter_map(|l| if let Of::Held(m, ..) = self.loans[l.0].of { Some((m, self.loans[l.0].line)) } else { None }).collect();
        for (m, line) in of {
            let l = self.loan(Of::Held(m, node, Got::There), line);
            s.entry(v).or_default().insert((l, 0, May::Read));
        }
    }
    /// The marks that go from one variable to another one here; whether there may be one left behind.
    fn moves(&self, e: &Ev) -> Vec<(V, V, bool)> {
        let from = |p: &Place, to: V| self.mark_of(p).filter(|_| self.held(to)).map(|m| (m, to, p.all_of().is_none()));
        match &e.what {
            Do::Def(v, parts) => parts.iter().filter_map(|p| if let Part::Take(p) = p { from(p, *v) } else { None }).collect(),
            Do::Open(_, names, _) => names.iter().filter_map(|(v, p)| if let Part::Take(p) = p { from(p, *v) } else { None }).collect(),
            Do::Put(p, t) if self.held(*t) => if let Some(v) = self.mark_of(p) { vec![(*t, v, false)] } else { vec![] },
            Do::Swap(old, p, t) => if let Some(v) = self.mark_of(p) { vec![(v, *old, p.all_of().is_none()), (*t, v, false)] } else { vec![] },
            // Who gets a mark and gives one may give the same.
            Do::Call(r, _, args) if self.held(*r) && !super::without("marks-same") => args.iter().filter(|a| self.held(a.0)).map(|a| (a.0, *r, false)).collect(),
            Do::Join | Do::Either | Do::Head | Do::Out(_) | Do::Begin(_) | Do::Put(..) | Do::Fill(..) | Do::Look(..) | Do::Aim(_) | Do::Tag(_) | Do::Change(_) | Do::Call(..)
            | Do::Drop(_) | Do::End(_) | Do::Turn(_) | Do::Fail(_) | Do::Return(_) | Do::Point(_) => vec![],
        }
    }
    fn held(&self, v: V) -> bool {
        has_mark(self.f.cx, &self.t.types[v]).is_some()
    }
    /// A mark goes somewhere, and what was got while it was held goes by its new name.
    pub fn marks(&mut self, e: &Ev, s: &mut State) {
        if !self.marked {
            return;
        }
        for (from, to, stays) in self.moves(e).into_iter().filter(|_| !super::without("marks-moves")) {
            let all: Vec<(usize, usize)> = (0..self.loans.len()).filter_map(|l| match self.loans[l].of {
                Of::Held(m, node, how) if m == from => Some((l, self.loan(Of::Held(to, node, how), self.loans[l].line))),
                Of::Held(..) | Of::Place(_) | Of::Caller(..) | Of::Given(_) | Of::Stays | Of::Raw => None,
            }).collect();
            for h in s.values_mut() {
                let new: Vec<_> = h.iter().filter_map(|(l, d, c)| all.iter().find(|a| a.0 == *l).map(|a| (a.1, *d, *c))).collect();
                if !stays {
                    h.retain(|l| !all.iter().any(|a| a.0 == l.0))
                }
                h.extend(new)
            }
        }
    }
    /// Nobody has anything from the time of these any more.
    pub fn gone(&self, s: &mut State, marks: &[V]) {
        if self.marked && !marks.is_empty() {
            s.values_mut().for_each(|h| h.retain(|l| !matches!(self.loans[l.0].of, Of::Held(m, ..) if marks.contains(&m))))
        }
    }
}
impl View<'_, '_> {
    /// How the marks that are there were made. One that moves was made as before.
    pub fn makes(&mut self) {
        if !self.o.marked {
            return;
        }
        let global = |v: V| self.lends(v).find_map(|p| if let Root::Global(g) = p.root { Some(g) } else { None });
        let mut made: HashMap<V, Made> = HashMap::new();
        for (i, e) in self.o.t.evs.iter().enumerate() {
            let (Do::Call(r, _, args), Some(site)) = (&e.what, self.sites.get(&i)) else { continue };
            // One that is lent to be changed may be another one afterwards.
            for m in args.iter().filter_map(|a| self.lent(a.0)).chain([*r]).filter(|m| self.o.held(*m)) {
                let (by, lent) = made.entry(m).or_default();
                by.insert(*site);
                lent.extend(args.iter().filter_map(|a| global(a.0)))
            }
        }
        loop {
            let mut more = false;
            for (from, to, _) in self.o.t.evs.iter().flat_map(|e| self.o.moves(e)) {
                let (by, lent) = made.get(&from).cloned().unwrap_or_default();
                let all = made.entry(to).or_default();
                let n = (all.0.len(), all.1.len());
                all.0.extend(by);
                all.1.extend(lent);
                more |= n != (all.0.len(), all.1.len())
            }
            if !more {
                break;
            }
        }
        self.made = made
    }
    /// The places that this value on its way was made to lead to.
    fn lends(&self, a: V) -> impl Iterator<Item = &Place> {
        self.o.t.evs.iter().filter_map(move |e| if let Do::Def(t, parts) = &e.what && *t == a { Some(parts) } else { None }).flatten().filter_map(|p| if let Part::Lend(p, _) = p { Some(p) } else { None })
    }
    /// The mark that is lent to be changed by this argument: another one may be there afterwards.
    fn lent(&self, a: V) -> Option<V> {
        if matches!(self.o.t.types[a], Ty::Lent(_, true)) { self.lends(a).find_map(|p| self.o.mark_of(p)) } else { None }
    }
    /// The variable that a mark on its way was in.
    fn named(&self, m: V) -> V {
        let from = |m: V| if self.o.f.vars.get(m).is_none() { self.o.t.evs.iter().flat_map(|e| self.o.moves(e)).find(|(_, to, _)| *to == m).map(|(from, ..)| from) } else { None };
        std::iter::successors(Some(m), |m| from(*m)).last().unwrap()
    }
    /// Marks go here, by themselves or to this call: nobody who is used later has anything of their time.
    fn went(&self, marks: &[V], by: Option<usize>, s: &State, later: &[V]) {
        for z in later {
            for (l, ..) in s.get(z).into_iter().flatten() {
                let loan = &self.o.loans[*l];
                let Of::Held(m, node, how) = loan.of else { continue };
                if !marks.contains(&m) {
                    continue;
                }
                let cx = &self.o.f.cx;
                let (made, lent) = self.made.get(&m).cloned().unwrap_or_default();
                self.flows().past(Past {
                    file: self.file(),
                    line: loan.line,
                    text: format!("{} gives back what {} leads to, but that is used later", self.name(self.named(m)), self.name(*z)),
                    of: has_mark(cx, &self.o.t.types[m]).unwrap(),
                    made: made.into_iter().collect(),
                    lent: lent.into_iter().collect(),
                    by,
                    givers: if how == Got::Made { room(cx, node).into_iter().collect() } else { givers(cx, node) },
                    shown: if let Got::Shown(c) = how { Some(c) } else { None },
                })
            }
        }
    }
    /// What is cleaned up here may be a mark. What a function gives is still used then.
    pub fn back(&self, e: &Ev, s: &State, later: &[V], gone: &[V]) {
        if self.o.marked && !gone.is_empty() && !super::without("marks-back") {
            let mut later = later.to_vec();
            if let Do::Return(Some(t)) = e.what { later.push(t) }
            self.went(gone, None, s, &later)
        }
    }
    /// A call gets marks; it may use what else it gets after they went.
    pub fn passed(&self, args: &[V], by: usize, s: &State, later: &[V]) {
        if self.o.marked {
            let all: Vec<V> = later.iter().chain(args.iter().filter(|_| !super::without("marks-args"))).copied().collect();
            if !super::without("marks-passed") {
                self.went(args, Some(by), s, &all)
            }
            let lent: Vec<V> = args.iter().filter_map(|a| self.lent(*a)).collect();
            if !super::without("marks-lent") {
                self.went(&lent, None, s, &all)
            }
        }
    }
}
/// The variables that get a mark somewhere in these statements, those without a name too. Gives how
/// many more places hold one for a time: `replace` has the new and the old one, `let _ =` what it gets.
fn places(f: &FnCx, b: &mut [TS], out: &mut BTreeSet<V>) -> usize {
    fn ex(f: &FnCx, e: &mut TE, out: &mut BTreeSet<V>) -> usize {
        let mut more = if matches!(e.k, TEK::Replace(..)) && mark(f.cx, &f.res(&e.ty)).is_some() { 2 } else { 0 };
        if let TEK::Do(b, _) = &mut e.k {
            more += places(f, b, out)
        }
        more + parts_of(e).into_iter().map(|e| ex(f, e, out)).sum::<usize>()
    }
    let mut more = 0;
    for s in b {
        if let TS::Expr(TE { k: TEK::Do(b, _), ty, .. }) = s
            && b.is_empty()
            && mark(f.cx, &f.res(ty)).is_some()
        {
            more += 1
        }
        let vars: Vec<V> = match s {
            TS::Init(TE { k: TEK::Local(v), .. }, _) | TS::Set(TE { k: TEK::Local(v), .. }, _) | TS::Decl(v) => vec![*v],
            TS::Take(_, l) => l.iter().map(|v| v.0).collect(),
            TS::MatchE(_, l, ..) => l.iter().flat_map(|w| &w.1).map(|v| v.0).collect(),
            TS::Update(..) | TS::Init(..) | TS::Set(..) | TS::Expr(_) | TS::If(..) | TS::While(..) | TS::Loop(..) | TS::Steps(..) | TS::For(..) | TS::Each(..) | TS::Match(..)
            | TS::Break | TS::Continue | TS::Return(_) | TS::Never | TS::Fail | TS::End(_) | TS::Point(_) => vec![],
        };
        out.extend(vars.into_iter().filter(|v| !f.vars[*v].param && mark(f.cx, &f.res(&f.vars[*v].ty)).is_some()));
        let (e, b) = inside_of(s);
        more += e.into_iter().map(|e| ex(f, e, out)).sum::<usize>();
        more += b.into_iter().map(|b| places(f, b, out)).sum::<usize>()
    }
    more
}
/// A function that holds more marks than the ku version has bits for is told so. Asked before anything gets a name
/// that the source does not have.
pub(crate) fn count(f: &FnCx, body: &[TS], line: u32) {
    for b in std::iter::once(body).chain(f.clos.iter().map(|c| &c.body[..])) {
        let mut all = BTreeSet::new();
        let more = places(f, &mut b.to_vec(), &mut all);
        if all.len() + more > MARKS {
            f.cx.view(line, format!("more than {MARKS} marks in one function; split it"))
        }
    }
}
