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
use super::types::{givers, has_mark, leads_to_arena, lent_mark, mark, room, sets_marks};
use super::views::{Goes, View};
use crate::ir::V;
use crate::moves::{inside_of, parts_of};
use crate::sema::{FnCx, TE, TEK, TS, Ty};
use std::collections::{BTreeSet, HashMap};

/// By which calls a mark may have been made, and the global variables lent to those.
#[derive(Clone, Default, PartialEq)]
pub(crate) struct Made {
    by: BTreeSet<usize>,
    lent: BTreeSet<usize>,
    /// It is from outside of the function: it may be of any arena.
    any: bool,
}
/// How many variables of a function may be marks. The ku version has a bit for each.
const MARKS: usize = 8;

/// The variables of this body that have a mark, also as a part, and those by which it reaches one outside: a parameter
/// `&mut`, or what is around a closure.
pub(crate) fn marks(f: &FnCx, level: usize, around: &[V]) -> Vec<V> {
    (0..f.vars.len()).filter(|v| {
        let (x, t) = (&f.vars[*v], f.res(&f.vars[*v].ty));
        has_mark(f.cx, &t).is_some() && (x.level == level || around.contains(v)) || lent_mark(f.cx, &t).is_some() && (x.level == level && x.param || around.contains(v))
    }).collect()
}
impl Origin<'_, '_> {
    /// The variables that a mark in this place may be in: a mark that is a part of something is there as long as all
    /// of it.
    fn mark_of(&self, s: &State, p: &Place) -> Vec<V> {
        if has_mark(self.f.cx, &p.ty).is_none() {
            return vec![];
        }
        let own = matches!(p.root, Root::Var(v) if self.hidden(v) || self.marks.contains(&v));
        let mut out: Vec<V> = if let (Root::Var(v), true) = (p.root, own && !self.leads_on(p)) { vec![v] } else { vec![] };
        out.extend(self.holders(s, p).iter().filter_map(|l| self.mark_by(l.0)));
        out.sort();
        out.dedup();
        out
    }
    /// Whether that is somewhere behind the variable, but for one by which the function reaches a mark outside.
    fn leads_on(&self, p: &Place) -> bool {
        p.way.iter().filter(|w| w.0 == Step::To).count() > matches!(p.root, Root::Var(v) if self.marks.contains(&v) && matches!(self.t.types[v], Ty::Lent(..))) as usize
    }
    /// The mark that a loan leads to.
    fn mark_by(&self, l: usize) -> Option<V> {
        self.home(l).map(|h| h.0).filter(|v| self.marks.contains(v))
    }
    /// A node that comes from somewhere: it may be from the time of all marks that are held.
    pub fn got(&mut self, node: usize, how: Got, held: &[V], line: u32) -> Has {
        held.iter().map(|m| (self.loan(Of::Held(*m, node, how), line), 0, May::Read)).collect()
    }
    /// A copy of a variable is as old as that. What lies in anything else is got now.
    pub fn old(&self, p: &Place) -> bool {
        matches!(p.root, Root::Var(v) if self.node(&self.t.types[v]).is_some()) && !p.way.iter().any(|w| w.0 == Step::To)
    }
    /// What leads into a node is as old as the `Shared` by which it was reached.
    pub fn within(&mut self, s: &State, p: &Place, held: &[V], line: u32) -> Has {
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
        let Root::Var(v) = p.root else { return };
        let Some(node) = self.node(&self.t.types[v]) else { return };
        let of: Vec<(V, u32)> = s.get(&t).into_iter().flatten().filter_map(|l| if let Of::Held(m, ..) = self.loans[l.0].of { Some((m, self.loans[l.0].line)) } else { None }).collect();
        for (m, line) in of {
            let l = self.loan(Of::Held(m, node, Got::There), line);
            s.entry(v).or_default().insert((l, 0, May::Read));
        }
    }
    /// The marks that go from one variable to another one here; whether there may be one left behind.
    fn moves(&self, s: &State, e: &Ev) -> Vec<(V, V, bool)> {
        let from = |p: &Place, to: V| self.mark_of(s, p).into_iter().filter(|_| self.held(to)).map(|m| (m, to, !self.all(p))).collect::<Vec<_>>();
        let to = |p: &Place, t: V| {
            let all = self.mark_of(s, p);
            all.iter().enumerate().map(|(i, v)| (t, *v, i + 1 < all.len())).collect::<Vec<_>>()
        };
        let part = |v: V, p: &Part| if let Part::Take(p) = p { from(p, v) } else { vec![] };
        match &e.what {
            Do::Def(v, parts) => parts.iter().flat_map(|p| part(*v, p)).collect(),
            Do::Open(_, names, _) => names.iter().flat_map(|(v, p)| part(*v, p)).collect(),
            Do::Put(p, t) if self.held(*t) => to(p, *t),
            Do::Swap(old, p, t) => [from(p, *old), to(p, *t)].concat(),
            // Who gets a mark and gives one may give the same.
            Do::Call(r, _, args) if self.held(*r) => args.iter().filter(|a| self.held(a.0)).map(|a| (a.0, *r, false)).collect(),
            Do::Join | Do::Either | Do::Head | Do::Out(_) | Do::Begin(_) | Do::Put(..) | Do::Fill(..) | Do::Look(..) | Do::Aim(_) | Do::Tag(_) | Do::Change(_) | Do::Call(..)
            | Do::Drop(_) | Do::End(_) | Do::Turn(_) | Do::Fail(_) | Do::Return(_) | Do::Point(_) => vec![],
        }
    }
    /// Whether that is all that a variable has, or that a parameter leads to.
    fn all(&self, p: &Place) -> bool {
        p.way.is_empty() || matches!(p.way[..], [(Step::To, _)]) && matches!(p.root, Root::Var(v) if self.marks.contains(&v)) 
    }
    fn held(&self, v: V) -> bool {
        has_mark(self.f.cx, &self.t.types[v]).is_some()
    }
    /// A mark goes somewhere, and what was got while it was held goes by its new name.
    pub fn marks(&mut self, e: &Ev, s: &mut State) {
        if !self.marked {
            return;
        }
        for (from, to, stays) in self.moves(s, e) {
            let all: Vec<(usize, usize)> = (0..self.loans.len()).filter_map(|l| match self.loans[l].of {
                Of::Held(m, node, how) if m == from => Some((l, self.loan(Of::Held(to, node, how), self.loans[l].line))),
                Of::Held(..) | Of::Place(_) | Of::Caller(..) | Of::Given(..) | Of::Stays | Of::Raw => None,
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
    /// How the marks that are there were made. One that moves was made as before; where it goes is only followed
    /// from variable to variable.
    pub fn makes(&mut self) {
        if !self.o.marked {
            return;
        }
        let mut to: Vec<(V, V)> = vec![];
        let mut made: HashMap<V, Made> = HashMap::new();
        for v in self.o.marks.iter().filter(|v| self.outside(**v)) {
            made.entry(*v).or_default().any = true
        }
        let var = |p: &Place| if let Root::Var(v) = p.root { Some(v) } else { None };
        let part = |v: V, p: &Part| match p {
            // Who changes what is lent changes where it is from, too.
            Part::Take(p) => var(p).map(|w| vec![(w, v), (v, w)]).unwrap_or_default(),
            Part::Lend(p, true) | Part::Uses(p, true) => var(p).map(|w| vec![(w, v), (v, w)]).unwrap_or_default(),
            Part::Lend(..) | Part::Uses(..) | Part::Code(_) | Part::New => vec![],
        };
        for e in &self.o.t.evs {
            match &e.what {
                Do::Def(v, parts) => to.extend(parts.iter().flat_map(|p| part(*v, p))),
                Do::Open(_, names, _) => to.extend(names.iter().flat_map(|(v, p)| part(*v, p))),
                Do::Put(p, t) => to.extend(var(p).map(|v| (*t, v))),
                Do::Swap(old, p, t) => to.extend(var(p).into_iter().flat_map(|v| [(v, *old), (*t, v)])),
                Do::Join | Do::Either | Do::Head | Do::Out(_) | Do::Begin(_) | Do::Fill(..) | Do::Look(..) | Do::Aim(_) | Do::Tag(_) | Do::Change(_)
                | Do::Call(..) | Do::Drop(_) | Do::End(_) | Do::Turn(_) | Do::Fail(_) | Do::Return(_) | Do::Point(_) => (),
            }
        }
        // Who is called may put one that it made in the place of what it gets.
        for run in self.runs.values().flatten() {
            let r = if let Goes::To(r) = run.to { Some(r) } else { None };
            to.extend(run.args.iter().flat_map(|a| r.map(|r| (*a, r))));
            for m in run.args.iter().copied().filter(|a| sets_marks(self.o.f.cx, &self.o.t.types[*a])).chain(r) {
                let m = made.entry(m).or_default();
                m.by.insert(run.site);
                for a in &run.args {
                    let (lent, any) = self.arenas(*a);
                    m.lent.extend(lent);
                    m.any |= any
                }
            }
        }
        // Only what may have a mark, or lead to one, passes it on.
        to.retain(|(a, b)| [a, b].iter().all(|v| has_mark(self.o.f.cx, &self.o.t.types[**v]).is_some() || sets_marks(self.o.f.cx, &self.o.t.types[**v])));
        let mut more = true;
        while more {
            more = false;
            for (from, to) in &to {
                let new = made.get(from).cloned().unwrap_or_default();
                let all = made.entry(*to).or_default();
                let was = all.clone();
                all.by.extend(new.by);
                all.lent.extend(new.lent);
                all.any |= new.any;
                more |= *all != was
            }
        }
        self.made = made
    }
    /// Whether the function did not make this one itself.
    fn outside(&self, v: V) -> bool {
        let x = &self.o.f.vars[v];
        x.param || x.level != self.o.level
    }
    /// The global variables that this may lead to, and whether an arena from outside of the function is among it.
    fn arenas(&self, a: V) -> (BTreeSet<usize>, bool) {
        let (mut out, mut any, mut seen, mut todo) = (BTreeSet::new(), false, BTreeSet::new(), vec![a]);
        while let Some(v) = todo.pop() {
            if !seen.insert(v) {
                continue;
            }
            any |= self.o.f.vars.get(v).is_some() && self.outside(v) && leads_to_arena(self.o.f.cx, &self.o.t.types[v]);
            for e in &self.o.t.evs {
                let part = |p: &Part| match p {
                    Part::Take(p) | Part::Lend(p, _) | Part::Uses(p, _) => Some(p.root),
                    Part::Code(_) | Part::New => None,
                };
                let from: Vec<Root> = match &e.what {
                    Do::Def(t, parts) if *t == v => parts.iter().filter_map(part).collect(),
                    Do::Open(_, names, _) => names.iter().filter(|n| n.0 == v).filter_map(|n| part(&n.1)).collect(),
                    Do::Put(p, t) | Do::Swap(_, p, t) | Do::Fill(p, t) if p.root == Root::Var(v) => vec![Root::Var(*t)],
                    Do::Call(r, _, args) if *r == v => args.iter().map(|a| Root::Var(a.0)).collect(),
                    _ => vec![],
                };
                for r in from {
                    match r {
                        Root::Var(v) => todo.push(v),
                        Root::Global(g) => _ = out.insert(g),
                        _ => (),
                    }
                }
            }
        }
        (out, any)
    }
    /// The variable that a mark on its way was in.
    fn named(&self, m: V) -> V {
        let hidden = |m: V| self.o.f.vars.get(m).is_none_or(|v| v.name.starts_with('.'));
        let from = |m: V| {
            let by = |p: &Part| if let Part::Take(Place { root: Root::Var(v), .. }) = p { Some(*v) } else { None };
            self.o.t.evs.iter().find_map(|e| match &e.what {
                Do::Def(v, parts) if *v == m => parts.iter().find_map(by),
                Do::Swap(old, Place { root: Root::Var(v), .. }, _) if *old == m => Some(*v),
                _ => None,
            })
        };
        std::iter::successors(Some(m), |m| if hidden(*m) { from(*m) } else { None }).last().unwrap()
    }
    /// Marks go here, by themselves or to this call: nobody who is used later has anything of their time.
    fn went(&self, marks: &[V], by: Option<usize>, s: &State, later: &[V], args: &[V]) {
        for (z, lent_too) in later.iter().map(|z| (z, false)).chain(args.iter().map(|a| (a, true))) {
            for (l, ..) in s.get(z).into_iter().flatten() {
                let loan = &self.o.loans[*l];
                let Of::Held(m, node, how) = loan.of else { continue };
                if !marks.contains(&m) {
                    continue;
                }
                let cx = &self.o.f.cx;
                let Made { by: made, lent, any } = self.made.get(&m).cloned().unwrap_or_default();
                self.flows().past(Past {
                    file: self.file(),
                    line: loan.line,
                    text: format!("{} gives back what {} leads to, but that is used later", self.name(self.named(m)), self.name(*z)),
                    of: lent_mark(cx, &self.o.t.types[m]).unwrap(),
                    made: made.into_iter().collect(),
                    lent: lent.into_iter().collect(),
                    any,
                    by,
                    lent_too,
                    givers: if how == Got::Made { room(cx, node).into_iter().collect() } else { givers(cx, node) },
                    shown: if let Got::Shown(c, by) = how { Some((c, by)) } else { None },
                })
            }
        }
    }
    /// What is cleaned up here may be a mark.
    pub fn back(&self, s: &State, later: &[V], gone: &[V]) {
        if self.o.marked && !gone.is_empty() {
            self.went(gone, None, s, later, &[])
        }
    }
    /// A call gets marks; it may use what else it gets after they went.
    pub fn passed(&self, args: &[V], by: usize, s: &State, later: &[V]) {
        if self.o.marked {
            self.went(args, Some(by), s, later, args);
            let lent: Vec<V> = self.o.lent_to(s, args, sets_marks).into_iter().map(|l| l.0).filter(|v| self.o.marks.contains(v)).collect();
            self.went(&lent, None, s, later, args)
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
