//! Marks (docs/LANGUAGE.md 28.10; Marks.lean): when a mark goes, what was got while it was held is not used any
//! more.
//!
//! A `Shared`, and what leads into its node, has the marks that were held when this function got it (`Of::Held`).
//! A mark that moves takes that along. It is wrong if the node lies in the arena of the mark: if its memory is from
//! the function that the mark names, and both have to do with the same global variable. That is known with the
//! whole program.
use super::calls::Past;
use super::origin::{Has, May, Of, Origin, State};
use super::trace::{Do, Ev, Part, Place, Root, Step, Who};
use super::types::{givers, mark, room};
use super::views::View;
use crate::ir::V;
use crate::moves::{inside_of, parts_of};
use crate::sema::{FnCx, TE, TEK, TS, Ty};
use std::collections::{BTreeSet, HashMap};

/// How a mark was made: by which function, unless that is only known when it runs, and the global variable lent to it.
pub(crate) type Made = (Option<usize>, Option<usize>);
/// How many variables of a function may be marks. The ku version has a bit for each.
const MARKS: usize = 8;

/// Whether this body has a mark.
pub(crate) fn marked(f: &FnCx, level: usize) -> bool {
    f.vars.iter().any(|v| v.level == level && !v.param && mark(f.cx, &f.res(&v.ty)).is_some())
}
impl Origin<'_, '_> {
    /// The variable, if this is a mark as a whole.
    fn mark_of(&self, p: &Place) -> Option<V> {
        p.all_of().filter(|v| mark(self.f.cx, &self.t.types[*v]).is_some())
    }
    /// A node that comes from somewhere: it may be from the time of all marks that are held.
    pub fn got(&mut self, node: usize, made: bool, held: &[V], line: u32) -> Has {
        held.iter().map(|m| (self.loan(Of::Held(*m, node, made), line), 0, May::Read)).collect()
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
            return self.got(node, false, held, line);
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
            let l = self.loan(Of::Held(m, node, false), line);
            s.entry(v).or_default().insert((l, 0, May::Read));
        }
    }
    /// The marks that go from one variable to another one here.
    fn moves(&self, e: &Ev) -> Vec<(V, V)> {
        match &e.what {
            Do::Def(v, parts) => if let [Part::Take(p)] = &parts[..] && let Some(m) = self.mark_of(p) { vec![(m, *v)] } else { vec![] },
            Do::Put(p, t) => if let Some(v) = self.mark_of(p) { vec![(*t, v)] } else { vec![] },
            Do::Swap(old, p, t) => if let Some(v) = self.mark_of(p) { vec![(v, *old), (*t, v)] } else { vec![] },
            Do::Join | Do::Either | Do::Head | Do::Out(_) | Do::Begin(_) | Do::Fill(..) | Do::Look(..) | Do::Aim(_) | Do::Tag(_) | Do::Change(_) | Do::Open(..) | Do::Call(..)
            | Do::Drop(_) | Do::End(_) | Do::Turn(_) | Do::Fail(_) | Do::Return(_) | Do::Point(_) => vec![],
        }
    }
    /// A mark goes somewhere, and what was got while it was held goes by its new name.
    pub fn marks(&mut self, e: &Ev, s: &mut State) {
        if !self.marked {
            return;
        }
        let names = self.moves(e);
        // A variable that gets a new one had none, or it went here: `View::back` has looked at that.
        for (from, to) in names {
            self.gone(s, &[to]);
            let all: Vec<(usize, usize)> = (0..self.loans.len()).filter_map(|l| match self.loans[l].of {
                Of::Held(m, node, made) if m == from => Some((l, self.loan(Of::Held(to, node, made), self.loans[l].line))),
                Of::Held(..) | Of::Place(_) | Of::Caller(..) | Of::Given(_) | Of::Stays => None,
            }).collect();
            for h in s.values_mut() {
                *h = std::mem::take(h).into_iter().map(|(l, d, c)| (all.iter().find(|a| a.0 == l).map_or(l, |a| a.1), d, c)).collect()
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
        let mut made: HashMap<V, Vec<Made>> = HashMap::new();
        for e in &self.o.t.evs {
            let Do::Call(r, who, args) = &e.what else { continue };
            let by = if let Who::Fn(f) = who { Some(*f) } else { None };
            let how = (by, args.iter().rev().find_map(|a| global(a.0)));
            // One that is lent to be changed may be another one afterwards.
            for m in args.iter().filter_map(|a| self.lent(a.0)).chain([*r]).filter(|m| mark(self.o.f.cx, &self.o.t.types[*m]).is_some()) {
                made.entry(m).or_default().push(how)
            }
        }
        loop {
            let mut more = false;
            for (from, to) in self.o.t.evs.iter().flat_map(|e| self.o.moves(e)) {
                for m in made.get(&from).cloned().unwrap_or_default() {
                    let all = made.entry(to).or_default();
                    if !all.contains(&m) {
                        all.push(m);
                        more = true
                    }
                }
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
        let from = |m: V| if self.o.f.vars.get(m).is_none() { self.o.t.evs.iter().flat_map(|e| self.o.moves(e)).find(|(_, to)| *to == m).map(|(from, _)| from) } else { None };
        std::iter::successors(Some(m), |m| from(*m)).last().unwrap()
    }
    /// Marks go here; whoever gets one says with `by` which function that is.
    fn went(&self, marks: &[V], by: Option<Option<usize>>, s: &State, later: &[V]) {
        for z in later {
            for (l, ..) in s.get(z).into_iter().flatten() {
                let loan = &self.o.loans[*l];
                let Of::Held(m, node, made) = loan.of else { continue };
                if !marks.contains(&m) {
                    continue;
                }
                let cx = &self.o.f.cx;
                let givers = if made { room(cx, node).into_iter().collect() } else { givers(cx, node) };
                self.flows().past(Past {
                    file: self.file(),
                    line: loan.line,
                    text: format!("{} gives back what {} leads to, but that is used later", self.name(self.named(m)), self.name(*z)),
                    of: mark(cx, &self.o.t.types[m]).unwrap(),
                    made: self.made.get(&m).cloned().unwrap_or_default(),
                    by,
                    givers,
                })
            }
        }
    }
    /// What is cleaned up here may be a mark. What a function gives is still used then.
    pub fn back(&self, e: &Ev, s: &State, later: &[V], gone: &[V]) {
        if self.o.marked && !gone.is_empty() {
            let mut later = later.to_vec();
            if let Do::Return(Some(t)) = e.what { later.push(t) }
            self.went(gone, None, s, &later)
        }
    }
    /// A function gets marks.
    pub fn passed(&self, args: &[V], by: Option<usize>, s: &State, later: &[V]) {
        if self.o.marked {
            self.went(args, Some(by), s, later);
            let lent: Vec<V> = args.iter().filter_map(|a| self.lent(*a)).collect();
            self.went(&lent, None, s, later)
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
