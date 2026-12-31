//! One owner: a value whose type moves is used up at most once, and what is still held where its variable ends
//! is dropped there (docs/LANGUAGE.md 13). The names are those of the proof, Own.lean.
//!
//! At each event a variable is held, or gone: it was given away, or has no value yet. Where ways meet it is held
//! only if it is on all of them; a way that still holds what another one has given away drops it at its end. So
//! nothing has to be remembered at run time, but for a loop that ends by itself or by a break that has given
//! a value away. All ways lead forward, but those to the head of a loop, where what holds is what held before it.
use super::trace::{Do, Ev, Part, Place, Root, Step, Trace};
use super::types::has_mark;
use crate::ast::Lend;
use crate::ir::V;
use crate::sema::{FnCx, Kind, Ty};
use crate::{Res, err};
use std::collections::HashMap;

/// What is done at a point.
#[derive(Clone, Copy, PartialEq, Debug)]
pub(crate) enum Act {
    Drop(V),
    /// The variable was given away before a break, here if true: for the loop behind a point.
    Flag(usize, V, bool),
    /// Only when the loop has ended by itself.
    DropIf(usize, V),
}
#[derive(Default)]
pub(crate) struct Plan {
    pub acts: HashMap<usize, Vec<Act>>,
    /// Of the function and of each closure, for each event: what is dropped there, in this order, and the marks
    /// that are held before it.
    pub bodies: Vec<Vec<(Vec<V>, Vec<V>)>>,
    /// Variables whose value goes somewhere as a whole, or that may change: the rest are only read.
    pub whole: Vec<bool>,
}
#[derive(Clone, PartialEq, Debug)]
struct State {
    gone: Vec<bool>,
    /// Values on their way that a variable has given: until somebody gets them they are still where they were,
    /// so who leaves the function now drops them.
    flight: Vec<(V, V)>,
}
struct Own<'a, 'b> {
    f: &'a FnCx<'b>,
    t: &'a Trace,
    /// The closure this is, 0 for the function itself.
    level: usize,
    /// Those of types with an owner, those that are gone once their value was put somewhere, and those that may be
    /// without a value too.
    own: Vec<bool>,
    moves: Vec<bool>,
    track: Vec<bool>,
    /// The last time it was given away: line and expression. Line 0: there was no value yet.
    gave: Vec<(u32, usize)>,
    /// The last expression that used it.
    used: Vec<usize>,
    /// The event where it began, and all in the order in which they did.
    begun: Vec<usize>,
    order: Vec<V>,
    /// Is to be done at the next point: what a loop has left.
    after: Vec<Act>,
    p: &'a mut Plan,
}
/// Finds what is given away twice, and says what is dropped where.
pub(crate) fn check(f: &FnCx, t: &Trace, level: usize, plan: &mut Plan) -> Res<()> {
    let hidden = |v: &crate::sema::LVar| matches!(v.kind, Kind::Made | Kind::Kept);
    let own: Vec<bool> = f.vars.iter().map(|v| f.cx.own(&f.res(&v.ty))).collect();
    let moves: Vec<bool> = f.vars.iter().zip(&own).map(|(v, o)| *o || !hidden(v) && f.cx.solo(&f.res(&v.ty))).collect();
    let track = f.vars.iter().zip(&moves).map(|(v, o)| *o || !hidden(v) && !f.cx.has_array(&f.res(&v.ty))).collect();
    let n = f.vars.len();
    plan.whole.resize(n, false);
    plan.bodies.push(vec![(vec![], vec![]); t.evs.len()]);
    let marks: Vec<V> = (0..n).filter(|v| f.vars[*v].level == level && !f.vars[*v].param && has_mark(f.cx, &t.types[*v]).is_some()).collect();
    let mut o = Own { f, t, level, own, moves, track, gave: vec![(0, 0); n], used: vec![usize::MAX; n], begun: vec![0; n], order: (0..n).collect(), after: vec![], p: plan };
    // What is behind an event: only kept where ways part or meet, and at the head of a loop.
    let mut after: HashMap<usize, State> = HashMap::new();
    let mut last: Option<State> = None;
    let mut from: Vec<Vec<usize>> = vec![vec![]; t.evs.len()];
    for (i, e) in t.evs.iter().enumerate() {
        e.to.iter().filter(|t| **t > i).for_each(|t| from[*t].push(i))
    }
    // There is one way to it, from the event before, and nothing to do for it.
    let plain = |i: usize| i > 0 && i < from.len() && from[i][..] == [i - 1] && !matches!(t.evs[i].what, Do::Out(_) | Do::Either);
    for (i, e) in t.evs.iter().enumerate() {
        let s = if i == 0 {
            Some(o.start())
        } else if plain(i) {
            last.take()
        } else {
            let ways = from[i].iter().filter_map(|w| after.get(w).map(|s| (*w, s.clone()))).collect();
            o.meet(i, ways)?
        };
        last = None;
        let Some(mut s) = s else { continue };
        if !marks.is_empty() {
            o.p.bodies[level][i].1 = marks.iter().copied().filter(|v| o.begun[*v] > 0 && !s.gone[*v]).collect()
        }
        o.event(i, e, &mut s, &after)?;
        if e.to[..] != [i + 1] || !plain(i + 1) || matches!(e.what, Do::Head) {
            after.insert(i, s.clone());
        }
        last = Some(s)
    }
    Ok(())
}
impl Own<'_, '_> {
    /// Parameters have a value; what is outside of a closure does too, or it could not be used there.
    fn start(&self) -> State {
        State { gone: (0..self.own.len()).map(|v| self.own[v] && self.f.vars[v].level == self.level && !self.f.vars[v].param).collect(), flight: vec![] }
    }
    fn name(&self, v: V) -> &str {
        &self.f.vars[v].name
    }
    fn show(&self, t: &Ty) -> String {
        self.f.cx.show(t)
    }
    fn held(&self, s: &State, v: V) -> bool {
        self.own[v] && !s.gone[v]
    }
    fn act(&mut self, point: usize, a: Act) {
        self.p.acts.entry(point).or_default().push(a)
    }
    fn drops(&mut self, i: usize, v: V) {
        self.p.bodies[self.level][i].0.push(v)
    }
    /// What holds where these ways meet: gone on one of them is gone.
    fn join(&self, ways: &[(usize, State)]) -> Option<State> {
        let mut all = ways.first()?.1.clone();
        for (_, s) in &ways[1..] {
            for (a, b) in all.gone.iter_mut().zip(&s.gone) {
                *a = if super::without("own-join") { *a && *b } else { *a || *b }
            }
        }
        Some(all)
    }
    /// Each way drops at its end what it still holds and the others do not.
    fn conv(&mut self, ways: &[(usize, State)], all: &State) {
        if super::without("own-conv") {
            return;
        }
        for v in 0..self.own.len() {
            for (w, s) in ways {
                if all.gone[v] && self.held(s, v) {
                    self.act(self.t.evs[*w].point, Act::Drop(v));
                    self.drops(*w, v)
                }
            }
        }
    }
    fn meet(&mut self, i: usize, mut ways: Vec<(usize, State)>) -> Res<Option<State>> {
        match self.t.evs[i].what {
            Do::Out(head) => self.leaves(head, &mut ways),
            Do::Either => {
                if let [(_, a), (_, b)] = &ways[..]
                    && !super::without("own-both-ways")
                    && let Some(v) = (0..a.gone.len()).find(|v| self.moves[*v] && a.gone[*v] != b.gone[*v])
                {
                    return err(self.gave[v].0, format!("'{}' is given away behind && or ||, which may not happen; use an if of its own", self.name(v)));
                }
            }
            Do::Join | Do::Head | Do::Begin(_) | Do::Def(..) | Do::Put(..) | Do::Swap(..) | Do::Fill(..) | Do::Look(..) | Do::Aim(_) | Do::Tag(_) | Do::Change(_) | Do::Open(..) | Do::Call(..)
            | Do::Drop(_) | Do::End(_) | Do::Turn(_) | Do::Fail(_) | Do::Return(_) | Do::Point(_) => (),
        }
        let all = self.join(&ways);
        if let Some(all) = &all && ways.len() > 1 {
            self.conv(&ways, all)
        }
        Ok(all)
    }
    /// Behind a loop. Who leaves it by its condition has no place of its own where it could drop something: that
    /// is done behind the loop, and a flag says whether a `break` has done it already.
    fn leaves(&mut self, head: usize, ways: &mut [(usize, State)]) {
        if super::without("own-leaves") {
            return;
        }
        let before = self.t.evs[head].point;
        let (breaks, ends): (Vec<usize>, Vec<usize>) = (0..ways.len()).partition(|w| matches!(self.t.evs[ways[*w].0].what, Do::Turn(_)));
        for v in 0..self.own.len() {
            let outside = self.begun[v] < head;
            if !ends.iter().any(|w| self.held(&ways[*w].1, v)) || outside && !breaks.iter().any(|w| ways[*w].1.gone[v]) {
                continue;
            }
            ends.iter().for_each(|w| ways[*w].1.gone[v] = true);
            if breaks.is_empty() {
                self.after.push(Act::Drop(v));
                continue;
            }
            self.act(before, Act::Flag(before, v, false));
            for w in &breaks {
                self.act(self.t.evs[ways[*w].0].point, Act::Flag(before, v, true))
            }
            self.after.push(Act::DropIf(before, v))
        }
    }
    /// These end, the last one first; what has a value is dropped.
    fn ends(&mut self, s: &mut State, of: &[V], i: usize) {
        let of: Vec<V> = self.order.iter().rev().copied().filter(|v| of.contains(v) && (self.held(s, *v) || self.own[*v] && s.flight.iter().any(|f| f.1 == *v))).collect();
        s.flight.retain(|f| !of.contains(&f.1));
        of.iter().for_each(|v| s.gone[*v] = true);
        of.iter().for_each(|v| self.drops(i, *v));
        self.p.acts.insert(self.t.evs[i].point, of.into_iter().map(Act::Drop).collect());
    }
    /// A variable is used, but its value stays.
    fn look(&mut self, s: &State, v: V, e: &Ev) -> Res<()> {
        if !self.track.get(v).is_some_and(|t| *t) {
            return Ok(());
        }
        self.used[v] = e.group;
        if s.gone[v] && !super::without("own-gone") {
            let (line, group) = self.gave[v];
            return err(e.line, match line {
                0 => format!("'{}' may have no value yet", self.name(v)),
                _ if group == e.group || s.flight.iter().any(|f| f.1 == v) => format!("'{}' is given away and used in the same expression", self.name(v)),
                _ => format!("'{}' was given away on line {line}", self.name(v)),
            });
        }
        Ok(())
    }
    fn at(&mut self, s: &State, p: &Place, e: &Ev) -> Res<()> {
        if let Root::Var(v) = p.root { self.look(s, v, e) } else { Ok(()) }
    }
    /// A variable gives its value away.
    fn give(&mut self, s: &mut State, v: V, e: &Ev) -> Res<()> {
        // That it may not be mentioned a second time makes the order inside an expression never matter.
        let twice = self.used[v] == e.group;
        self.look(s, v, e)?;
        if twice && !super::without("own-twice") {
            return err(e.line, format!("'{}' is given away and used in the same expression", self.name(v)));
        }
        if self.f.vars[v].level != self.level && !super::without("own-outside") {
            return err(e.line, format!("'{}' is given away inside a closure, which may be called again", self.name(v)));
        }
        s.gone[v] = true;
        self.gave[v] = (e.line, e.group);
        Ok(())
    }
    /// The value goes somewhere from here. Only a variable as a whole can give one away.
    fn hand(&mut self, s: &mut State, p: &Place, to: V, e: &Ev) -> Res<()> {
        let (own, solo) = (self.f.cx.own(&p.ty), self.f.cx.solo(&p.ty));
        // One without a name is only another way to look at a slice.
        let look = to < self.own.len() && self.f.vars[to].kind == Kind::Made && !own;
        if let Some(v) = p.all_of() {
            if v >= self.own.len() {
                // What it had on its way goes on with it, or somebody has it now.
                let on = to >= self.own.len();
                s.flight.iter_mut().filter(|f| f.0 == v).for_each(|f| f.0 = to);
                s.flight.retain(|f| on || f.0 != to);
                return Ok(());
            }
            self.p.whole[v] = true;
            if look || !(self.own[v] || self.moves[v] && solo) {
                return self.look(s, v, e);
            }
            self.give(s, v, e)?;
            if to >= self.own.len() {
                s.flight.push((to, v))
            }
            return Ok(());
        }
        self.at(s, p, e)?;
        // What has no name and no place of its own is nobody else's.
        let loose = matches!(p.root, Root::Var(v) if v >= self.own.len() || matches!(self.f.vars[v].kind, Kind::Made | Kind::Kept)) && !p.way.iter().any(|w| w.0 == Step::To);
        if own && !loose || solo && !loose && !look || own && loose && !p.way.is_empty() {
            return self.stays(p, e);
        }
        Ok(())
    }
    /// Why nothing can be moved out of this place.
    fn stays(&self, p: &Place, e: &Ev) -> Res<()> {
        if super::without("own-stays") {
            return Ok(());
        }
        let t = self.show(&p.ty);
        let (from, instead) = match (p.way.last(), p.root) {
            (None, Root::Global(g)) => (format!("the global '{}'", self.f.cx.globals[g].0), format!("use replace({}, new value)", self.f.cx.globals[g].0)),
            (None, Root::Var(v)) => (format!("'{}'", self.name(v)), "use replace".into()),
            (Some((Step::To, _)), Root::Var(v)) if p.way.len() == 1 && self.f.vars.get(v).is_some_and(|x| x.kind == Kind::Walks) => {
                return err(e.line, "these elements cannot be copied; write 'for x in &...'");
            }
            (Some((Step::To, _)), Root::Var(v)) if p.way.len() == 1 && self.f.vars.get(v).is_some_and(|x| x.lent != Lend::No) => {
                let how = if self.f.vars[v].param { "take the parameter by value" } else { "write it without ref in the pattern" };
                (format!("'{}', which is only lent here", self.name(v)), format!("{how} or use replace"))
            }
            (Some((Step::To, _)), _) => ("what a pointer points to".into(), "use replace(place, new value)".into()),
            (Some((Step::Elem, _)), _) => ("an array".into(), "use replace(element, new value)".into()),
            (Some((Step::Part(..) | Step::In(..), of)), _) => ("a field".into(), format!("take the whole apart: let {}(...) = value", self.show(of).split('<').next().unwrap())),
        };
        if !self.f.cx.own(&p.ty) && matches!(p.ty, Ty::Slice(..)) {
            return err(e.line, format!("a {t} cannot be moved out of {from}; lend it with [..], or use replace"));
        }
        err(e.line, format!("a {t} cannot be moved out of {from}; {instead}"))
    }
    /// Something may change there.
    fn touch(&mut self, p: &Place) {
        if let Root::Var(v) = p.root && v < self.own.len() && !p.way.iter().any(|w| w.0 == Step::To) {
            self.p.whole[v] = true
        }
    }
    fn part(&mut self, s: &mut State, p: &Part, to: V, e: &Ev) -> Res<()> {
        match p {
            Part::Take(p) => self.hand(s, p, to, e),
            Part::Lend(p, change) | Part::Uses(p, change) => {
                // What has another name now is more than read.
                if *change || to < self.own.len() && p.all_of().is_some() {
                    self.touch(p)
                }
                self.at(s, p, e)
            }
            Part::New | Part::Code(_) => Ok(()),
        }
    }
    /// Somebody has this value now.
    fn lands(&self, s: &mut State, t: V) {
        s.flight.retain(|f| f.0 != t)
    }
    fn gets(&self, s: &mut State, v: V) {
        if v < self.own.len() {
            s.gone[v] = false
        }
    }
    fn event(&mut self, i: usize, e: &Ev, s: &mut State, after: &HashMap<usize, State>) -> Res<()> {
        match &e.what {
            Do::Join | Do::Either | Do::Head | Do::Out(_) => (),
            Do::Begin(v) => {
                self.begun[*v] = i;
                self.order.retain(|w| w != v);
                self.order.push(*v);
                // One with an array in it begins with zeros.
                s.gone[*v] = self.track[*v] && (self.own[*v] || !self.f.cx.has_array(&self.t.types[*v]));
                self.gave[*v] = (0, 0)
            }
            Do::Def(v, parts) => {
                for p in parts {
                    self.part(s, p, *v, e)?
                }
                self.gets(s, *v)
            }
            Do::Put(p, t) => {
                self.touch(p);
                self.lands(s, *t);
                if let Some(v) = p.all_of() {
                    if s.flight.iter().any(|f| f.1 == v) {
                        return self.look(s, v, e);
                    }
                    if self.own[v] {
                        let old = if self.held(s, v) { vec![Act::Drop(v)] } else { vec![] };
                        if !old.is_empty() {
                            self.p.acts.insert(e.point, old);
                            self.drops(i, v)
                        }
                    }
                    self.gets(s, v)
                } else {
                    self.at(s, p, e)?
                }
            }
            Do::Swap(_, p, t) => {
                self.lands(s, *t);
                self.touch(p);
                self.at(s, p, e)?
            }
            Do::Fill(p, t) => {
                self.lands(s, *t);
                self.at(s, p, e)?
            }
            Do::Look(p, _) => self.at(s, p, e)?,
            Do::Tag(p) => {
                // What is taken apart behind it is no second use.
                let own = |p: &Place| if let Root::Var(v) = p.root && v < self.own.len() { Some((v, self.used[v])) } else { None };
                let was = own(p);
                self.at(s, p, e)?;
                if let Some((v, used)) = was { self.used[v] = used }
                if let Some(t) = p.all_of() {
                    self.lands(s, t)
                }
            }
            Do::Aim(p) => {
                if self.f.cx.own(&p.ty) {
                    let t = self.show(&p.ty);
                    return err(e.line, format!("the address of a {t} cannot be kept; it can only be lent to a parameter of type &{t}"));
                }
                self.touch(p);
                self.at(s, p, e)?
            }
            Do::Change(p) => self.touch(p),
            Do::Open(p, names, apart) => {
                let takes = *apart && matches!(p.ty, Ty::Struct(i, _) if self.f.cx.structs[i].own) || names.iter().any(|n| self.f.takes(n.0));
                match p.all_of() {
                    Some(v) if v < self.own.len() => {
                        if takes && self.moves[v] {
                            self.p.whole[v] = true;
                            self.give(s, v, e)?
                        } else {
                            self.look(s, v, e)?
                        }
                    }
                    Some(v) => self.lands(s, v),
                    None => {
                        self.at(s, p, e)?;
                        if takes {
                            self.stays(p, e)?
                        }
                    }
                }
                if names.iter().any(|n| matches!(n.1, Part::Lend(_, true))) {
                    self.touch(p)
                }
                names.iter().for_each(|n| self.gets(s, n.0))
            }
            Do::Call(_, _, args) => args.iter().for_each(|a| self.lands(s, a.0)),
            Do::Drop(t) => self.lands(s, *t),
            Do::End(v) | Do::Fail(v) => self.ends(s, v, i),
            Do::Turn(v) => {
                self.ends(s, v, i);
                if let Some(h) = e.to.iter().find(|h| **h < i) {
                    self.again(s, &after[h], *h, i)?
                }
            }
            Do::Return(t) => {
                t.iter().for_each(|t| self.lands(s, *t));
                let all: Vec<V> = (0..self.own.len()).filter(|v| self.f.vars[*v].level == self.level).collect();
                self.ends(s, &all, i)
            }
            Do::Point(n) => {
                let a = std::mem::take(&mut self.after);
                for a in &a {
                    if let Act::Drop(v) | Act::DropIf(_, v) = a { self.drops(i, *v) }
                }
                self.p.acts.insert(*n, a);
            }
        }
        Ok(())
    }
    /// The next turn has what the first one had: nothing less, and what is more is dropped.
    fn again(&mut self, s: &State, first: &State, head: usize, i: usize) -> Res<()> {
        for v in 0..self.own.len() {
            if self.begun[v] > head {
                continue;
            }
            if self.moves[v] && s.gone[v] && !first.gone[v] && !super::without("own-again") {
                return err(self.gave[v].0, format!("'{}' is given away inside the loop, so the next turn would not have it", self.name(v)));
            }
            if first.gone[v] && self.held(s, v) {
                self.act(self.t.evs[i].point, Act::Drop(v));
                self.drops(i, v)
            }
        }
        Ok(())
    }
}
