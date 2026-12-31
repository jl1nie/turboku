//! Nothing outlives what it looks at (docs/LANGUAGE.md 26.2 and 26.4; rule D of Small.lean, where this is `stays`).
//!
//! What lies in a global variable, in a node or behind a parameter stays when the function ends. So only what leads
//! to something global goes there, and nobody else has to follow it any more.
use super::origin::{Has, Of, State, Way};
use super::calls::By;
use super::trace::{Place, Root, Who};
use super::types::{puts, shares};
use super::views::View;
use crate::ir::V;
use crate::sema::Ty;

/// Where a value goes to stay.
#[derive(Clone, Copy, PartialEq)]
enum Stay {
    Global,
    Node,
    /// What this parameter leads to.
    Behind(V),
    /// A variable around the closure, or what that leads to: the function there does not see what a closure
    /// puts into its variables.
    Outside(V),
}
impl View<'_, '_> {
    fn mine(&self, v: V) -> bool {
        self.o.f.vars.get(v).is_none_or(|x| x.level == self.o.level)
    }
    /// Where this place is, if it stays.
    fn stay(&self, s: &State, p: &Place) -> Vec<Stay> {
        let away = p.way.iter().find_map(|w| match w.1 {
            Ty::Ref(_) => Some(true),
            Ty::Ptr(_) => Some(false),
            Ty::U8 | Ty::I8 | Ty::U16 | Ty::I16 | Ty::U32 | Ty::I32 | Ty::Usize | Ty::Bool | Ty::Void | Ty::Lent(..) | Ty::Arr(..) | Ty::Slice(..) | Ty::List(..)
            | Ty::Fn(_) | Ty::Clo(_) | Ty::Struct(..) | Ty::Enum(..) | Ty::Param(_) | Ty::Var(_) => None,
        });
        let ways = self.o.ways(p);
        if ways.contains(&Way::Away) {
            // Who follows a pointer answers for it.
            return if away == Some(true) { vec![Stay::Node] } else { vec![] };
        }
        let Root::Var(v) = p.root else { return vec![Stay::Global] };
        let mut out = if self.mine(v) { vec![] } else { vec![Stay::Outside(v)] };
        let there = self.o.holders(s, p);
        // Nobody knows where: then it may be anywhere.
        if there.is_empty() && !ways.is_empty() {
            out.push(Stay::Global)
        }
        for (l, _) in there {
            match &self.o.loans[l].of {
                Of::Given(..) | Of::Stays | Of::Raw => out.push(Stay::Global),
                Of::Held(..) => (),
                Of::Caller(x, _) => out.push(if self.o.f.vars[*x].param && self.mine(*x) { Stay::Behind(*x) } else { Stay::Outside(*x) }),
                Of::Place(p) => match p.root {
                    Root::Global(_) => out.push(Stay::Global),
                    Root::Var(w) if !self.mine(w) => out.push(Stay::Outside(w)),
                    Root::Var(_) => (),
                },
            }
        }
        out
    }
    /// What goes into this place leads to nothing that is gone before it.
    pub fn stays(&self, s: &State, p: &Place, t: V, line: u32) {
        let none = Has::new();
        let has = s.get(&t).unwrap_or(&none);
        if has.is_empty() || !self.leads(t) {
            return;
        }
        for to in self.stay(s, p) {
            let place = match to {
                Stay::Global => "a global".to_string(),
                Stay::Node => "a node".to_string(),
                Stay::Behind(p) | Stay::Outside(p) => format!("what {} leads to", self.name(p)),
            };
            for (l, ..) in has {
                let of = &self.o.loans[*l].of;
                if let Stay::Outside(v) = to {
                    let bad = match of {
                        Of::Place(p) => matches!(p.root, Root::Var(_)) && p.far == 0,
                        Of::Caller(x, _) => *x != v,
                        Of::Given(..) | Of::Stays | Of::Raw | Of::Held(..) => false,
                    };
                    if bad {
                        self.tell(line, format!("a closure cannot put a view of {} into {}, which is a variable from outside of it", self.what(of), self.name(v)))
                    }
                    continue;
                }
                match of {
                    Of::Place(p) if p.far == 0 && let Root::Var(x) = p.root => self.tell(line, format!("{place} would keep a view of {}, which is gone after the return", self.name(x))),
                    // What main gets is there until the end.
                    Of::Caller(x, inside) if !(*inside && to == Stay::Behind(*x)) && (self.o.level > 0 || !self.main()) => {
                        self.tell(line, format!("{place} would keep a view of what {} leads to, and nobody said that it lives long enough", self.name(*x)))
                    }
                    Of::Place(_) | Of::Caller(..) | Of::Given(..) | Of::Stays | Of::Raw | Of::Held(..) => (),
                }
            }
        }
    }
    /// What goes behind what the function was lent, or into what is around a closure, is something that it gives.
    pub fn puts(&self, s: &State, p: &Place, t: V) {
        let out = |to: Stay| matches!(to, Stay::Behind(_) | Stay::Outside(_));
        if !self.stay(s, p).into_iter().any(out) {
            return;
        }
        for (l, ..) in s.get(&t).into_iter().flatten() {
            let of = &self.o.loans[*l].of;
            if matches!(of, Of::Given(..) | Of::Stays | Of::Raw) || matches!(of, Of::Place(p) if matches!(p.root, Root::Global(_))) {
                self.flows().gives(self.id, By::Lent, of)
            }
        }
        if shares(self.o.f.cx, &self.o.t.types[t]) {
            self.flows().gives(self.id, By::Lent, &Of::Stays)
        }
    }
    /// The same by a call that hands such a thing on.
    pub fn puts_on(&self, s: &State, who: Who, args: &[V]) {
        for (v, _) in self.o.lent_to(s, args, puts) {
            let x = self.o.f.vars.get(v);
            if x.is_some_and(|x| x.param || x.level != self.o.level) {
                self.o.putters(who, args).into_iter().for_each(|c| self.flows().gives(self.id, By::Lent, &Of::Given(c, By::Lent)))
            }
        }
    }
    /// These end while others are still used.
    pub fn ends(&self, of: &[V], who: &str, has: &Has) {
        for (l, ..) in has {
            let loan = &self.o.loans[*l];
            if let Of::Place(p) = &loan.of
                && p.far == 0
                && let Root::Var(v) = p.root
                && of.contains(&v)
            {
                self.tell(loan.line, format!("{} is gone where {who} is still used", self.name(v)))
            }
        }
    }
    /// What it gives leads to nothing of its own, and only where it says.
    pub fn gives(&self, has: &Has, line: u32) {
        let from = self.o.f.cx.froms[self.me].as_deref().unwrap_or(&[]);
        for (l, ..) in has {
            let of = &self.o.loans[*l].of;
            match of {
                Of::Place(p) => match p.root {
                    Root::Var(x) if p.far == 0 && self.mine(x) => self.tell(line, format!("this leads to {}, which is gone after the return", self.name(x))),
                    Root::Global(_) => self.flows().gives(self.id, By::Result, of),
                    Root::Var(_) => (),
                },
                Of::Caller(x, _) if self.o.level == 0 && !from.contains(x) => self.tell(line, format!("this leads into {}, which 'from' does not name", self.name(*x))),
                Of::Caller(..) | Of::Held(..) => (),
                Of::Given(..) | Of::Stays | Of::Raw => self.flows().gives(self.id, By::Result, of),
            }
        }
    }
}
