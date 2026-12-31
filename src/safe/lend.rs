//! While something is looked at, it does not change; while it is lent to be changed, nobody else even reads it
//! (docs/LANGUAGE.md 26.1; rule B of Small.lean, where this is `hit`).
//!
//! Every event reads and changes places. That is wrong if a variable that is used later has a loan of such a
//! place. A variable, a global variable and what a reference to change something leads to are all one kind of
//! place here. Not so a node: what is in it may change while it is looked at (Node.lean).
use super::origin::{Has, May, Of, Origin, Spot, State, Way};
use super::trace::{Do, Ev, Part, Place, Root, Step, Who};
use super::views::View;
use super::types::turns;
use crate::ir::V;
use crate::sema::Ty;
use std::cell::RefCell;

/// Something is done with a place.
pub(crate) struct Access {
    pub spot: Spot,
    pub change: bool,
    /// Also with all that lies behind the references in it.
    pub deep: bool,
    /// How many references it follows, those that only read too.
    pub by: usize,
    /// Whoever stands for this place does it.
    pub who: Option<V>,
    /// The enums that get another variant by it, wherever they are.
    pub turns: Vec<Ty>,
    /// It is reached by way of a node or a pointer.
    pub away: bool,
    /// It may be this place, by its type: that is wrong for who has a name for something in an enum.
    pub stray: bool,
}
/// Whether something of the one is something of the other.
fn overlap(loan: &Spot, a: &Access) -> bool {
    if loan.root != a.spot.root {
        return false;
    }
    for (x, y) in loan.way.iter().zip(&a.spot.way) {
        let apart = !super::without("lend-parts") && match (x, y) {
            (Step::Part(a, b), Step::Part(c, d)) => b <= c || d <= a,
            (Step::In(k, x), Step::In(n, y)) => k == n && x != y,
            (Step::Part(..) | Step::Elem | Step::To | Step::In(..), _) => false,
        };
        if apart {
            return false;
        }
    }
    // What is put into a reference does not change what that led to.
    let rest = &loan.way[loan.way.len().min(a.spot.way.len())..];
    a.deep || !rest.contains(&Step::To)
}
impl Origin<'_, '_> {
    fn access(&self, p: &Place, change: bool, deep: bool) -> Access {
        let spot = self.spot(p);
        let mut turned = vec![];
        if change && p.way.iter().any(|w| w.0 == Step::To) {
            turns(self.f.cx, &p.ty, &mut turned)
        }
        let ways = self.ways(p);
        // Behind a `&T`, in a node and behind a pointer it is not this place that changes.
        let change = change && !spot.more;
        Access { change, deep, spot, who: None, by: ways.iter().take_while(|w| **w != Way::Away).count(), turns: turned, away: ways.contains(&Way::Away), stray: false }
    }
    /// What this part of a value does with the place that it comes from.
    fn access_of(&self, p: &Part, to: V) -> Option<Access> {
        match p {
            Part::Take(p) => Some(match self.less(p, to) {
                Some(p) => self.access(&p, false, true),
                None => self.access(p, self.f.cx.moves(&p.ty), true),
            }),
            // Who only counts where something is does not look there.
            Part::Lend(_, false) if self.t.types[to].int() => None,
            Part::Lend(p, change) | Part::Uses(p, change) => Some(self.access(p, *change, true)),
            Part::New | Part::Code(_) => None,
        }
    }
    /// All that an event does.
    pub fn accesses(&self, e: &Ev) -> Vec<Access> {
        match &e.what {
            Do::Join | Do::Either | Do::Head | Do::Out(_) | Do::Begin(_) | Do::Aim(_) | Do::Call(..) | Do::Drop(_) | Do::End(_) | Do::Turn(_) | Do::Fail(_) | Do::Return(_)
            | Do::Point(_) | Do::Fill(..) => vec![],
            Do::Def(v, parts) => parts.iter().filter_map(|p| self.access_of(p, *v)).collect(),
            Do::Put(p, _) | Do::Change(p) => vec![self.access(p, true, false)],
            Do::Swap(_, p, _) => vec![self.access(p, true, true)],
            Do::Look(p, deep) => vec![self.access(p, false, *deep)],
            Do::Tag(p) => vec![self.access(p, false, false)],
            Do::Open(p, names, _) => {
                let takes = p.all_of().is_some() && names.iter().any(|n| self.f.takes(n.0));
                let all = self.access(p, takes, takes);
                names.iter().filter_map(|(v, p)| self.access_of(p, *v)).chain([all]).collect()
            }
        }
    }
    /// The variables whose values an event reads, and those that get a new one.
    pub fn uses(&self, e: &Ev, out: &mut Vec<V>, new: &mut Vec<V>) {
        let out = RefCell::new(out);
        let root = |p: &Place| if let Root::Var(v) = p.root { out.borrow_mut().push(v) };
        // Who reads a number in it does not ask where the rest leads.
        let read = |p: &Place| if p.way.iter().any(|w| w.0 == Step::To) || self.matters(&p.ty) { root(p) };
        let part = |p: &Part| match p {
            Part::Take(p) => read(p),
            Part::Lend(p, _) | Part::Uses(p, _) => root(p),
            Part::New | Part::Code(_) => (),
        };
        match &e.what {
            Do::Join | Do::Either | Do::Head | Do::Out(_) | Do::Return(None) | Do::Point(_) => (),
            Do::Begin(v) => new.push(*v),
            Do::Def(v, parts) => {
                parts.iter().for_each(part);
                new.push(*v)
            }
            Do::Put(p, t) => {
                match p.all_of() {
                    Some(v) => new.push(v),
                    // The rest of it is not used when a part gets a value, but a reference on the way is.
                    None if p.way.iter().any(|w| w.0 == Step::To) => root(p),
                    None => (),
                }
                out.borrow_mut().push(*t)
            }
            Do::Swap(old, p, t) => {
                root(p);
                out.borrow_mut().push(*t);
                new.push(*old)
            }
            Do::Fill(p, t) => {
                root(p);
                out.borrow_mut().push(*t)
            }
            // How long something is says nothing of where it leads.
            Do::Look(p, false) | Do::Tag(p) if !p.way.iter().any(|w| w.0 == Step::To) => (),
            Do::Look(p, _) | Do::Tag(p) | Do::Change(p) => read(p),
            Do::Aim(_) => (),
            Do::Open(p, names, _) => {
                read(p);
                for (v, p) in names {
                    part(p);
                    new.push(*v)
                }
            }
            Do::Call(r, who, args) => {
                out.borrow_mut().extend(args.iter().map(|a| a.0));
                if let Who::Value(v) = who {
                    out.borrow_mut().push(*v)
                }
                new.push(*r)
            }
            Do::Drop(t) | Do::Return(Some(t)) => out.borrow_mut().push(*t),
            Do::End(v) | Do::Turn(v) | Do::Fail(v) => new.extend(v),
        }
    }
}
impl View<'_, '_> {
    /// What is done by way of a slice without a name is done where that was made. So is what somebody writes who has
    /// it only to read: no type lets that through, and if one does it counts there.
    pub fn also(&self, a: &Access, s: &State) -> Vec<Access> {
        if super::without("lend-also") {
            return vec![];
        }
        let Root::Var(v) = a.spot.root else { return vec![] };
        let Some(Step::To) = a.spot.way.first() else { return vec![] };
        let by = |l: &(usize, u8, May)| l.2 == May::Stand && self.o.stands(v) || l.2 == May::Read && l.1 == 0 && a.change;
        s.get(&v).into_iter().flatten().filter(|l| by(l)).filter_map(|l| if let Of::Place(p) = &self.o.loans[l.0].of { Some(p) } else { None }).map(|p| {
            let mut spot = p.clone();
            spot.way.extend(&a.spot.way[1..]);
            Access { spot, who: Some(v), turns: vec![], ..*a }
        }).collect()
    }
    /// Nobody knows which enum it is that changes in a node, or where a view leads that was in a global variable. It
    /// may be any of that type in a global variable (26.1 rule 5; rule E of Small.lean). Who looks at the enum
    /// itself finds another value the next time, which is right. Only a name for what is in it must not be there.
    pub fn strays(&self, a: &Access, s: &State) -> Vec<Access> {
        let far = |of: &Of| match of {
            Of::Given(_) | Of::Stays | Of::Raw => true,
            Of::Place(p) => matches!(p.root, Root::Global(_)) && p.way.contains(&Step::To),
            Of::Caller(..) | Of::Held(..) => false,
        };
        let by = match a.spot.root {
            Root::Global(_) => a.by > 0,
            Root::Var(v) => s.get(&v).into_iter().flatten().any(|(l, d, _)| (*d as usize) < a.by && far(&self.o.loans[*l].of)),
        };
        if a.turns.is_empty() || !a.away && !by || super::without("lend-strays") {
            return vec![];
        }
        let all = self.o.f.cx.globals.iter().enumerate().filter(|(_, g)| {
            let mut has = vec![];
            turns(self.o.f.cx, &g.1, &mut has);
            has.iter().any(|t| a.turns.contains(t))
        });
        all.map(|(g, _)| Access { spot: p_of(g), change: true, deep: false, by: 0, who: None, turns: vec![], away: false, stray: true }).collect()
    }
    /// Nobody who is used later may have a loan that this is against.
    pub fn hit(&self, a: &Access, who: &str, has: &Has, line: u32) {
        for (l, _, c) in has {
            let loan = &self.o.loans[*l];
            match &loan.of {
                Of::Place(_) if super::without("lend-hit") => (),
                Of::Place(p) if (!a.stray || inner(p)) && (a.change || *c == May::Change && !super::without("lend-read")) && overlap(p, a) => {
                    let how = if *c == May::Change { "changed" } else { "looked at" };
                    let (what, does) = (self.spot(p), if a.change { "changes" } else { "is looked at" });
                    self.tell(line, format!("{what} {does}, but {who} from line {} is used later, by which it is {how}", loan.line));
                }
                // Which global variables that leads to is known when all functions are.
                Of::Given(f) if !super::without("lend-given") && !a.stray && (a.change || *c == May::Change) => {
                    if let Root::Global(g) = a.spot.root {
                        let text = format!("'{}' {}, but {who} from line {} is used later, which may lead there", self.o.f.cx.globals[g].0, if a.change { "changes" } else { "is looked at" }, loan.line);
                        self.flows().late(self.file(), line, text, Of::Given(*f), Of::Place(p_of(g)))
                    }
                }
                Of::Place(_) | Of::Caller(..) | Of::Given(_) | Of::Stays | Of::Raw | Of::Held(..) => (),
            }
        }
    }
}
/// Whether this is something in an enum.
pub(crate) fn inner(p: &Spot) -> bool {
    p.way.iter().any(|w| matches!(w, Step::In(..)))
}
fn p_of(g: usize) -> Spot {
    Spot { root: Root::Global(g), way: vec![], far: 0, more: false }
}
