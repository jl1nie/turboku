//! Which functions and closures a value may be (rule A: `who` in `calls`). A closure is only in variables and
//! parameters of its own kind, so it can be followed; a function that goes anywhere else is a value, and may be called
//! by whoever calls one.
use super::calls::{Callee, inner};
use super::trace::{Code, Do, Part, Place, Trace};
use crate::ir::V;
use crate::sema::{FnCx, Ty};
use std::collections::BTreeSet;

/// Where one comes from: it is this, or what is in this variable.
enum From {
    Is(Callee),
    In(V),
}
/// For each body, for each variable and value on its way.
pub(crate) fn codes(f: &FnCx, t: &[Trace], me: usize) -> Vec<Vec<BTreeSet<Callee>>> {
    let n = f.vars.len();
    let mut out: Vec<Vec<BTreeSet<Callee>>> = t.iter().map(|t| vec![BTreeSet::new(); t.types.len()]).collect();
    for (v, x) in f.vars.iter().enumerate().filter(|(_, x)| x.param && matches!(f.res(&x.ty), Ty::Clo(_))) {
        let of = if x.level == 0 { me } else { inner(me, x.level - 1) };
        out.iter_mut().for_each(|o| _ = o[v].insert(Callee::Param(of, v)))
    }
    let mut goes: Vec<(usize, V, From)> = vec![];
    let value = |c: &Code| match c {
        Code::Fn(g) => *g,
        Code::Closure(k) => inner(me, *k),
    };
    for (k, t) in t.iter().enumerate() {
        let clo = |v: V| matches!(t.types[v], Ty::Clo(_));
        // What is in a place that nobody follows may be any.
        let from = |p: &Place| match p.all_of() {
            Some(v) if clo(v) => From::In(v),
            _ => From::Is(Callee::Value(None)),
        };
        let part = |to: V, p: &Part| match p {
            Part::Code(c) if clo(to) => Some((k, to, From::Is(Callee::Fn(value(c))))),
            Part::Code(c) => {
                let of = match c {
                    Code::Fn(g) => f.cx.sigs[*g].clone(),
                    Code::Closure(k) => f.clos[*k].kind(),
                };
                f.cx.safe.borrow_mut().value(value(c), &of);
                None
            }
            Part::Take(p) | Part::Lend(p, _) if clo(to) => Some((k, to, from(p))),
            Part::Take(_) | Part::Lend(..) | Part::Uses(..) | Part::New => None,
        };
        for e in &t.evs {
            match &e.what {
                Do::Def(v, parts) => goes.extend(parts.iter().filter_map(|p| part(*v, p))),
                Do::Open(_, names, _) => goes.extend(names.iter().filter_map(|(v, p)| part(*v, p))),
                Do::Put(p, v) | Do::Swap(_, p, v) if clo(*v) => if let Some(to) = p.all_of() { goes.push((k, to, From::In(*v))) },
                Do::Call(r, ..) if clo(*r) => goes.push((k, *r, From::Is(Callee::Value(None)))),
                Do::Join | Do::Either | Do::Head | Do::Out(_) | Do::Begin(_) | Do::Put(..) | Do::Swap(..) | Do::Fill(..) | Do::Look(..) | Do::Aim(_) | Do::Tag(_) | Do::Change(..)
                | Do::Call(..) | Do::Drop(_) | Do::End(_) | Do::Turn(_) | Do::Fail(_) | Do::Return(_) | Do::Point(_) => (),
            }
        }
    }
    let mut more = true;
    while more {
        more = false;
        for (k, to, from) in &goes {
            let new = match from {
                From::Is(c) => BTreeSet::from([*c]),
                From::In(v) => out[*k][*v].clone(),
            };
            // The variables of the source are the same in all bodies.
            let bodies = if *to < n { 0..t.len() } else { *k..*k + 1 };
            for b in bodies {
                let was = out[b][*to].len();
                out[b][*to].extend(&new);
                more |= out[b][*to].len() != was
            }
        }
    }
    out
}
