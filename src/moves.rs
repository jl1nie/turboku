//! Ownership: a value of an own type is used up at most once, and what is still held where
//! its variable ends is dropped there.
//!
//! One walk over a function after its types are known, before lowering. Two bits a variable:
//! its value is gone (or was never there), so using it is an error, or it is held, so it is
//! dropped where the variable ends. They never hold together: where two ways meet and only
//! one of them has given the value away, the other one drops it at its end. So nothing has
//! to be remembered at run time, but for a loop that ends by itself or by a break that has
//! given a value away.
//!
//! `prepare` puts a point wherever a drop may be needed, and names values that may need one;
//! the walk says which variables are dropped at which point; `fill` writes the calls.
use crate::ir::V;
use crate::safe::own::{self, Act, Plan};
use crate::safe::{trace, trees};
use crate::sema::{FnCx, TE, TEK, TS, Ty};
use crate::{Res, err};

/// Gives the variables that are more than read, and puts the drops into the body.
pub(crate) fn check(f: &mut FnCx, body: &mut Vec<TS>, me: usize) -> Res<Vec<bool>> {
    // Even a function without such a variable may throw one away.
    let owns = f.cx.structs.iter().any(|s| s.own);
    let mut points = 0;
    if owns {
        points = crate::prepare::prepare(f, body)?
    }
    let mut plan = Plan::default();
    trees::body(f, me, body, "Z");
    let bodies = trace::all(f, body);
    let owners = bodies.iter().enumerate().try_for_each(|(n, t)| own::check(f, t, n, &mut plan));
    trees::acts(me, &plan.acts);
    // Who gives away what moves, or what has an owner, twice.
    owners.map_err(|e| crate::Error { rule: Some(7), ..e })?;
    let new = std::env::var("KU_OLD").is_err();
    if !new { crate::safe::rules::all(f, &bodies, me, &plan) }
    let (first, mut more) = (f.cx.found.borrow().len(), 0);
    if !trees::wanted() {
        crate::safe::views::all(f, &bodies, me, &plan);
        more = f.cx.found.borrow().len() - first
    }
    let Plan { acts, whole, bodies: _ } = plan;
    // What drops a type would call itself without an end.
    if let Some(v) = acts.values().flatten().find_map(|a| match a { Act::Drop(v) | Act::DropIf(_, v) if f.vars[*v].param && f.vars[*v].level == 0 => Some(*v), _ => None }.filter(|v| matches!(f.res(&f.vars[*v].ty), Ty::Struct(i, _) if f.cx.structs[i].drop == Some(me)))) {
        return err(f.vars[v].line, format!("'{}' has to be taken apart here, as this is what drops it: let {}(...) = {0}", f.vars[v].name, f.cx.show(&f.res(&f.vars[v].ty))));
    }
    let mut flags = std::collections::HashSet::new();
    if owns && points > 0 && acts.values().any(|a| !a.is_empty()) {
        flags = crate::fill::fill(f, body, acts)?
    }
    if new && !f.cx.is_extern(me) {
        let mut core = std::mem::take(&mut *f.cx.core.borrow_mut());
        core.early |= first > 0;
        let l = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| crate::safe::unfold::all(f, body, me, &flags, &mut core))).unwrap_or_else(|e| { f.cx.view(0, format!("PANIC {:?}", e.downcast_ref::<String>())); vec![] }); // DEBUG
        for (n, x) in l {
            if std::env::var("KU_TREE").is_ok() { eprintln!("{x:#?}") } // DEBUG
            for m in crate::safe::judge::judge(&core.prog, &x) {
                f.cx.mistake(Some(m.rule), m.line, m.text)
            }
            core.prog.keep(n, x)
        }
        f.cx.core.replace(core);
        // What the rules say comes first.
        f.cx.found.borrow_mut()[first..].rotate_left(more)
    }
    if std::env::var("KU_TREE").is_ok() { eprintln!("fn {me}\n{}", crate::safe::trees::brief(f, body)) } // DEBUG
    Ok(whole)
}
/// All expressions and blocks right inside of a statement.
pub(crate) fn inside_of<'a>(s: &'a mut TS) -> (Vec<&'a mut TE>, Vec<&'a mut Vec<TS>>) {
    match s {
        TS::Update(a, b) | TS::Init(a, b) | TS::Set(a, b) => (vec![a, b], vec![]),
        TS::Expr(a) | TS::Take(a, _) => (vec![a], vec![]),
        TS::Return(a) => (a.iter_mut().collect(), vec![]),
        TS::If(c, a, b) => (vec![c], vec![a, b]),
        TS::While(c, b) => (vec![c], vec![b]),
        TS::Loop(b, _) => (vec![], vec![b]),
        TS::Steps(c, _, b, d) => (c.iter_mut().collect(), vec![b, d]),
        TS::For(_, a, b, c) => (vec![a, b], vec![c]),
        TS::Each(_, _, a, _, b) => (vec![a], vec![b]),
        TS::Match(e, arms, o, _) => (vec![e], arms.iter_mut().map(|a| &mut a.1).chain([o]).collect()),
        TS::MatchE(e, arms, o, _) => (vec![e], arms.iter_mut().map(|a| &mut a.2).chain([o]).collect()),
        TS::Break | TS::Continue | TS::Never | TS::Fail | TS::Decl(_) | TS::End(_) | TS::Point(_) => (vec![], vec![]),
    }
}
/// The expressions right inside of one, in the order they are worked out.
pub(crate) fn parts_of(e: &mut TE) -> Vec<&mut TE> {
    match &mut e.k {
        TEK::Int(_) | TEK::Local(_) | TEK::Global(_) | TEK::Str(_) | TEK::Func(_) | TEK::Closure(_) | TEK::At(_) | TEK::Is(..) | TEK::Empty => vec![],
        TEK::Deref(a) | TEK::Field(a, _) | TEK::Un(_, a) | TEK::Cast(a) | TEK::Addr(a, _) | TEK::Plain(a) | TEK::Half(a, _) | TEK::Panic(a) | TEK::Do(_, a) => vec![a],
        TEK::Index(a, b, _) | TEK::Bin(_, a, b) | TEK::Replace(a, b) | TEK::Slice(a, b) | TEK::Check(a, b, _) => vec![a, b],
        TEK::Call(_, a) | TEK::Make(_, a) => a.iter_mut().collect(),
        TEK::CallP(f, a) => [&mut **f].into_iter().chain(a).collect(),
        TEK::Show(a, _, b) => [&mut **a].into_iter().chain(b).collect(),
    }
}
/// A variable as an expression.
pub(crate) fn local(v: V, ty: &Ty, line: u32) -> TE {
    TE { k: TEK::Local(v), ty: ty.clone(), line }
}
