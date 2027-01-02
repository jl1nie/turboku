//! A block with statements in it is all of a value, and no part of an expression: what it does
//! would happen while the other parts are on their way. Which blocks have none is seen in how
//! they are written, so this looks at a function right after it was read.
use crate::ast::*;
use crate::{Res, err};

/// Whether there is one value in it and nothing else.
fn value(b: &Block) -> bool {
    matches!(&b[..], [s] if plain(s))
}
fn plain(s: &Stmt) -> bool {
    match &s.k {
        SK::Expr(Expr { k: EK::Stmt(s), .. }) => plain(s),
        SK::Expr(_) => true,
        SK::If(_, a, b) => value(a) && value(b),
        SK::Match(_, arms, other) => arms.iter().all(|a| value(&a.1)) && other.iter().all(value),
        SK::Block(b) | SK::Unsafe(b) | SK::Atomic(b) => value(b),
        _ => false,
    }
}
pub fn block(b: &Block) -> Res<()> {
    b.iter().try_for_each(stmt)
}
/// All of a value.
fn all(e: &Expr) -> Res<()> {
    if let EK::Stmt(s) = &e.k { stmt(s) } else { part(e) }
}
fn parts(e: &[Expr]) -> Res<()> {
    e.iter().try_for_each(part)
}
fn stmt(s: &Stmt) -> Res<()> {
    match &s.k {
        SK::Var { init, .. } => init.iter().try_for_each(all),
        SK::Take { init, .. } => all(init),
        SK::LetElse { init, other, .. } => {
            all(init)?;
            block(other)
        }
        SK::Assign(l, op, r) => {
            part(l)?;
            // x += e is x + e, too.
            if op.is_none() { all(r) } else { part(r) }
        }
        SK::Expr(e) => all(e),
        SK::If(c, a, b) => {
            part(c)?;
            block(a)?;
            block(b)
        }
        SK::Loop(b) | SK::Block(b) | SK::Unsafe(b) | SK::Atomic(b) => block(b),
        SK::For { lo, hi, body, .. } => {
            part(lo)?;
            part(hi)?;
            block(body)
        }
        SK::While(e, b) | SK::Each { arr: e, body: b, .. } | SK::Chain { over: e, body: b, .. } => {
            part(e)?;
            block(b)
        }
        SK::Match(e, arms, other) => {
            part(e)?;
            arms.iter().try_for_each(|a| block(&a.1))?;
            other.iter().try_for_each(block)
        }
        SK::Break(e) | SK::Return(e) => e.iter().try_for_each(all),
        SK::Continue => Ok(()),
    }
}
/// Something in an expression, or what a statement looks at first.
fn part(e: &Expr) -> Res<()> {
    match &e.k {
        EK::Stmt(s) => {
            stmt(s)?;
            if plain(s) { Ok(()) } else { err(e.line, "a block with statements in it is no part of an expression; take its value with let on the line before") }
        }
        // That is a function of its own.
        EK::Closure(_, b, _) => block(b),
        EK::Int(_) | EK::Bool(_) | EK::Str(_) | EK::Name(_) | EK::SizeOf(_) => Ok(()),
        EK::Un(_, a) | EK::Deref(a) | EK::Unsafe(a) | EK::As(a, _) | EK::Try(a, _) | EK::Field(a, _) | EK::Addr(a) | EK::AddrMut(a) | EK::Ref(a, _) | EK::Mut(a) | EK::New(a) => part(a),
        EK::Bin(_, a, b) | EK::Index(a, b) | EK::Range(a, b) | EK::Let(a, b) => {
            part(a)?;
            part(b)
        }
        EK::Slice(a, b, c) => {
            part(a)?;
            b.iter().chain(c).try_for_each(|e| part(e))
        }
        EK::Call(_, a) | EK::Variant(_, _, a) | EK::List(a) => parts(a),
        EK::CallP(f, a) => {
            part(f)?;
            parts(a)
        }
        EK::Print(b, v) => {
            b.iter().try_for_each(|e| part(e))?;
            v.iter().try_for_each(|e| part(&e.0))
        }
    }
}
