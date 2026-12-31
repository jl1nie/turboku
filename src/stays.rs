//! The address of a variable must not outlive it: it is not returned, and not put into a
//! global. Only what can be seen in the function itself is looked at: an address or a slice
//! made here, one that a `let` has kept, and values made of them. What a call gives is not.
use crate::ast::Lend;
use crate::ir::V;
use crate::moves::{inside_of, parts_of};
use crate::sema::{FnCx, TE, TEK, TS, Ty, subst};
use crate::{Res, err};
use std::collections::HashMap;

pub(crate) fn check(f: &mut FnCx, body: &mut [TS]) -> Res<()> {
    let mut s = Stays { f, kept: HashMap::new(), level: 0 };
    s.block(body)?;
    for n in 0..s.f.clos.len() {
        s.level = n + 1;
        let mut b = std::mem::take(&mut s.f.clos[n].body);
        s.block(&mut b)?;
        s.f.clos[n].body = b
    }
    Ok(())
}
struct Stays<'a, 'b> {
    f: &'a mut FnCx<'b>,
    /// Variables that never change and hold the address of another one, which is named.
    kept: HashMap<V, V>,
    level: usize,
}
impl Stays<'_, '_> {
    fn block(&mut self, b: &mut [TS]) -> Res<()> {
        for s in b {
            if let TS::Each(p, _, a, ..) = s
                && let Some(x) = self.place(a)
            {
                self.kept.insert(*p, x);
            }
            if let TS::MatchE(e, arms, ..) = s
                && let Some(x) = self.place(e)
            {
                let lent = arms.iter().flat_map(|a| &a.1).filter(|b| self.f.vars[b.0].lent != Lend::No);
                self.kept.extend(lent.map(|b| (b.0, x)))
            }
            let (e, b) = inside_of(s);
            for e in e {
                self.ex(e)?
            }
            for b in b {
                self.block(b)?
            }
            match s {
                TS::Init(TE { k: TEK::Local(v), .. }, e) if !self.f.vars[*v].is_mutable() || self.f.vars[*v].name.starts_with('.') => {
                    if let Some(x) = self.from(e) {
                        self.kept.insert(*v, x);
                    }
                }
                TS::Return(Some(e)) => {
                    if let Some(v) = self.from(e)
                        && self.f.vars[v].level == self.level
                    {
                        return err(e.line, format!("this has the address of '{}', which is gone after the return", self.f.vars[v].name));
                    }
                }
                TS::Set(l, e) | TS::Init(l, e) if self.global(l) => {
                    if let Some(v) = self.from(e) {
                        return err(e.line, format!("{} would keep the address of '{}', which is gone when the function ends", if Self::in_node(l) { "a node" } else { "a global" }, self.f.vars[v].name));
                    }
                }
                _ => (),
            }
        }
        Ok(())
    }
    fn ex(&mut self, e: &mut TE) -> Res<()> {
        if let TEK::Do(b, _) = &mut e.k {
            self.block(b)?
        }
        parts_of(e).into_iter().try_for_each(|e| self.ex(e))
    }
    fn global(&self, e: &TE) -> bool {
        match &e.k {
            TEK::Global(_) => true,
            // A node stays when the function ends.
            TEK::Deref(b) => matches!(self.f.res(&b.ty), Ty::Ref(_)),
            TEK::Field(b, _) | TEK::Index(b, _, true) => self.global(b),
            _ => false,
        }
    }
    fn in_node(e: &TE) -> bool {
        match &e.k {
            TEK::Deref(_) => true,
            TEK::Field(b, _) | TEK::Index(b, _, true) => Self::in_node(b),
            _ => false,
        }
    }
    /// The variable that this place is in, if it is in the frame of a function, by itself or
    /// by a pointer that leads there.
    fn place(&self, e: &TE) -> Option<V> {
        match &e.k {
            TEK::Local(v) => Some(*v),
            TEK::Field(b, _) | TEK::Index(b, _, true) => self.place(b),
            TEK::Index(b, _, false) | TEK::Deref(b) => self.from(b),
            _ => None,
        }
    }
    fn points(&self, t: &Ty) -> bool {
        match t {
            Ty::Ptr(_) | Ty::Slice(..) => true,
            Ty::Struct(i, a) => self.f.cx.structs[*i].fields.iter().any(|f| self.points(&subst(&f.1, a))),
            Ty::Enum(i, a) => self.f.cx.enums[*i].variants.iter().any(|v| v.1.iter().any(|f| self.points(&subst(f, a)))),
            Ty::Arr(_, t) | Ty::List(_, t) => self.points(t),
            _ => false,
        }
    }
    /// The variable whose address is in this value.
    fn from(&self, e: &TE) -> Option<V> {
        if !self.points(&self.f.res(&e.ty)) {
            return None;
        }
        match &e.k {
            TEK::Addr(a, _) => self.place(a),
            TEK::Local(v) => self.kept.get(v).copied(),
            TEK::Field(a, _) | TEK::Half(a, _) | TEK::Cast(a) | TEK::Plain(a) | TEK::Do(_, a) | TEK::Slice(a, _) => self.from(a),
            TEK::Bin(_, a, b) => self.from(a).or_else(|| self.from(b)),
            TEK::Make(_, a) => a.iter().find_map(|a| self.from(a)),
            TEK::Call(f, a) if self.f.cx.is_format(*f) => a.iter().find_map(|a| self.from(a)),
            _ => None,
        }
    }
}
