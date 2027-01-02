//! After the walk: the drops go into the tree.
use crate::ir::V;
use crate::moves::{inside_of, local, parts_of};
use crate::safe::own::Act;
use crate::sema::{FnCx, LVar, TE, TEK, TS, Ty, subst};
use crate::Res;
use std::collections::{HashMap, HashSet};

/// Writes at each point what the walk says. Gives the variables that say whether something was given away before a loop
/// ended.
pub(crate) fn fill(f: &mut FnCx, body: &mut Vec<TS>, acts: HashMap<usize, Vec<Act>>) -> Res<HashSet<V>> {
    let mut p = Fill { f, acts, flags: HashMap::new(), level: 0, line: 0 };
    for n in 0..p.f.clos.len() {
        p.level = n + 1;
        let mut b = std::mem::take(&mut p.f.clos[n].body);
        p.body(&mut b)?;
        p.f.clos[n].body = b
    }
    p.level = 0;
    p.body(body)?;
    Ok(p.flags.into_values().collect())
}
struct Fill<'a, 'b> {
    f: &'a mut FnCx<'b>,
    acts: HashMap<usize, Vec<Act>>,
    flags: HashMap<(usize, V), V>,
    level: usize,
    /// Of the new value that is why something is dropped; 0 where a variable ends.
    line: u32,
}
impl Fill<'_, '_> {
    fn new(&mut self, ty: Ty, line: u32) -> V {
        self.f.vars.push(LVar::new(".d", ty, line, self.level));
        self.f.vars.len() - 1
    }
    fn body(&mut self, b: &mut Vec<TS>) -> Res<()> {
        let mut old = std::mem::take(b).into_iter().peekable();
        while let Some(mut s) = old.next() {
            let (e, i) = inside_of(&mut s);
            for e in e {
                self.ex(e)?
            }
            for b in i {
                self.body(b)?
            }
            let TS::Point(n) = s else {
                b.push(s);
                continue;
            };
            let acts = self.acts.get(&n).cloned().unwrap_or_default();
            if acts.is_empty() {
                continue;
            }
            // The value is worked out before anything is dropped.
            if let Some(TS::Return(Some(e)) | TS::Set(_, e)) = old.peek_mut() {
                self.ex(e)?;
                if !self.simple(e) {
                    let (ty, line) = (e.ty.clone(), e.line);
                    let v = self.new(ty.clone(), line);
                    let e = std::mem::replace(e, local(v, &ty, line));
                    b.push(TS::Init(local(v, &ty, line), e))
                }
            }
            self.line = if let Some(TS::Set(_, e)) = old.peek() { e.line } else { 0 };
            // Who began later ends first.
            let mut ends = if let Some(TS::End(l)) = old.peek() { l.clone() } else { vec![] };
            for a in acts {
                match a {
                    Act::Drop(v) => {
                        if let Some(n) = ends.iter().position(|x| *x == v) {
                            let l = ends.split_off(n + 1);
                            if !l.is_empty() {
                                b.push(TS::End(l))
                            }
                        }
                        let x = &self.f.vars[v];
                        let e = local(v, &x.ty, if self.line > 0 { self.line } else { x.line });
                        self.drop(e, b)?
                    }
                    Act::Flag(l, v, on) => {
                        let line = self.f.vars[v].line;
                        let x = match self.flags.get(&(l, v)) {
                            Some(x) => *x,
                            None => self.new(Ty::Bool, line),
                        };
                        self.flags.insert((l, v), x);
                        let i = TE { k: TEK::Int(on as i64), ty: Ty::Bool, line };
                        b.push(if on { TS::Set(local(x, &Ty::Bool, line), i) } else { TS::Init(local(x, &Ty::Bool, line), i) })
                    }
                    Act::DropIf(l, v) => {
                        let (ty, line) = (self.f.vars[v].ty.clone(), self.f.vars[v].line);
                        let x = self.flags[&(l, v)];
                        let mut d = vec![];
                        self.drop(local(v, &ty, line), &mut d)?;
                        b.push(TS::If(local(x, &Ty::Bool, line), vec![], d))
                    }
                }
            }
        }
        Ok(())
    }
    /// The same after a drop as before it.
    fn simple(&self, e: &TE) -> bool {
        match &e.k {
            TEK::Int(_) | TEK::Str(_) => true,
            TEK::Local(v) => !self.f.vars[*v].in_memory(),
            TEK::Make(_, a) => a.iter().all(|a| self.simple(a)),
            _ => false,
        }
    }
    fn ex(&mut self, e: &mut TE) -> Res<()> {
        if let TEK::Do(b, _) = &mut e.k {
            self.body(b)?
        }
        parts_of(e).into_iter().try_for_each(|e| self.ex(e))
    }
    /// Drops the value in this place.
    fn drop(&mut self, p: TE, out: &mut Vec<TS>) -> Res<()> {
        let line = p.line;
        let t = self.f.res(&p.ty);
        match &t {
            Ty::Struct(i, a) => {
                let d = &self.f.cx.structs[*i];
                if d.own {
                    let f = d.drop.unwrap();
                    let ty = self.f.cx.sigs[f].ret.clone();
                    out.push(TS::Expr(TE { k: TEK::Call(f, vec![p]), ty, line: self.line }));
                    return Ok(());
                }
                let f: Vec<Ty> = d.fields.iter().map(|f| subst(&f.1, a)).collect();
                for (n, ty) in f.into_iter().enumerate() {
                    if self.f.cx.own(&ty) {
                        self.drop(TE { k: TEK::Field(Box::new(p.clone()), n), ty, line }, out)?
                    }
                }
            }
            Ty::Enum(i, a) => {
                let all: Vec<Vec<Ty>> = self.f.cx.enums[*i].variants.iter().map(|v| v.1.iter().map(|t| subst(t, a)).collect()).collect();
                let mut arms = vec![];
                for (n, f) in all.iter().enumerate() {
                    let (mut binds, mut b) = (vec![], vec![]);
                    for (k, t) in f.iter().enumerate() {
                        if !self.f.cx.own(t) {
                            continue;
                        }
                        let v = self.new(t.clone(), line);
                        binds.push((v, k));
                        self.drop(local(v, t, line), &mut b)?
                    }
                    if !binds.is_empty() {
                        arms.push((vec![n as i64], binds, b))
                    }
                }
                let full = arms.len() == all.len();
                out.push(TS::MatchE(p, arms, vec![], full))
            }
            Ty::Arr(n, e) => {
                let v = self.new(Ty::Ptr(e.clone()), line);
                let mut b = vec![];
                self.drop(TE { k: TEK::Deref(Box::new(local(v, &Ty::Ptr(e.clone()), line))), ty: (**e).clone(), line }, &mut b)?;
                out.push(TS::Each(v, None, p, *n, b))
            }
            _ => unreachable!(),
        }
        Ok(())
    }
}
