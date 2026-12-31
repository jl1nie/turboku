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
use crate::ast::BinOp;
use crate::ir::V;
use crate::safe::own::{self, Act, Plan};
use crate::safe::trace::{Trace, trace};
use crate::sema::{FnCx, LVar, TE, TEK, TS, Ty, subst};
use crate::{Res, err};
use std::collections::HashMap;

/// Gives the variables that are more than read, and puts the drops into the body.
pub(crate) fn check(f: &mut FnCx, body: &mut Vec<TS>, me: usize) -> Res<Vec<bool>> {
    // Even a function without such a variable may throw one away.
    let owns = f.cx.structs.iter().any(|s| s.own);
    let mut points = 0;
    if owns {
        let mut p = Prepare { f, points: 0, level: 0, temps: vec![] };
        p.closures(|p, b| p.body(b))?;
        p.body(body)?;
        points = p.points
    }
    let mut plan = Plan::default();
    let bodies: Vec<Trace> = std::iter::once(&*body).chain(f.clos.iter().map(|c| &c.body)).map(|b| trace(f, b)).collect();
    let owned = bodies.iter().enumerate().try_for_each(|(n, t)| own::check(f, t, n, &mut plan));
    if std::env::var("KU_TRACE").is_ok_and(|w| w == f.cx.fn_name(me)) { for t in &bodies { for (i, e) in t.evs.iter().enumerate() { eprintln!("{i} {} {:?} -> {:?}", e.line, e.what, e.to) } } }
    if !crate::safe::old() { crate::safe::views::all(f, &bodies, me, &plan) }
    owned?;
    let Plan { acts, whole } = plan;
    // What drops a type would call itself without an end.
    if let Some(v) = acts.values().flatten().find_map(|a| match a { Act::Drop(v) | Act::DropIf(_, v) if f.vars[*v].param && f.vars[*v].level == 0 => Some(*v), _ => None }.filter(|v| matches!(f.res(&f.vars[*v].ty), Ty::Struct(i, _) if f.cx.structs[i].drop == Some(me)))) {
        return err(f.vars[v].line, format!("'{}' has to be taken apart here, as this is what drops it: let {}(...) = {0}", f.vars[v].name, f.cx.show(&f.res(&f.vars[v].ty))));
    }
    if owns && points > 0 && acts.values().any(|a| !a.is_empty()) {
        let mut p = Fill { f, acts, flags: HashMap::new(), level: 0 };
        for n in 0..p.f.clos.len() {
            p.level = n + 1;
            let mut b = std::mem::take(&mut p.f.clos[n].body);
            p.body(&mut b)?;
            p.f.clos[n].body = b
        }
        p.level = 0;
        p.body(body)?
    }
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
/// Whether a `?` in it may leave the function.
fn returns(e: &mut TE) -> bool {
    fn any(b: &mut [TS]) -> bool {
        b.iter_mut().any(|s| {
            matches!(s, TS::Return(_) | TS::Break | TS::Continue) || {
                let (e, b) = inside_of(s);
                e.into_iter().any(returns) || b.into_iter().any(|b| any(b))
            }
        })
    }
    if let TEK::Do(b, _) = &mut e.k
        && any(b)
    {
        return true;
    }
    parts_of(e).into_iter().any(returns)
}
fn local(v: V, ty: &Ty, line: u32) -> TE {
    TE { k: TEK::Local(v), ty: ty.clone(), line }
}
struct Prepare<'a, 'b> {
    f: &'a mut FnCx<'b>,
    points: usize,
    level: usize,
    /// Values that the statement at hand has given a name.
    temps: Vec<V>,
}
impl Prepare<'_, '_> {
    fn closures(&mut self, mut each: impl FnMut(&mut Self, &mut Vec<TS>) -> Res<()>) -> Res<()> {
        for n in 0..self.f.clos.len() {
            self.level = n + 1;
            let mut b = std::mem::take(&mut self.f.clos[n].body);
            each(self, &mut b)?;
            self.f.clos[n].body = b
        }
        self.level = 0;
        Ok(())
    }
    fn is_own(&self, t: &Ty) -> bool {
        self.f.cx.own(&self.f.res(t))
    }
    /// Whether one of these names takes what it stands for out of the rest.
    fn takes(&self, binds: &[(V, usize)]) -> bool {
        binds.iter().any(|b| self.f.takes(b.0))
    }
    fn point(&mut self) -> TS {
        self.points += 1;
        TS::Point(self.points)
    }
    /// A variable for something that may have to be dropped.
    fn name(&mut self, ty: &Ty, line: u32) -> V {
        self.f.vars.push(LVar::new(".d", ty.clone(), line, self.level));
        self.f.vars.len() - 1
    }
    fn body(&mut self, b: &mut Vec<TS>) -> Res<()> {
        for s in std::mem::take(b) {
            self.stmt(s, b)?
        }
        let p = self.point();
        b.push(p);
        Ok(())
    }
    fn stmt(&mut self, s: TS, out: &mut Vec<TS>) -> Res<()> {
        let outer = std::mem::take(&mut self.temps);
        self.piece(s, out)?;
        let mine = std::mem::replace(&mut self.temps, outer);
        if !mine.is_empty() {
            let p = self.point();
            out.extend([p, TS::End(mine)])
        }
        Ok(())
    }
    /// The same without the end of what it needs a name for: that is where the statement around it ends.
    fn piece(&mut self, mut s: TS, out: &mut Vec<TS>) -> Res<()> {
        if let TS::Set(l, e) = &mut s
            && self.is_own(&l.ty)
            && !matches!(l.k, TEK::Local(v) if self.f.vars[v].level == self.level)
        {
            let (ty, line) = (l.ty.clone(), l.line);
            let (l, e) = (std::mem::replace(l, local(0, &ty, line)), std::mem::replace(e, local(0, &ty, line)));
            s = TS::Expr(TE { k: TEK::Replace(Box::new(l), Box::new(e)), ty, line })
        }
        if let TS::If(c, ..) | TS::While(c, _) = &s {
            self.none_left(c)?
        }
        {
            let (e, b) = inside_of(&mut s);
            for e in e {
                self.ex(e, false)?
            }
            for b in b {
                self.body(b)?
            }
        }
        match s {
            TS::Expr(e) if self.is_own(&e.ty) => self.thrown(e, out),
            TS::MatchE(mut e, mut arms, o, full) => {
                let Ty::Enum(id, targs) = self.f.res(&e.ty) else { unreachable!() };
                let all: Vec<Vec<Ty>> = self.f.cx.enums[id].variants.iter().map(|v| v.1.iter().map(|t| subst(t, &targs)).collect()).collect();
                let fresh = !matches!(e.k, TEK::Local(_) | TEK::Global(_) | TEK::Deref(_) | TEK::Index(..) | TEK::Field(..));
                let mut left = false;
                let mut seen = vec![];
                for (tags, binds, b) in &mut arms {
                    seen.extend(tags.iter().map(|t| *t as usize));
                    if self.takes(binds) {
                        // They are dropped where the arm begins, whichever variant it is.
                        let line = self.f.vars[binds[0].0].line;
                        let ty = self.f.res(&e.ty);
                        let at = |t: i64| self.f.cx.layout(&ty, Some(t as usize), line).map(|l| l.0);
                        let first = at(tags[0])?;
                        let named: Vec<u32> = binds.iter().map(|b| first[b.1]).collect();
                        let rest = |t: i64| Ok(at(t)?.into_iter().zip(&all[t as usize]).filter(|(at, t)| self.is_own(t) && !named.contains(at)).map(|(at, t)| (at, t.clone())).collect::<Vec<_>>());
                        let same = rest(tags[0])?;
                        if tags.iter().map(|t| rest(*t)).collect::<Res<Vec<_>>>()?.iter().any(|r| *r != same) {
                            return err(line, "what has an owner and no name here is not the same in all alternatives; write an arm for each");
                        }
                        self.rest(&all[tags[0] as usize], binds, e.line, b)
                    } else {
                        left |= tags.iter().any(|t| all[*t as usize].iter().any(|t| self.is_own(t)))
                    }
                }
                left |= !full && (0..all.len()).any(|n| !seen.contains(&n) && all[n].iter().any(|t| self.is_own(t)));
                if left && fresh {
                    // What no arm takes.
                    let (ty, line) = (e.ty.clone(), e.line);
                    let v = self.name(&ty, line);
                    out.push(TS::Init(local(v, &ty, line), e));
                    e = local(v, &ty, line);
                    self.temps.push(v)
                }
                out.push(TS::MatchE(e, arms, o, full))
            }
            TS::Take(mut e, mut binds) => {
                let Ty::Struct(id, targs) = self.f.res(&e.ty) else { unreachable!() };
                let f: Vec<Ty> = self.f.cx.structs[id].fields.iter().map(|f| subst(&f.1, &targs)).collect();
                let fresh = !matches!(e.k, TEK::Local(_) | TEK::Global(_) | TEK::Deref(_) | TEK::Index(..) | TEK::Field(..));
                let mut b = vec![];
                if self.is_own(&e.ty) && (fresh || self.f.cx.structs[id].own || self.takes(&binds)) {
                    self.rest(&f, &mut binds, e.line, &mut b)
                }
                if fresh && self.is_own(&e.ty) && !matches!(e.k, TEK::Call(..) | TEK::CallP(..) | TEK::Make(..) | TEK::Replace(..)) {
                    let (ty, line) = (e.ty.clone(), e.line);
                    let v = self.name(&ty, line);
                    out.push(TS::Init(local(v, &ty, line), e));
                    e = local(v, &ty, line);
                    self.temps.push(v)
                }
                out.push(TS::Take(e, binds));
                out.append(&mut b)
            }
            s => {
                if matches!(s, TS::Return(_) | TS::Break | TS::Continue | TS::Fail | TS::End(_) | TS::Set(..) | TS::While(..) | TS::Loop(..) | TS::Steps(..) | TS::For(..) | TS::Each(..)) {
                    let p = self.point();
                    out.push(p)
                }
                let turns = matches!(s, TS::While(..) | TS::Loop(..) | TS::Steps(..) | TS::For(..) | TS::Each(..));
                out.push(s);
                if turns {
                    let p = self.point();
                    out.push(p)
                }
            }
        }
        Ok(())
    }
    /// A condition leaves nothing with an owner that has no name.
    fn none_left(&self, e: &TE) -> Res<()> {
        if let TEK::Field(b, _) | TEK::Index(b, ..) = &e.k
            && self.is_own(&b.ty)
            && !self.is_own(&e.ty)
            && !b.place()
        {
            return err(e.line, "the rest of this has an owner and is left without a name; take it with let on the line before");
        }
        match &e.k {
            TEK::Closure(_) => Ok(()),
            TEK::Do(_, x) => self.none_left(x),
            _ => parts_of(&mut e.clone()).into_iter().try_for_each(|x| self.none_left(x)),
        }
    }
    /// Nobody takes this value.
    fn thrown(&mut self, e: TE, out: &mut Vec<TS>) {
        let (ty, line) = (e.ty.clone(), e.line);
        let v = self.name(&ty, line);
        let p = self.point();
        out.extend([TS::Init(local(v, &ty, line), e), p, TS::End(vec![v])])
    }
    /// Names for the parts without one, and their end at the start of `b`.
    fn rest(&mut self, f: &[Ty], binds: &mut Vec<(V, usize)>, line: u32, b: &mut Vec<TS>) {
        let mut more = vec![];
        for (n, t) in f.iter().enumerate() {
            if self.is_own(t) && !binds.iter().any(|b| b.1 == n) {
                let v = self.name(t, line);
                binds.push((v, n));
                more.push(v)
            }
        }
        if !more.is_empty() {
            let p = self.point();
            b.splice(0..0, [p, TS::End(more)]);
        }
    }
    /// `later`: before this value gets where it goes, a `?` may leave the function.
    fn ex(&mut self, e: &mut TE, later: bool) -> Res<()> {
        if let TEK::Do(b, x) = &mut e.k {
            let mut out = vec![];
            for mut s in std::mem::take(b) {
                let part = match &s {
                    TS::Expr(e) => !self.is_own(&e.ty),
                    TS::Init(..) | TS::If(..) => true,
                    TS::Set(l, _) => !self.is_own(&l.ty),
                    _ => false,
                };
                if !part {
                    self.piece(s, &mut out)?
                } else {
                    let (e, b) = inside_of(&mut s);
                    for e in e {
                        self.ex(e, false)?
                    }
                    for b in b {
                        self.body(b)?
                    }
                    out.push(s)
                }
            }
            *b = out;
            return self.ex(x, later);
        }
        if let TEK::Replace(p, v) = &mut e.k
            && returns(p)
            && !matches!(v.k, TEK::Local(_))
            && self.is_own(&v.ty)
        {
            // The value is there before its place is worked out.
            let (ty, line) = (v.ty.clone(), v.line);
            let x = self.name(&ty, line);
            self.temps.push(x);
            self.ex(v, false)?;
            let v = std::mem::replace(&mut **v, local(x, &ty, line));
            self.ex(e, later)?;
            let (all, line) = (e.ty.clone(), e.line);
            let r = std::mem::replace(e, local(x, &ty, line));
            *e = TE { k: TEK::Do(vec![TS::Init(local(x, &ty, line), v)], Box::new(r)), ty: all, line };
            return Ok(());
        }
        if matches!(e.k, TEK::Field(..) | TEK::Index(..)) && !self.is_own(&e.ty) {
            // A part of a value that nobody else has: the rest is dropped.
            let (mut b, mut deep) = (&*e, 0);
            while let TEK::Field(x, _) | TEK::Index(x, _, _) = &b.k {
                b = x;
                deep += 1
            }
            if !matches!(b.k, TEK::Local(_) | TEK::Global(_) | TEK::Deref(_)) && self.is_own(&b.ty) {
                let (ty, line) = (b.ty.clone(), b.line);
                let v = self.name(&ty, line);
                self.temps.push(v);
                let mut b = &mut *e;
                for _ in 0..deep {
                    let (TEK::Field(x, _) | TEK::Index(x, _, _)) = &mut b.k else { unreachable!() };
                    b = x
                }
                let mut b = std::mem::replace(b, local(v, &ty, line));
                self.ex(&mut b, false)?;
                self.ex(e, later)?;
                let (all, line) = (e.ty.clone(), e.line);
                let r = std::mem::replace(e, local(v, &ty, line));
                *e = TE { k: TEK::Do(vec![TS::Init(local(v, &ty, line), b)], Box::new(r)), ty: all, line };
                return Ok(());
            }
        }
        if let TEK::Bin(BinOp::LAnd | BinOp::LOr, a, b) = &mut e.k {
            self.ex(a, later || returns(b))?;
            // What the right side needs a name for ends with it, as it may never be there.
            let outer = std::mem::take(&mut self.temps);
            self.ex(b, later)?;
            let mine = std::mem::replace(&mut self.temps, outer);
            if !mine.is_empty() {
                let (p, line) = (self.point(), b.line);
                let x = self.name(&Ty::Bool, line);
                let e = std::mem::replace(&mut **b, local(x, &Ty::Bool, line));
                let r = std::mem::replace(&mut **b, local(x, &Ty::Bool, line));
                b.k = TEK::Do(vec![TS::Decl(x), TS::Set(local(x, &Ty::Bool, line), e), p, TS::End(mine)], Box::new(r))
            }
            return Ok(());
        }
        let made = matches!(e.k, TEK::Make(..));
        let mut p = parts_of(e);
        let r: Vec<bool> = p.iter_mut().map(|e| returns(e)).collect();
        for (n, e) in p.into_iter().enumerate() {
            self.ex(e, r[n + 1..].contains(&true) || made && later)?
        }
        // One that is made on the spot is there from now on too.
        let new = matches!(e.k, TEK::Make(..)) && matches!(self.f.res(&e.ty), Ty::Struct(i, _) if self.f.cx.structs[i].own);
        if later && (new || self.is_own(&e.ty) && matches!(e.k, TEK::Call(..) | TEK::CallP(..) | TEK::Replace(..))) {
            let (ty, line) = (e.ty.clone(), e.line);
            let v = self.name(&ty, line);
            self.temps.push(v);
            let old = std::mem::replace(e, local(v, &ty, line));
            *e = TE { k: TEK::Do(vec![TS::Init(local(v, &ty, line), old)], Box::new(local(v, &ty, line))), ty, line }
        }
        Ok(())
    }
}
struct Fill<'a, 'b> {
    f: &'a mut FnCx<'b>,
    acts: HashMap<usize, Vec<Act>>,
    flags: HashMap<(usize, V), V>,
    level: usize,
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
            for a in acts {
                match a {
                    Act::Drop(v) => {
                        let x = &self.f.vars[v];
                        let e = local(v, &x.ty, x.line);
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
                    out.push(TS::Expr(TE { k: TEK::Call(f, vec![p]), ty, line }));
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
