//! Before the walk that says what is dropped where (docs/LANGUAGE.md 13): points for the drops, and names for
//! values on their way that may need one.
use crate::ast::BinOp;
use crate::ir::V;
use crate::moves::{inside_of, local, parts_of};
use crate::sema::{FnCx, LVar, TE, TEK, TS, Ty, subst};
use crate::{Res, err};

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
/// Puts a point wherever a drop may be needed, and names values that may need one; gives how many points there are.
pub(crate) fn prepare(f: &mut FnCx, body: &mut Vec<TS>) -> Res<usize> {
    let mut p = Prepare { f, points: 0, level: 0, temps: vec![] };
    p.closures(|p, b| p.body(b))?;
    p.body(body)?;
    Ok(p.points)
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
