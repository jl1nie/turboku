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
use crate::ast::{BinOp, Lend};
use crate::ir::V;
use crate::sema::{FnCx, LVar, TE, TEK, TS, Ty, subst};
use crate::{Res, err};
use std::collections::HashMap;

#[derive(Clone, Copy, Default, PartialEq, Debug)]
struct Bits {
    gone: bool,
    held: bool,
}
const GONE: Bits = Bits { gone: true, held: false };
#[derive(Clone)]
struct St {
    v: Vec<Bits>,
    /// Nothing gets here.
    dead: bool,
}
struct Turn {
    /// Variables that live outside, and what holds before the first turn.
    live: Vec<V>,
    start: St,
    /// Where it is left, by point.
    exits: Vec<(usize, St)>,
    back: Vec<St>,
}
/// A variable in an expression: taken or only looked at.
struct Use {
    v: V,
    taken: bool,
    line: u32,
}
#[derive(Clone, Copy, PartialEq, Debug)]
enum Act {
    Drop(V),
    /// The variable was given away before a break, here if true: for the loop at a point.
    Flag(usize, V, bool),
    /// Only when the loop has ended by itself.
    DropIf(usize, V),
}
struct Ck<'a, 'b> {
    f: &'a FnCx<'b>,
    own: Vec<bool>,
    /// Those that are gone once their value was put somewhere: the ones with an owner, and those with a name
    /// that a slice to write through is in. Of these nothing has to be dropped.
    moves: Vec<bool>,
    /// These may be without a value too.
    track: Vec<bool>,
    st: St,
    /// Line of the last move; 0 when there was no value yet.
    at: Vec<u32>,
    live: Vec<V>,
    turns: Vec<Turn>,
    /// Of the conditions at hand: the variables that were there before, and where it does not hold.
    tests: Vec<(Vec<V>, Vec<(usize, St)>)>,
    /// Arrays that a `for` is going over.
    locked: Vec<V>,
    /// Closures of the statement at hand, and the turns that stand for a closure's calls.
    later: Vec<usize>,
    inside: Vec<usize>,
    /// Variables whose value the expression at hand has given away but not yet handed over:
    /// a `?` further on drops them. Those of an expression around it may not be used in it.
    flight: Vec<V>,
    /// Those whose address waits for a call, and those of the expressions around this statement.
    lends: Vec<(V, u32)>,
    lending: Vec<(V, u32)>,
    pending: Vec<V>,
    /// The point before the statement at hand, and what is done at each.
    point: usize,
    acts: HashMap<usize, Vec<Act>>,
    after: Vec<Act>,
    /// Variables whose value goes somewhere as a whole, or that may change: the rest are only read.
    whole: Vec<bool>,
}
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
    let own: Vec<bool> = f.vars.iter().map(|v| f.cx.own(&f.res(&v.ty))).collect();
    let moves: Vec<bool> = f.vars.iter().zip(&own).map(|(v, o)| *o || !v.name.starts_with('.') && f.cx.solo(&f.res(&v.ty))).collect();
    let track = f.vars.iter().zip(&moves).map(|(v, o)| *o || !v.name.starts_with('.') && !f.cx.has_array(&f.res(&v.ty))).collect();
    let n = own.len();
    let mut c = Ck {
        f, own, moves, track, st: St { v: vec![Bits::default(); n], dead: false }, at: vec![0; n], live: vec![], turns: vec![], tests: vec![], locked: vec![], later: vec![], inside: vec![],
        flight: vec![], pending: vec![], lends: vec![], lending: vec![], point: 0, acts: HashMap::new(), after: vec![], whole: vec![false; n],
    };
    for (v, x) in c.f.vars.iter().enumerate().filter(|(_, x)| x.param && x.level == 0) {
        if c.moves[v] {
            debug_assert!(x.lent == Lend::No);
            c.live.push(v);
            c.st.v[v].held = c.own[v]
        }
    }
    c.block(body)?;
    let end = c.point;
    c.leave(&[], end);
    let (acts, whole) = (c.acts, c.whole);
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
            matches!(s, TS::Return(_)) || {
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
/// The variable that this place is a part of.
fn root(e: &TE) -> Option<V> {
    match &e.k {
        TEK::Local(v) => Some(*v),
        TEK::Field(b, _) | TEK::Index(b, _, true) => root(b),
        _ => None,
    }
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
        binds.iter().any(|b| self.f.cx.moves(&self.f.res(&self.f.vars[b.0].ty)))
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
    fn stmt(&mut self, mut s: TS, out: &mut Vec<TS>) -> Res<()> {
        let outer = std::mem::take(&mut self.temps);
        if let TS::Set(l, e) = &mut s
            && self.is_own(&l.ty)
            && !matches!(l.k, TEK::Local(v) if self.f.vars[v].level == self.level)
        {
            let (ty, line) = (l.ty.clone(), l.line);
            let (l, e) = (std::mem::replace(l, local(0, &ty, line)), std::mem::replace(e, local(0, &ty, line)));
            s = TS::Expr(TE { k: TEK::Replace(Box::new(l), Box::new(e)), ty, line })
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
        let mine = std::mem::replace(&mut self.temps, outer);
        if !mine.is_empty() {
            let p = self.point();
            out.extend([p, TS::End(mine)])
        }
        Ok(())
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
                    let outer = std::mem::take(&mut self.temps);
                    self.stmt(s, &mut out)?;
                    self.temps = outer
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
impl Ck<'_, '_> {
    /// Something may change in this place or keep its address.
    fn touch(&mut self, e: &TE) {
        match &e.k {
            TEK::Local(v) => {
                self.whole[*v] = true;
                // If there was nothing in it, there may be something now.
                self.st.v[*v].held |= self.own[*v] && !self.st.v[*v].gone
            }
            TEK::Field(b, _) | TEK::Index(b, _, true) => self.touch(b),
            _ => (),
        }
    }
    /// The variable with an owner in it that this is a part of.
    fn owner(&self, e: &TE) -> Option<V> {
        match &e.k {
            TEK::Local(v) => self.own[*v].then_some(*v),
            TEK::Field(b, _) | TEK::Index(b, _, true) => self.owner(b),
            _ => None,
        }
    }
    fn is_own(&self, t: &Ty) -> bool {
        self.f.cx.own(&self.f.res(t))
    }
    fn is_solo(&self, t: &Ty) -> bool {
        self.f.cx.solo(&self.f.res(t))
    }
    /// Whether this variable is gone once its value, seen as one of type `t`, is put somewhere.
    fn goes(&self, v: V, t: &Ty) -> bool {
        self.own[v] || self.moves[v] && self.is_solo(t)
    }
    /// A part of a value that has no name.
    fn is_loose(&self, e: &TE) -> bool {
        match &e.k {
            TEK::Local(v) => self.name(*v).starts_with('.'),
            TEK::Field(b, _) | TEK::Index(b, _, true) => self.is_loose(b),
            TEK::Global(_) | TEK::Deref(_) | TEK::Index(..) => false,
            _ => true,
        }
    }
    /// A value that is only looked at.
    fn look(&mut self, e: &TE, maybe: bool, u: &mut Vec<Use>) -> Res<()> {
        self.ex(e, !self.is_solo(&e.ty), maybe, u)
    }
    fn ty(&self, t: &Ty) -> String {
        self.f.cx.show(&self.f.res(t))
    }
    fn name(&self, v: V) -> &str {
        &self.f.vars[v].name
    }
    fn dead(&self) -> St {
        St { v: vec![Bits::default(); self.own.len()], dead: true }
    }
    /// What holds where these ways meet, each with the point at its end. A value that only some
    /// of them have given away is dropped by the others.
    fn merge(&mut self, ways: Vec<(usize, St)>) -> St {
        let mut all = self.dead();
        for (_, s) in ways.iter().filter(|w| !w.1.dead) {
            all.dead = false;
            for (a, b) in all.v.iter_mut().zip(&s.v) {
                a.gone |= b.gone;
                a.held |= b.held
            }
        }
        for (v, a) in all.v.iter_mut().enumerate().filter(|(_, a)| a.gone && a.held) {
            for (p, s) in ways.iter().filter(|w| !w.1.dead && w.1.v[v].held) {
                let _ = s;
                self.acts.entry(*p).or_default().push(Act::Drop(v))
            }
            a.held = false
        }
        all
    }
    /// A block, and where it ends.
    fn way(&mut self, b: &[TS], start: &St, live: &[V], all: &mut Vec<V>, ways: &mut Vec<(usize, St)>) -> Res<()> {
        self.st = start.clone();
        self.live = live.to_vec();
        self.block(b)?;
        self.met(all, ways);
        Ok(())
    }
    fn met(&mut self, all: &mut Vec<V>, ways: &mut Vec<(usize, St)>) {
        for v in &self.live {
            if !all.contains(v) {
                all.push(*v)
            }
        }
        ways.push((self.point, self.st.clone()))
    }
    /// Collect the uses of variables; `take` when the value itself is wanted.
    fn ex(&mut self, e: &TE, take: bool, maybe: bool, u: &mut Vec<Use>) -> Res<()> {
        let (n, m) = (self.flight.len(), self.lends.len());
        self.uses(e, take, maybe, u)?;
        // What was on its way into a call is in it now; the parts of a value go on with it.
        if !matches!(e.k, TEK::Make(..) | TEK::Do(..)) {
            self.flight.truncate(n);
            self.lends.truncate(m)
        }
        if let TEK::Local(v) = e.k
            && take
            && self.goes(v, &e.ty)
        {
            self.flight.push(v)
        }
        Ok(())
    }
    fn uses(&mut self, e: &TE, take: bool, maybe: bool, u: &mut Vec<Use>) -> Res<()> {
        let no = |s: &Self, from: String| {
            let own = s.is_own(&e.ty);
            // What has no name and no place of its own is nobody else's.
            if take && (own || s.is_solo(&e.ty) && !s.is_loose(e)) {
                let t = s.ty(&e.ty);
                if !own && matches!(s.f.res(&e.ty), Ty::Slice(..)) {
                    let from = from.split("; ").next().unwrap();
                    return err(e.line, format!("a {t} cannot be moved out of {from}; lend it with [..], or use replace"));
                }
                return err(e.line, format!("a {t} cannot be moved out of {from}"));
            }
            Ok(())
        };
        match &e.k {
            TEK::Int(_) | TEK::Str(_) | TEK::Func(_) | TEK::At(_) | TEK::Is(..) | TEK::Empty => (),
            TEK::Do(b, x) => {
                self.first(b, maybe, u)?;
                self.ex(x, take, maybe, u)?
            }
            TEK::Slice(a, b) => {
                self.ex(a, true, maybe, u)?;
                self.ex(b, true, maybe, u)?
            }
            TEK::Half(a, _) => self.ex(a, false, maybe, u)?,
            TEK::Panic(a) | TEK::Show(a, ..) => self.look(a, maybe, u)?,
            TEK::Plain(a) => self.ex(a, true, maybe, u)?,
            TEK::Closure(n) => {
                // It may run any number of times while the call lasts.
                for (v, line) in &self.f.clos[*n].caught {
                    if self.track[*v] && !u.iter().any(|u| u.v == *v && !u.taken) {
                        u.push(Use { v: *v, taken: false, line: *line })
                    }
                }
                self.later.push(*n)
            }
            TEK::Local(v) => {
                self.whole[*v] |= take;
                let take = take && self.goes(*v, &e.ty);
                if take && maybe {
                    return err(e.line, format!("'{}' is given away behind && or ||, which may not happen; use an if of its own", self.name(*v)));
                }
                if self.track[*v] {
                    u.push(Use { v: *v, taken: take, line: e.line })
                }
            }
            TEK::Global(g) => no(self, format!("the global '{}'; use replace({0}, new value)", self.f.cx.globals[*g].0))?,
            TEK::Deref(p) => {
                self.ex(p, true, maybe, u)?;
                no(self, match p.k {
                    TEK::Local(v) if self.f.vars[v].lent != Lend::No => format!("'{}', which is only lent here; {} or use replace", self.name(v), if self.f.vars[v].param { "take the parameter by value" } else { "write it without & in the pattern" }),
                    _ => "what a pointer points to; use replace(place, new value)".into(),
                })?
            }
            TEK::Index(b, i, place) => {
                if *place { self.ex(b, false, maybe, u)? } else { self.look(b, maybe, u)? }
                self.ex(i, true, maybe, u)?;
                no(self, "an array; use replace(element, new value)".into())?
            }
            TEK::Field(b, _) => {
                self.ex(b, false, maybe, u)?;
                no(self, format!("a field; take the whole apart: let {}(...) = value", self.ty(&b.ty).split('<').next().unwrap()))?
            }
            TEK::Bin(op, a, b) => {
                self.look(a, maybe, u)?;
                self.look(b, maybe || matches!(op, BinOp::LAnd | BinOp::LOr), u)?
            }
            TEK::Un(_, a) | TEK::Cast(a) | TEK::Check(a, ..) => self.look(a, maybe, u)?,
            TEK::Call(..) | TEK::CallP(..) => {
                let (args, ty) = match &e.k {
                    TEK::Call(f, args) => (args, self.f.cx.sigs[*f].clone()),
                    TEK::CallP(f, args) => match self.f.res(&f.ty) {
                        Ty::Clo(t) => (args, t),
                        Ty::Fn(t) => {
                            self.ex(f, true, maybe, u)?;
                            (args, t)
                        }
                        _ => unreachable!(),
                    },
                    _ => unreachable!(),
                };
                for (a, lent) in args.iter().zip(&ty.lent) {
                    match &a.k {
                        TEK::Addr(x, _) if *lent != Lend::No => {
                            if *lent == Lend::Write {
                                self.touch(x)
                            }
                            self.ex(x, false, maybe, u)?;
                            self.lends.extend(self.owner(x).map(|v| (v, a.line)))
                        }
                        // A slice to write through is only lent to the call.
                        _ if a.place() && matches!(self.f.res(&a.ty), Ty::Slice(_, true)) => {
                            self.ex(a, false, maybe, u)?;
                            if let TEK::Local(v) = a.k && self.moves[v] {
                                self.lends.push((v, a.line))
                            }
                        }
                        _ => self.ex(a, true, maybe, u)?,
                    }
                }
            }
            TEK::Addr(a, _) => {
                if self.is_own(&a.ty) {
                    let t = self.ty(&a.ty);
                    return err(e.line, format!("the address of a {t} cannot be kept; it can only be lent to a parameter of type &{t}"));
                }
                self.touch(a);
                // Behind a pointer nobody knows who gives it a value.
                if !maybe && let Some(v) = root(a) {
                    self.st.v[v].gone &= self.own[v]
                }
                self.ex(a, false, maybe, u)?
            }
            TEK::Make(_, args) => {
                for a in args {
                    self.ex(a, true, maybe, u)?
                }
            }
            TEK::Replace(p, v) => {
                // The value comes first, and then its place.
                self.ex(v, true, maybe, u)?;
                self.touch(p);
                self.ex(p, false, maybe, u)?
            }
        }
        Ok(())
    }
    /// Statements the compiler put before a value; their variables are its own.
    fn first(&mut self, b: &[TS], maybe: bool, u: &mut Vec<Use>) -> Res<()> {
        let (n, m) = (self.flight.len(), self.lends.len());
        // Those of an if or a match that is a value were written by somebody: whole statements.
        let written = b.iter().any(|s| matches!(s, TS::Decl(_)));
        let before = (maybe && written).then(|| self.st.v.clone());
        for s in b {
            self.flight.truncate(n);
            self.lends.truncate(m);
            match s {
                _ if written && !matches!(s, TS::Point(_)) => self.whole(s, u)?,
                TS::Init(l, _) if maybe && self.is_own(&l.ty) => return err(l.line, format!("a {} behind && or || may never be there; use an if of its own", self.ty(&l.ty))),
                TS::Init(l, e) if !self.is_own(&l.ty) => self.ex(e, !self.is_look(l, e), maybe, u)?,
                TS::Expr(e) => self.ex(e, true, maybe, u)?,
                TS::Set(l, e) if !self.is_own(&l.ty) => {
                    self.touch(l);
                    self.ex(e, true, maybe, u)?;
                    match l.k {
                        TEK::Local(v) => self.st.v[v].gone &= maybe,
                        _ => self.ex(l, false, maybe, u)?,
                    }
                }
                TS::If(c, t, e) => {
                    self.ex(c, true, maybe, u)?;
                    self.first(t, true, u)?;
                    self.first(e, true, u)?
                }
                TS::Point(_) => self.stmt(s)?,
                // A chain or a ?: whole statements.
                s => self.whole(s, u)?,
            }
        }
        self.flight.truncate(n);
        self.lends.truncate(m);
        if let Some(b) = before
            && let Some(v) = (0..b.len()).find(|v| self.moves[*v] && !b[*v].gone && self.st.v[*v].gone)
        {
            return err(self.at[v], format!("'{}' is given away behind && or ||, which may not happen; use an if of its own", self.name(v)));
        }
        Ok(())
    }
    /// A whole statement in an expression. What is on its way there is still where it was.
    fn whole(&mut self, s: &TS, u: &mut Vec<Use>) -> Res<()> {
        let (kept, so_far): (Vec<Use>, Vec<Use>) = std::mem::take(u).into_iter().partition(|x| x.taken && self.flight.contains(&x.v));
        self.happen(&so_far)?;
        let (n, flight) = (self.pending.len(), std::mem::take(&mut self.flight));
        let (m, lends) = (self.lending.len(), std::mem::take(&mut self.lends));
        self.pending.extend(&flight);
        self.lending.extend(&lends);
        self.stmt(s)?;
        self.flight = flight;
        self.pending.truncate(n);
        self.lending.truncate(m);
        *u = kept;
        // What is lent stays so until the call.
        u.extend(lends.iter().map(|v| Use { v: v.0, taken: false, line: v.1 }));
        self.lends = lends;
        Ok(())
    }
    /// The uses of one statement happen. A variable that is given away may not be
    /// mentioned a second time, so the order inside an expression never matters.
    fn happen(&mut self, u: &[Use]) -> Res<()> {
        for x in u {
            if self.pending.contains(&x.v) || x.taken && self.lending.iter().any(|l| l.0 == x.v) || x.taken && u.iter().filter(|y| y.v == x.v).count() > 1 {
                return err(x.line, format!("'{}' is given away and used in the same expression", self.name(x.v)));
            }
            if self.st.v[x.v].gone {
                let n = self.name(x.v);
                return err(x.line, match self.at[x.v] {
                    0 => format!("'{n}' may have no value yet"),
                    l => format!("'{n}' was given away on line {l}"),
                });
            }
        }
        for x in u.iter().filter(|x| x.taken) {
            self.give(x.v, x.line)?
        }
        for n in std::mem::take(&mut self.later) {
            // A return in it does not leave the function.
            let k = &self.f.clos[n];
            let (flight, point) = (std::mem::take(&mut self.flight), self.point);
            self.turns(None, true, &k.body, Some(&k.params))?;
            (self.flight, self.point) = (flight, point)
        }
        Ok(())
    }
    fn give(&mut self, v: V, line: u32) -> Res<()> {
        if self.locked.contains(&v) {
            return err(line, format!("'{}' cannot be given away while 'for' goes over it", self.name(v)));
        }
        self.st.v[v] = GONE;
        self.at[v] = line;
        Ok(())
    }
    fn value(&mut self, e: &TE) -> Res<()> {
        self.valued(e, true)
    }
    /// The same for the value of a variable: one without a name is only another way to look at a slice.
    fn first_value(&mut self, l: &TE, e: &TE) -> Res<()> {
        self.valued(e, !self.is_look(l, e))
    }
    fn is_look(&self, l: &TE, e: &TE) -> bool {
        e.place() && matches!(l.k, TEK::Local(v) if self.name(v).starts_with('.') && self.name(v) != ".m") && self.is_solo(&e.ty)
    }
    fn valued(&mut self, e: &TE, take: bool) -> Res<()> {
        let (mut u, n) = (Vec::new(), self.flight.len());
        self.ex(e, take, false, &mut u)?;
        self.happen(&u)?;
        self.flight.truncate(n);
        Ok(())
    }
    /// A value like None: of an own type, with nothing in it.
    fn empty(&self, e: &TE) -> bool {
        matches!(&e.k, TEK::Make(Some(_), a) if a.iter().all(|a| !self.is_own(&a.ty) || self.empty(a)))
    }
    fn set(&mut self, v: V, e: &TE) {
        self.st.v[v] = Bits { gone: false, held: self.own[v] && !self.empty(e) }
    }
    /// The variables that are not among these end at a point; the last ones first.
    fn leave(&mut self, stay: &[V], point: usize) {
        let mut a = vec![];
        for v in self.live.iter().rev().filter(|v| !stay.contains(v)) {
            if self.st.v[*v].held {
                self.st.v[*v] = GONE;
                if !self.st.dead {
                    a.push(Act::Drop(*v))
                }
            }
        }
        self.acts.insert(point, a);
    }
    fn block(&mut self, b: &[TS]) -> Res<()> {
        for s in b {
            self.stmt(s)?
        }
        Ok(())
    }
    /// The end of a turn: what the next one has not at its start is dropped.
    fn again(&mut self, point: usize) {
        let t = self.turns.last().unwrap();
        let mut a = vec![];
        for (v, b) in self.st.v.iter_mut().enumerate() {
            if t.start.v[v].gone && b.held && t.live.contains(&v) {
                *b = GONE;
                if !self.st.dead {
                    a.push(Act::Drop(v))
                }
            }
        }
        self.acts.entry(point).or_default().extend(a);
        let s = self.st.clone();
        self.turns.last_mut().unwrap().back.push(s)
    }
    /// `cond` is checked before each turn; `zero` when there may be no turn at all.
    /// With `params` the body is a closure, and each turn a call of it.
    fn turns(&mut self, cond: Option<&TE>, zero: bool, body: &[TS], params: Option<&[V]>) -> Res<()> {
        let before = self.point;
        let start = self.st.clone();
        let live = self.live.clone();
        let mut head = start.clone();
        for again in [true, false] {
            self.st = head.clone();
            self.live = live.clone();
            if let Some(c) = cond {
                self.value(c)?
            }
            let mut out = if zero { self.st.clone() } else { self.dead() };
            if params.is_some() {
                self.inside.push(self.turns.len())
            }
            self.turns.push(Turn { live: live.clone(), start: head.clone(), exits: vec![], back: vec![] });
            for &p in params.unwrap_or_default() {
                self.st.v[p] = Bits { gone: false, held: self.own[p] };
                if self.moves[p] {
                    self.live.push(p)
                }
            }
            self.block(body)?;
            let end = self.point;
            self.leave(&live, end);
            self.again(end);
            if params.is_some() {
                self.inside.pop();
            }
            let t = self.turns.pop().unwrap();
            let mut back = self.dead();
            for s in t.back.iter().filter(|s| !s.dead) {
                back.dead = false;
                for (a, b) in back.v.iter_mut().zip(&s.v) {
                    a.gone |= b.gone;
                    a.held |= b.held
                }
            }
            for &v in &live {
                if back.v[v].gone && !start.v[v].gone {
                    let why = if params.is_some() { "a closure, which may be called again" } else { "the loop, so the next turn would not have it" };
                    return err(self.at[v], format!("'{}' is given away inside {why}", self.name(v)));
                }
            }
            if zero && !back.dead {
                for &v in &live {
                    out.v[v].held |= back.v[v].held
                }
            }
            let mut acts = vec![];
            let mut ways = t.exits;
            if !out.dead {
                for v in 0..out.v.len() {
                    if !out.v[v].held {
                        continue;
                    }
                    let away: Vec<usize> = ways.iter().filter(|w| !w.1.dead && w.1.v[v].gone).map(|w| w.0).collect();
                    let inner = !live.contains(&v);
                    if inner || !away.is_empty() {
                        out.v[v] = GONE;
                        if ways.iter().all(|w| w.1.dead) {
                            acts.push(Act::Drop(v));
                            continue;
                        }
                        self.acts.entry(before).or_default().push(Act::Flag(before, v, false));
                        for p in ways.iter().filter(|w| !w.1.dead).map(|w| w.0) {
                            self.acts.entry(p).or_default().push(Act::Flag(before, v, true))
                        }
                        acts.push(Act::DropIf(before, v))
                    }
                }
                ways.push((before, out))
            }
            self.after = acts;
            self.st = self.merge(ways);
            self.live = live.clone();
            // A value that a turn leaves behind is there for the next.
            for &v in &live {
                head.v[v].held |= !back.dead && back.v[v].held
            }
            if !again || head.v == start.v {
                break;
            }
            // What the first time has found out is found again, but what was there before it stays.
            self.after.clear();
            if let Some(a) = self.acts.get_mut(&before) {
                a.retain(|a| !matches!(a, Act::Flag(..)))
            }
        }
        Ok(())
    }
    /// The parts of a taken value: which of `f` get a name, the variable it came from, if any.
    fn parts(&mut self, f: &[Ty], binds: &[(V, usize)], from: Option<V>, whole: bool, e: &TE) -> Res<()> {
        let owns = f.iter().any(|t| self.is_own(t));
        let takes = whole || binds.iter().any(|b| self.f.cx.moves(&self.f.res(&self.f.vars[b.0].ty)));
        if takes {
            if let Some(v) = from {
                self.give(v, e.line)?
            } else if !matches!(e.k, TEK::Call(..) | TEK::CallP(..) | TEK::Make(..) | TEK::Replace(..) | TEK::Do(..)) {
                // Reports where it cannot be moved from.
                self.value(e)?
            }
        } else if let Some(v) = from
            && !owns
        {
            // This variant holds nothing to look after.
            self.st.v[v].held = false
        }
        for (v, _) in binds {
            if self.moves[*v] {
                self.live.push(*v);
                self.st.v[*v] = Bits { gone: false, held: self.own[*v] }
            }
        }
        Ok(())
    }
    /// The variable a matched value is in; anything else is evaluated here.
    fn source(&mut self, e: &TE) -> Res<Option<V>> {
        let (mut u, n) = (Vec::new(), self.flight.len());
        self.ex(e, !matches!(e.k, TEK::Local(_) | TEK::Global(_) | TEK::Deref(_) | TEK::Index(..) | TEK::Field(..)), false, &mut u)?;
        self.happen(&u)?;
        self.flight.truncate(n);
        Ok(match e.k {
            TEK::Local(v) => Some(v),
            _ => None,
        })
    }
    fn stmt(&mut self, s: &TS) -> Res<()> {
        let point = self.point;
        // What the loop before it leaves to be done.
        if let TS::Point(n) = s {
            self.point = *n;
            let a = std::mem::take(&mut self.after);
            self.acts.insert(*n, a);
            return Ok(());
        }
        match s {
            TS::Never => self.st = self.dead(),
            TS::Decl(v) => {
                if self.track[*v] {
                    // One with an array in it begins with zeros.
                    let zeros = !self.own[*v] && self.f.cx.has_array(&self.f.res(&self.f.vars[*v].ty));
                    self.st.v[*v] = Bits { gone: !zeros, held: false };
                    self.at[*v] = 0
                }
                if self.moves[*v] {
                    self.live.push(*v)
                }
            }
            TS::Init(l, e) => {
                self.first_value(l, e)?;
                if let TEK::Local(v) = l.k
                    && self.moves[v]
                {
                    self.live.push(v);
                    self.set(v, e)
                }
            }
            TS::Set(l, e) => {
                self.touch(l);
                if let TEK::Local(v) = l.k {
                    self.value(e)?;
                    if self.pending.contains(&v) {
                        return err(l.line, format!("'{}' is given away and used in the same expression", self.name(v)));
                    }
                    if self.own[v] {
                        if self.st.v[v].held && !self.st.dead {
                            self.acts.insert(point, vec![Act::Drop(v)]);
                        }
                        self.set(v, e)
                    } else if self.track[v] {
                        self.st.v[v].gone = false
                    }
                    return Ok(());
                }
                let mut u = Vec::new();
                self.ex(e, true, false, &mut u)?;
                self.ex(l, false, false, &mut u)?;
                self.happen(&u)?;
                self.flight.clear()
            }
            TS::Update(l, e) => {
                self.touch(l);
                self.value(e)?
            }
            TS::Expr(e) => {
                self.value(e)?;
                if let TEK::Panic(_) = e.k {
                    self.st = self.dead()
                }
            }
            TS::If(c, t, e) => {
                self.tests.push((self.live.clone(), vec![]));
                self.value(c)?;
                let (before, fails) = self.tests.pop().unwrap();
                let (start, live, mut all, mut ways) = (self.st.clone(), self.live.clone(), vec![], vec![]);
                // What the condition has taken is there only when it holds.
                let (other, there) = if fails.is_empty() { (start.clone(), live.clone()) } else { (self.merge(fails), before) };
                self.way(t, &start, &live, &mut all, &mut ways)?;
                self.way(e, &other, &there, &mut all, &mut ways)?;
                self.st = self.merge(ways);
                self.live = all
            }
            TS::While(c, b) => self.turns(Some(c), true, b, None)?,
            TS::Loop(b, _) => self.turns(None, false, b, None)?,
            TS::Steps(c, _, body, _) => self.turns(c.as_ref(), c.is_some(), body, None)?,
            TS::For(_, a, b, body) => {
                self.value(a)?;
                self.value(b)?;
                self.point = point;
                self.turns(None, true, body, None)?
            }
            TS::Each(_, v, a, _, body) => {
                if v.is_some() && match &self.f.res(&a.ty) { Ty::Arr(_, t) | Ty::Slice(t, _) => self.is_own(t) || self.is_solo(t), _ => false } {
                    return err(a.line, "these elements cannot be copied; write 'for x in &...'");
                }
                let mut u = Vec::new();
                self.ex(a, false, false, &mut u)?;
                self.happen(&u)?;
                let n = self.locked.len();
                self.locked.extend(u.iter().map(|u| u.v));
                self.point = point;
                self.turns(None, true, body, None)?;
                self.locked.truncate(n)
            }
            TS::Match(e, arms, o, full) => {
                self.value(e)?;
                let (start, live, mut all, mut ways) = (self.st.clone(), self.live.clone(), vec![], vec![]);
                for (_, b) in arms {
                    self.way(b, &start, &live, &mut all, &mut ways)?
                }
                if !full {
                    self.way(o, &start, &live, &mut all, &mut ways)?
                }
                self.st = self.merge(ways);
                self.live = all
            }
            TS::MatchE(e, arms, o, full) => {
                if arms.iter().any(|a| a.1.iter().any(|b| self.f.vars[b.0].lent == Lend::Write)) {
                    self.touch(e)
                }
                let from = self.source(e)?.filter(|v| self.moves[*v]);
                let Ty::Enum(id, targs) = self.f.res(&e.ty) else { unreachable!() };
                let all: Vec<Vec<Ty>> = self.f.cx.enums[id].variants.iter().map(|v| v.1.iter().map(|t| subst(t, &targs)).collect()).collect();
                let (start, live, mut names, mut ways) = (self.st.clone(), self.live.clone(), vec![], vec![]);
                let mut rest: Vec<usize> = (0..all.len()).collect();
                for (tags, binds, b) in arms {
                    self.st = start.clone();
                    self.live = live.clone();
                    rest.retain(|r| !tags.contains(&(*r as i64)));
                    // Alternatives name nothing; together they hold what any of them holds.
                    let f: Vec<Ty> = tags.iter().flat_map(|t| all[*t as usize].clone()).collect();
                    self.parts(&f, binds, from, false, e)?;
                    self.block(b)?;
                    self.met(&mut names, &mut ways)
                }
                if !full {
                    self.st = start;
                    self.live = live;
                    let f: Vec<Ty> = rest.iter().flat_map(|t| all[*t].clone()).collect();
                    self.parts(&f, &[], from, false, e)?;
                    self.block(o)?;
                    self.met(&mut names, &mut ways)
                }
                self.st = self.merge(ways);
                self.live = names
            }
            TS::Take(e, binds) => {
                let from = self.source(e)?.filter(|v| self.moves[*v]);
                let Ty::Struct(id, targs) = self.f.res(&e.ty) else { unreachable!() };
                let d = &self.f.cx.structs[id];
                let f: Vec<Ty> = d.fields.iter().map(|f| subst(&f.1, &targs)).collect();
                let whole = d.own;
                self.parts(&f, binds, from, whole, e)?
            }
            TS::Return(e) => {
                if let Some(e) = e {
                    self.value(e)?
                }
                // From a closure back into the call.
                let stay = self.inside.last().map_or(vec![], |t| self.turns[*t].live.clone());
                self.leave(&stay, point);
                if let Some(&t) = self.inside.last() {
                    let s = self.st.clone();
                    self.turns[t].back.push(s)
                }
                self.st = self.dead()
            }
            TS::Break => {
                let stay = self.turns.last().unwrap().live.clone();
                self.leave(&stay, point);
                let s = self.st.clone();
                self.turns.last_mut().unwrap().exits.push((point, s));
                self.st = self.dead()
            }
            TS::Fail => {
                let stay = self.tests.last().unwrap().0.clone();
                self.leave(&stay, point);
                let s = self.st.clone();
                self.tests.last_mut().unwrap().1.push((point, s));
                self.st = self.dead()
            }
            TS::Continue => {
                let stay = self.turns.last().unwrap().live.clone();
                self.leave(&stay, point);
                self.again(point);
                self.st = self.dead()
            }
            TS::End(vs) => {
                let stay: Vec<V> = self.live.iter().copied().filter(|v| !vs.contains(v)).collect();
                self.leave(&stay, point);
                self.live = stay
            }
            TS::Point(_) => unreachable!()
        }
        Ok(())
    }
}
