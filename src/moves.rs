//! Ownership: a value of an own type is used up at most once.
//!
//! One walk over a function after its types are known, before lowering, so it costs
//! nothing at run time. Two bits a variable: the value may be gone, so using it is an
//! error, and it may still be held, so losing it is an error. An owned value ends only by
//! being given away or by being taken apart, for parameters as for variables.
use crate::ast::{BinOp, Lend};
use crate::ir::V;
use crate::sema::{FnCx, TE, TEK, TS, Ty, subst};
use crate::{Res, err};
use std::collections::BTreeSet;

#[derive(Clone, Copy, Default, PartialEq)]
struct Bits {
    gone: bool,
    held: bool,
}
#[derive(Clone)]
struct St {
    v: Vec<Bits>,
    /// Nothing gets here.
    dead: bool,
}
impl St {
    fn join(&mut self, o: &St) {
        if self.dead {
            *self = o.clone()
        } else if !o.dead {
            for (a, b) in self.v.iter_mut().zip(&o.v) {
                a.gone |= b.gone;
                a.held |= b.held
            }
        }
    }
}
struct Turn {
    /// Variables that live outside.
    live: usize,
    exits: St,
    back: St,
}
/// A variable in an expression: taken or only looked at, for sure or behind && or ||.
struct Use {
    v: V,
    taken: bool,
    maybe: bool,
    line: u32,
}
struct Ck<'a, 'b> {
    f: &'a FnCx<'b>,
    own: Vec<bool>,
    st: St,
    /// Line of the last move; 0 when there was no value yet.
    at: Vec<u32>,
    live: Vec<V>,
    turns: Vec<Turn>,
    /// Arrays that a `for` is going over.
    locked: Vec<V>,
    /// Closures of the statement at hand, and the turns that stand for a closure's calls.
    later: Vec<usize>,
    /// Values that the expression at hand has given away but not yet handed over, with their
    /// line: a `?` further on would lose them.
    flight: Vec<(String, u32)>,
    inside: Vec<usize>,
    /// Values that are lost, by line; the first is reported.
    lost: BTreeSet<(u32, String)>,
    /// Variables whose value goes somewhere as a whole, or that may change: the rest are only read.
    whole: Vec<bool>,
}
/// Gives the variables that are more than read.
pub(crate) fn check(f: &mut FnCx, body: &[TS]) -> Res<Vec<bool>> {
    let own: Vec<bool> = f.vars.iter().map(|v| f.cx.own(&f.res(&v.ty))).collect();
    let n = own.len();
    let mut c = Ck {
        f, own, st: St { v: vec![Bits::default(); n], dead: false }, at: vec![0; n], live: vec![], turns: vec![], locked: vec![], later: vec![], flight: vec![], inside: vec![], lost: BTreeSet::new(), whole: vec![false; n],
    };
    for (v, x) in c.f.vars.iter().enumerate().filter(|(_, x)| x.param && x.level == 0) {
        if c.own[v] {
            debug_assert!(x.lent == Lend::No);
            c.live.push(v);
            c.st.v[v].held = true
        }
    }
    c.block(body)?;
    c.leave(0, None, "at the end of the function");
    match c.lost.into_iter().next() {
        Some((line, msg)) => err(line, msg),
        None => Ok(c.whole),
    }
}
impl Ck<'_, '_> {
    /// Something may change in this place or keep its address.
    fn touch(&mut self, e: &TE) {
        match &e.k {
            TEK::Local(v) => self.whole[*v] = true,
            TEK::Field(b, _) | TEK::Index(b, _, true) => self.touch(b),
            _ => (),
        }
    }
    fn is_own(&self, t: &Ty) -> bool {
        self.f.cx.own(&self.f.res(t))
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
    /// Collect the uses of variables; `take` when the value itself is wanted.
    fn ex(&mut self, e: &TE, take: bool, maybe: bool, u: &mut Vec<Use>) -> Res<()> {
        // What was on its way into this value is in it now.
        let n = self.flight.len();
        self.uses(e, take, maybe, u)?;
        self.flight.truncate(n);
        if take && self.is_own(&e.ty) && !self.empty(e) {
            self.flight.push((self.ty(&e.ty), e.line))
        }
        Ok(())
    }
    fn uses(&mut self, e: &TE, take: bool, maybe: bool, u: &mut Vec<Use>) -> Res<()> {
        let no = |s: &Self, from: String| {
            if take && s.is_own(&e.ty) {
                let t = s.ty(&e.ty);
                return err(e.line, format!("a {t} cannot be moved out of {from}"));
            }
            Ok(())
        };
        match &e.k {
            TEK::Int(_) | TEK::Str(_) | TEK::Func(_) | TEK::At(_) | TEK::Empty => (),
            TEK::Do(b, x) => {
                self.first(b, maybe, u)?;
                self.ex(x, take, maybe, u)?
            }
            TEK::Slice(a, b) => {
                self.ex(a, true, maybe, u)?;
                self.ex(b, true, maybe, u)?
            }
            TEK::Half(a, _) => self.ex(a, false, maybe, u)?,
            TEK::Panic(a) | TEK::Show(a, ..) => self.ex(a, true, maybe, u)?,
            TEK::Plain(a) => self.ex(a, true, maybe, u)?,
            TEK::Closure(n) => {
                // It may run any number of times while the call lasts.
                for (v, line) in &self.f.clos[*n].caught {
                    if self.own[*v] && !u.iter().any(|u| u.v == *v && !u.taken) {
                        u.push(Use { v: *v, taken: false, maybe, line: *line })
                    }
                }
                self.later.push(*n)
            }
            TEK::Local(v) => {
                self.whole[*v] |= take;
                if self.own[*v] {
                    u.push(Use { v: *v, taken: take, maybe, line: e.line })
                }
            }
            TEK::Global(g) => no(self, format!("the global '{}'; use replace({0}, new value)", self.f.cx.globals[*g].0))?,
            TEK::Deref(p) => {
                self.ex(p, true, maybe, u)?;
                no(self, match p.k {
                    TEK::Local(v) if self.f.vars[v].lent != Lend::No => format!("'{}', which is only lent here; take the parameter by value or use replace", self.name(v)),
                    _ => "what a pointer points to; use replace(place, new value)".into(),
                })?
            }
            TEK::Index(b, i, place) => {
                self.ex(b, !*place, maybe, u)?;
                self.ex(i, true, maybe, u)?;
                no(self, "an array; use replace(element, new value)".into())?
            }
            TEK::Field(b, _) => {
                self.ex(b, false, maybe, u)?;
                no(self, format!("a field; take the whole apart: let {}(...) = value", self.ty(&b.ty).split('<').next().unwrap()))?
            }
            TEK::Bin(op, a, b) => {
                self.ex(a, true, maybe, u)?;
                self.ex(b, true, maybe || matches!(op, BinOp::LAnd | BinOp::LOr), u)?
            }
            TEK::Un(_, a) | TEK::Cast(a) => self.ex(a, true, maybe, u)?,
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
                        TEK::Addr(x) if *lent != Lend::No => {
                            if *lent == Lend::Write {
                                self.touch(x)
                            }
                            self.ex(x, false, maybe, u)?
                        }
                        _ => self.ex(a, true, maybe, u)?,
                    }
                }
            }
            TEK::Addr(a) => {
                if self.is_own(&a.ty) {
                    let t = self.ty(&a.ty);
                    return err(e.line, format!("the address of a {t} cannot be kept; it can only be lent to a parameter of type &{t}"));
                }
                self.touch(a);
                self.ex(a, false, maybe, u)?
            }
            TEK::Make(_, args) => {
                for a in args {
                    self.ex(a, true, maybe, u)?
                }
            }
            TEK::Replace(p, v) => {
                self.touch(p);
                self.ex(p, false, maybe, u)?;
                self.ex(v, true, maybe, u)?
            }
        }
        Ok(())
    }
    /// Statements the compiler put before a value; their variables are its own.
    fn first(&mut self, b: &[TS], maybe: bool, u: &mut Vec<Use>) -> Res<()> {
        let n = self.flight.len();
        for s in b {
            self.flight.truncate(n);
            match s {
                TS::Init(_, e) | TS::Expr(e) => self.ex(e, true, maybe, u)?,
                TS::Set(l, e) => {
                    self.touch(l);
                    self.ex(l, false, maybe, u)?;
                    self.ex(e, true, maybe, u)?
                }
                TS::If(c, t, e) => {
                    self.ex(c, true, maybe, u)?;
                    self.first(t, true, u)?;
                    self.first(e, true, u)?
                }
                // A chain: a loop with whole statements in it.
                s => {
                    let so_far = std::mem::take(u);
                    self.happen(&so_far)?;
                    self.stmt(s)?
                }
            }
        }
        self.flight.truncate(n);
        Ok(())
    }
    /// The uses of one statement happen. A variable that is given away may not be
    /// mentioned a second time, so the order inside an expression never matters.
    fn happen(&mut self, u: &[Use]) -> Res<()> {
        for x in u {
            if x.taken && u.iter().filter(|y| y.v == x.v).count() > 1 {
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
            self.give(x.v, x.maybe, x.line)?
        }
        for n in std::mem::take(&mut self.later) {
            // A return in it does not leave the function.
            let k = &self.f.clos[n];
            let flight = std::mem::take(&mut self.flight);
            self.turns(None, true, &k.body, Some(&k.params))?;
            self.flight = flight
        }
        Ok(())
    }
    fn give(&mut self, v: V, maybe: bool, line: u32) -> Res<()> {
        if self.locked.contains(&v) {
            return err(line, format!("'{}' cannot be given away while 'for' goes over it", self.name(v)));
        }
        self.st.v[v].gone = true;
        self.st.v[v].held &= maybe;
        self.at[v] = line;
        Ok(())
    }
    fn value(&mut self, e: &TE) -> Res<()> {
        let (mut u, n) = (Vec::new(), self.flight.len());
        self.ex(e, true, false, &mut u)?;
        self.happen(&u)?;
        self.flight.truncate(n);
        Ok(())
    }
    /// A value like None: of an own type, with nothing in it.
    fn empty(&self, e: &TE) -> bool {
        matches!(&e.k, TEK::Make(Some(_), a) if a.iter().all(|a| !self.is_own(&a.ty) || self.empty(a)))
    }
    fn set(&mut self, v: V, e: &TE) {
        self.st.v[v] = Bits { gone: false, held: !self.empty(e) }
    }
    fn lose(&mut self, line: u32, msg: String) {
        if !self.st.dead {
            self.lost.insert((line, msg));
        }
    }
    /// The variables from `from` on end here.
    fn leave(&mut self, from: usize, line: Option<u32>, how: &str) {
        for v in self.live[from..].to_vec() {
            if self.st.v[v].held {
                let (n, t) = (self.name(v).to_string(), self.ty(&self.f.vars[v].ty));
                self.lose(line.unwrap_or(self.f.vars[v].line), format!("'{n}' may still hold a {t} {how}"))
            }
        }
    }
    fn block(&mut self, b: &[TS]) -> Res<()> {
        for s in b {
            self.stmt(s)?
        }
        Ok(())
    }
    /// `cond` is checked before each turn; `zero` when there may be no turn at all.
    /// With `params` the body is a closure, and each turn a call of it.
    fn turns(&mut self, cond: Option<&TE>, zero: bool, body: &[TS], params: Option<&[V]>) -> Res<()> {
        let start = self.st.clone();
        let live = self.live.clone();
        let mut head = start.clone();
        for again in [true, false] {
            self.st = head.clone();
            if let Some(c) = cond {
                self.value(c)?
            }
            let out = if zero { self.st.clone() } else { self.dead() };
            let none = self.dead();
            if params.is_some() {
                self.inside.push(self.turns.len())
            }
            self.turns.push(Turn { live: live.len(), exits: none.clone(), back: none });
            for &p in params.unwrap_or_default() {
                self.st.v[p] = Bits { gone: false, held: self.own[p] };
                if self.own[p] {
                    self.live.push(p)
                }
            }
            self.block(body)?;
            if params.is_some() {
                self.leave(live.len(), None, "at the end of the closure");
                self.live.truncate(live.len())
            }
            if params.is_some() {
                self.inside.pop();
            }
            let t = self.turns.pop().unwrap();
            let mut back = std::mem::replace(&mut self.st, out);
            back.join(&t.back);
            for &v in &live {
                if back.v[v].gone && !start.v[v].gone {
                    let why = if params.is_some() { "a closure, which may be called again" } else { "the loop, so the next turn would not have it" };
                    return err(self.at[v], format!("'{}' is given away inside {why}", self.name(v)));
                }
            }
            if zero {
                self.st.join(&back)
            }
            self.st.join(&t.exits);
            // A value that a turn leaves behind can be lost by the next.
            head.join(&back);
            if !again || head.v == start.v {
                break;
            }
        }
        Ok(())
    }
    /// The parts of a taken value: which of `f` get a name, the variable it came from, if any.
    fn parts(&mut self, f: &[Ty], binds: &[(V, usize)], from: Option<V>, whole: bool, e: &TE, what: &str) -> Res<()> {
        let owns = f.iter().any(|t| self.is_own(t));
        let takes = whole || binds.iter().any(|b| self.own[b.0]);
        if takes {
            if let Some(v) = from {
                self.give(v, false, e.line)?
            } else if !matches!(e.k, TEK::Call(..) | TEK::CallP(..) | TEK::Make(..) | TEK::Replace(..)) {
                // Reports where it cannot be moved from.
                self.value(e)?
            }
        } else if let Some(v) = from
            && !owns
        {
            // This variant holds nothing to look after.
            self.st.v[v].held = false
        }
        if takes || from.is_none() && matches!(e.k, TEK::Call(..) | TEK::CallP(..) | TEK::Make(..) | TEK::Replace(..)) {
            for (n, t) in f.iter().enumerate() {
                if self.is_own(t) && !binds.iter().any(|b| b.1 == n) {
                    let t = self.ty(t);
                    let what = if what.starts_with('(') { "the tuple" } else { &what };
                    self.lose(e.line, format!("the {t} in {what} is thrown away"))
                }
            }
        }
        for (v, _) in binds {
            if self.own[*v] {
                self.live.push(*v);
                self.st.v[*v] = Bits { gone: false, held: true }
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
        let n = self.flight.len();
        let r = self.happens(s, n);
        self.flight.truncate(n);
        r
    }
    fn happens(&mut self, s: &TS, flight: usize) -> Res<()> {
        match s {
            TS::Never => self.st = self.dead(),
            TS::Decl(v) => {
                if self.own[*v] {
                    self.live.push(*v);
                    self.st.v[*v] = Bits { gone: true, held: false };
                    self.at[*v] = 0
                }
            }
            TS::Init(l, e) => {
                self.value(e)?;
                if let TEK::Local(v) = l.k
                    && self.own[v]
                {
                    self.live.push(v);
                    self.set(v, e)
                }
            }
            TS::Set(l, e) => {
                self.touch(l);
                if let TEK::Local(v) = l.k {
                    self.value(e)?;
                    if self.own[v] {
                        if self.st.v[v].held {
                            let (n, t) = (self.name(v).to_string(), self.ty(&l.ty));
                            self.lose(l.line, format!("'{n}' may still hold a {t}, which is lost here"))
                        }
                        self.set(v, e)
                    }
                    return Ok(());
                }
                let mut u = Vec::new();
                self.ex(e, true, false, &mut u)?;
                self.ex(l, false, false, &mut u)?;
                self.happen(&u)?;
                if self.is_own(&l.ty) {
                    let t = self.ty(&l.ty);
                    self.lose(l.line, format!("a {t} that was here is lost; replace(place, value) gives it back"))
                }
            }
            TS::Update(l, e) => {
                self.touch(l);
                self.value(e)?
            }
            TS::Expr(e) => {
                self.value(e)?;
                if let TEK::Panic(_) = e.k {
                    self.st = self.dead();
                    return Ok(());
                }
                if self.is_own(&e.ty) {
                    let t = self.ty(&e.ty);
                    self.lose(e.line, format!("the {t} that this gives is thrown away"))
                }
            }
            TS::If(c, t, e) => {
                self.value(c)?;
                let start = self.st.clone();
                self.block(t)?;
                let end = std::mem::replace(&mut self.st, start);
                self.block(e)?;
                self.st.join(&end)
            }
            TS::While(c, b) => self.turns(Some(c), true, b, None)?,
            TS::Loop(b) => self.turns(None, false, b, None)?,
            TS::Steps(c, zero, body, _) => self.turns(c.as_ref(), *zero, body, None)?,
            TS::For(_, a, b, body) => {
                self.value(a)?;
                self.value(b)?;
                self.turns(None, true, body, None)?
            }
            TS::Each(_, v, a, _, body) => {
                if v.is_some() && self.is_own(match &self.f.res(&a.ty) { Ty::Arr(_, t) => t, t => t }) {
                    return err(a.line, "these elements cannot be copied; write 'for x in &...'");
                }
                let mut u = Vec::new();
                self.ex(a, false, false, &mut u)?;
                self.happen(&u)?;
                let n = self.locked.len();
                self.locked.extend(u.iter().map(|u| u.v));
                self.turns(None, true, body, None)?;
                self.locked.truncate(n)
            }
            TS::Match(e, arms, o, full) => {
                self.value(e)?;
                let start = self.st.clone();
                let mut end = self.dead();
                for (_, b) in arms {
                    self.st = start.clone();
                    self.block(b)?;
                    end.join(&self.st)
                }
                self.st = start;
                if !full {
                    self.block(o)?;
                    end.join(&self.st)
                }
                self.st = end
            }
            TS::MatchE(e, arms, o, full) => {
                let from = self.source(e)?.filter(|v| self.own[*v]);
                let Ty::Enum(id, targs) = self.f.res(&e.ty) else { unreachable!() };
                let all: Vec<(String, Vec<Ty>)> = self.f.cx.enums[id].variants.iter().map(|v| (v.0.clone(), v.1.iter().map(|t| subst(t, &targs)).collect())).collect();
                let start = self.st.clone();
                let mut end = self.dead();
                let mut rest: Vec<usize> = (0..all.len()).collect();
                for (tags, binds, b) in arms {
                    self.st = start.clone();
                    rest.retain(|r| !tags.contains(&(*r as i64)));
                    // Alternatives name nothing; together they hold what any of them holds.
                    let f: Vec<Ty> = tags.iter().flat_map(|t| all[*t as usize].1.clone()).collect();
                    self.parts(&f, binds, from, false, e, &all[tags[0] as usize].0)?;
                    self.block(b)?;
                    end.join(&self.st)
                }
                self.st = start;
                if !full {
                    let f: Vec<Ty> = rest.iter().flat_map(|t| all[*t].1.clone()).collect();
                    self.parts(&f, &[], from, false, e, "'_'")?;
                    self.block(o)?;
                    end.join(&self.st)
                }
                self.st = end
            }
            TS::Take(e, binds) => {
                let from = self.source(e)?.filter(|v| self.own[*v]);
                let Ty::Struct(id, targs) = self.f.res(&e.ty) else { unreachable!() };
                let d = &self.f.cx.structs[id];
                let (n, f) = (d.name.clone(), d.fields.iter().map(|f| subst(&f.1, &targs)).collect::<Vec<_>>());
                let whole = self.is_own(&e.ty);
                self.parts(&f, binds, from, whole, e, &n)?
            }
            TS::Return(e) => {
                if let Some(e) = e {
                    self.value(e)?
                }
                if let Some((t, line)) = self.flight[..flight].last().cloned() {
                    self.lose(line, format!("the {t} that is given away here is lost if the ? behind it returns; use the ? before there is such a value"))
                }
                // From a closure back into the call.
                let from = self.inside.last().map_or(0, |t| self.turns[*t].live);
                self.leave(from, e.as_ref().map(|e| e.line), "at a return");
                if let Some(&t) = self.inside.last() {
                    self.turns[t].back.join(&self.st)
                }
                self.st = self.dead()
            }
            TS::Break | TS::Continue => {
                let from = self.turns.last().unwrap().live;
                self.leave(from, None, "when a turn of the loop ends early");
                let t = self.turns.last_mut().unwrap();
                if matches!(s, TS::Break) { t.exits.join(&self.st) } else { t.back.join(&self.st) }
                self.st = self.dead()
            }
            TS::End(vs) => {
                let n = vs.iter().filter(|v| self.live.contains(v)).count();
                let from = self.live.len() - n;
                self.leave(from, None, "at the end of its block");
                self.live.truncate(from)
            }
        }
        Ok(())
    }
}
