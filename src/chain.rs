//! Chains: `s.filter(|x| x > 3).map(|x| x * 2)` in a `for`, or with an end like `sum()`.
//!
//! No step makes a value of its own. The whole chain becomes one loop with the bodies of
//! its closures inside, so it is what a careful person would write by hand: pointers that
//! move along in place of an index, one comparison a turn, and values that go from step to
//! step in variables.
use crate::ast::{self, BinOp, EK, Expr, Pat, SK};
use crate::sema::{FnCx, Kind, TE, TEK, TS, Ty};
use crate::{Res, err};
use std::rc::Rc;

pub(crate) const STEPS: [&str; 7] = ["map", "filter", "enumerate", "zip", "rev", "step_by", "follow"];
pub(crate) const ENDS: [&str; 7] = ["sum", "count", "fold", "any", "all", "find", "position"];
type Step<'a> = (&'a str, &'a [Expr], u32);

/// What a turn has at hand: a value, or two of them after enumerate and zip.
#[derive(Clone)]
enum Item {
    One(TE),
    Two(Box<Item>, Box<Item>),
}
enum Src {
    Range(TE, TE, Ty),
    /// A slice or an array; the type of an element, and how many if that is fixed. Not 0:
    /// it gives where they are, 2 to write there.
    Items(TE, Rc<Ty>, u32, u8),
    /// 0, 1, 2 and so on.
    Numbers,
    /// A variable with a struct, and the call that gives its next value.
    Next(TE, usize),
    /// A variable with an Option, and the closure that gives what is behind its value.
    Follow(TE, Expr),
}
impl Src {
    /// Whether it is asked in the loop if there is one more.
    fn asked(&self) -> bool {
        matches!(self, Src::Next(..) | Src::Follow(..))
    }
}
fn is_follow(e: &Expr) -> bool {
    steps(e).1.first().is_some_and(|s| s.0 == "follow")
}
struct Cursor {
    src: Src,
    back: bool,
    by: i64,
    line: u32,
}
/// A cursor on its way: what one turn needs of it.
struct Way {
    /// Whether there is one more; None when it never ends.
    more: Option<TE>,
    /// Before the value is looked at, and after the turn.
    front: Vec<TS>,
    step: Vec<TS>,
    item: TE,
}
fn te(k: TEK, ty: Ty, line: u32) -> TE {
    TE { k, ty, line }
}
fn num(n: i64, line: u32) -> TE {
    te(TEK::Int(n), Ty::Usize, line)
}
const FOLLOW: &str = "follow goes from an Option, and takes what gives the one behind it: first.follow(|x| x.next)";
/// The steps of a chain and what it starts from.
pub(crate) fn steps(e: &Expr) -> (Expr, Vec<Step<'_>>) {
    match &e.k {
        EK::CallP(f, args) if let EK::Field(r, n) = &f.k && STEPS.contains(&n.as_str()) => {
            let (b, mut v) = steps(r);
            v.push((n, args, e.line));
            (b, v)
        }
        EK::Variant(r, n, args) if STEPS.contains(&n.as_str()) => (Expr { k: EK::Name(r.clone()), line: e.line }, vec![(n, args, e.line)]),
        _ => (e.clone(), vec![]),
    }
}
type End<'e> = &'e mut dyn FnMut(&mut FnCx, Item, &mut Vec<TS>) -> Res<()>;

/// The same address, for who writes there or only looks.
fn addr_to(p: TE, write: bool) -> TE {
    let more = |a: Box<TE>| Box::new(addr_to(*a, write));
    let k = match p.k {
        TEK::Addr(a, _) => TEK::Addr(a, write),
        TEK::Bin(op, a, n) => TEK::Bin(op, more(a), n),
        TEK::Cast(a) => TEK::Cast(more(a)),
        TEK::Plain(a) => TEK::Plain(more(a)),
        k => k,
    };
    TE { k, ..p }
}
impl FnCx<'_> {
    fn math(&mut self, op: BinOp, a: &TE, b: &TE) -> Res<TE> {
        if let (TEK::Int(x), TEK::Int(y), Ty::Usize) = (&a.k, &b.k, self.res(&a.ty)) {
            let r = match op { BinOp::Add => x + y, BinOp::Sub => x - y, BinOp::Mul => x * y, BinOp::Div => x / y, _ => -1 };
            if (0..65536).contains(&r) {
                return Ok(num(r, a.line));
            }
        }
        if let (TEK::Int(0), BinOp::Add | BinOp::Sub) = (&b.k, op) {
            return Ok(a.clone());
        }
        self.bin(op, a.clone(), b.clone(), a.line)
    }
    fn hidden(&mut self, e: TE, out: &mut Vec<TS>) -> TE {
        let (ty, line) = (e.ty.clone(), e.line);
        let r = self.fresh_var(e, ty, line, out);
        if let TEK::Local(v) = r.k {
            self.vars[v].freeze()
        }
        r
    }
    /// What `e` goes over, or None when it is something else.
    /// What `out` does from `at` on comes behind these, so they are worked out before it.
    fn settle(&mut self, all: &mut [Cursor], at: usize, out: &mut Vec<TS>) {
        fn stays(e: &TE) -> bool {
            matches!(&e.k, TEK::Local(_) | TEK::Global(_)) || matches!(&e.k, TEK::Field(e, _) if stays(e))
        }
        let mut first = vec![];
        for c in all {
            let Src::Items(e, ..) = &mut c.src else { continue };
            for e in if let TEK::Slice(p, n) = &mut e.k { vec![&mut **p, &mut **n] } else { vec![e] } {
                if !matches!(&e.k, TEK::Int(_)) && !matches!(&e.k, TEK::Addr(a, _) if stays(a)) {
                    *e = self.fresh_var(e.clone(), e.ty.clone(), e.line, &mut first)
                }
            }
        }
        out.splice(at..at, first);
    }
    /// What is called to find this place is called before, and once.
    pub(crate) fn pinned(&mut self, e: TE, out: &mut Vec<TS>) -> TE {
        if e.place() && e.acts() { self.place_once(e, out) } else { e }
    }
    /// `write`: its elements may be changed. Whatever leads to them says so from here on, through all steps.
    fn source(&mut self, e: &Expr, write: bool, out: &mut Vec<TS>) -> Res<Option<Src>> {
        if let EK::Range(lo, hi) = &e.k {
            let (a, b, t) = self.range(lo, hi, e.line)?;
            // The steps look at both ends more than once, and in the loop they may change.
            let (a, b) = (self.still_once(a, out), self.still_once(b, out));
            return Ok(Some(Src::Range(a, b, t)));
        }
        if let EK::Addr(a) | EK::AddrMut(a) = &e.k {
            let b = self.expr(a)?;
            let b = self.there(b);
            let w = matches!(e.k, EK::AddrMut(_));
            if w {
                self.all_change(&b)?
            }
            return Ok(match self.source(a, w, out)? {
                Some(Src::Items(a, t, n, _)) => Some(Src::Items(a, t, n, 1 + w as u8)),
                _ => None,
            });
        }
        let a = self.expr(e)?;
        let a = self.there(a);
        let a = self.pinned(a, out);
        Ok(Some(match self.res(&a.ty) {
            Ty::Arr(n, t) => {
                if !a.place() {
                    return err(e.line, "this has no place of its own yet; put it in a variable first");
                }
                self.mark_addr(&a);
                let p = te(TEK::Addr(Box::new(a), write), Ty::Ptr(t.clone()), e.line);
                Src::Items(p, t, n, 0)
            }
            Ty::Slice(t, change) => {
                let s = if let TEK::Slice(p, n) = a.k {
                    let p = Box::new(addr_to(*p, write));
                    te(TEK::Slice(p, n), Ty::Slice(t.clone(), write), a.line)
                } else if change {
                    // Otherwise the steps only look at it.
                    let line = a.line;
                    self.fresh_var(a, Ty::Slice(t.clone(), write), line, out)
                } else {
                    self.once(a, out)
                };
                Src::Items(s, t, 0, 0)
            }
            Ty::List(_, t) => Src::Items(self.items(&a, write)?, t, 0, 0),
            Ty::Struct(id, _) if self.next_of(id).is_some() => {
                if !a.place() && self.cx.own(&a.ty) {
                    return err(e.line, "this has an owner; put it in a variable first");
                }
                let it = if a.place() { a } else { let (ty, l) = (a.ty.clone(), a.line); self.fresh_var(a, ty, l, out) };
                self.writable(&it)?;
                Src::Next(it, id)
            }
            _ => return Ok(None),
        }))
    }
    /// Whether this is something that chains start from.
    pub(crate) fn is_source(&mut self, e: &Expr) -> bool {
        if matches!(e.k, EK::Range(..)) {
            return true;
        }
        if let EK::Addr(a) | EK::AddrMut(a) = &e.k {
            let Ok(a) = self.expr(a) else { return false };
            let a = self.there(a);
            return matches!(self.res(&a.ty), Ty::Arr(..) | Ty::Slice(..) | Ty::List(..));
        }
        let Ok(a) = self.expr(e) else { return false };
        let a = self.there(a);
        match self.res(&a.ty) {
            Ty::Arr(..) | Ty::Slice(..) | Ty::List(..) => true,
            Ty::Struct(id, _) => self.next_of(id).is_some(),
            _ => matches!(a.k, TEK::Str(_)),
        }
    }
    /// Whether a chain starts here, with this step or end.
    pub(crate) fn starts(&mut self, e: &Expr, n: &str) -> bool {
        self.is_source(e) || n == "follow" && self.expr(e).is_ok_and(|a| self.behind_it(&a).is_some())
    }
    /// How many values there are; None when that is not known before.
    fn length(&mut self, c: &Cursor, out: &mut Vec<TS>) -> Res<Option<TE>> {
        let n = match &c.src {
            Src::Numbers | Src::Next(..) | Src::Follow(..) => return Ok(None),
            Src::Items(p, _, n, _) => match &p.k {
                _ if *n != 0 => num(*n as i64, c.line),
                TEK::Slice(_, n) => TE { ty: Ty::Usize, ..(**n).clone() },
                _ => te(TEK::Half(Box::new(p.clone()), false), Ty::Usize, c.line),
            },
            Src::Range(a, b, _) => {
                if let (TEK::Int(x), TEK::Int(y)) = (&a.k, &b.k) {
                    return Ok(Some(num(((y - x).max(0) + c.by - 1) / c.by, c.line)));
                } else {
                    let r = self.hidden(num(0, c.line), out);
                    let some = self.bin(BinOp::Lt, a.clone(), b.clone(), c.line)?;
                    let d = self.bin(BinOp::Sub, b.clone(), a.clone(), c.line)?;
                    let d = te(TEK::Cast(Box::new(te(d.k, d.ty, c.line))), Ty::Usize, c.line);
                    // Bytes: the difference of two i8 may be above 127.
                    let d = if matches!(self.res(&a.ty), Ty::I8) { self.bin(BinOp::And, d, num(255, c.line), c.line)? } else { d };
                    // One more than there are steps before the last one: this fits.
                    let d = if c.by == 1 { d } else {
                        let d = self.bin(BinOp::Sub, d, num(1, c.line), c.line)?;
                        let d = self.math(BinOp::Div, &d, &num(c.by, c.line))?;
                        self.math(BinOp::Add, &d, &num(1, c.line))?
                    };
                    out.push(TS::If(some, vec![TS::Set(r.clone(), d)], vec![]));
                    return Ok(Some(r));
                }
            }
        };
        if c.by == 1 {
            return Ok(Some(n));
        }
        let n = self.math(BinOp::Add, &n, &num(c.by - 1, c.line))?;
        Ok(Some(self.math(BinOp::Div, &n, &num(c.by, c.line))?))
    }
    /// Sets a cursor off. With `n` it goes that many turns, and says itself when they are over
    /// if it can; otherwise a count does. `alone`: that is how many values it has.
    fn start(&mut self, c: &Cursor, n: Option<TE>, alone: bool, out: &mut Vec<TS>) -> Res<Way> {
        let line = c.line;
        let two = |s: &mut Self, v: &TE, op, by: &TE| -> Res<Vec<TS>> { Ok(vec![TS::Set(v.clone(), s.math(op, v, by)?)]) };
        match &c.src {
            Src::Numbers => {
                let i = self.hidden(num(0, line), out);
                let step = two(self, &i, BinOp::Add, &num(1, line))?;
                Ok(Way { more: None, front: vec![], step, item: i })
            }
            Src::Next(..) | Src::Follow(..) => unreachable!(),
            Src::Items(p, t, len, places) => {
                let base = match &p.k {
                    _ if *len != 0 => p.clone(),
                    TEK::Slice(p, _) => (**p).clone(),
                    _ => te(TEK::Half(Box::new(p.clone()), true), Ty::Ptr(t.clone()), line),
                };
                let by = num(c.by, line);
                let n = n.unwrap();
                let far = self.math(BinOp::Mul, &n, &by)?;
                let (from, end) = if c.back {
                    let all = self.length(&Cursor { src: Src::Items(p.clone(), t.clone(), *len, 0), back: false, by: 1, line }, out)?.unwrap();
                    let all = self.math(BinOp::Add, &all, &num(c.by - 1, line))?;
                    if alone && c.by == 1 && *places == 0 {
                        // Back to where it starts.
                        let base = if *len != 0 { base } else { self.hidden(base, out) };
                        let from = self.math(BinOp::Add, &base, &all)?;
                        (self.hidden(from, out), base)
                    } else {
                        let from = self.math(BinOp::Add, &base, &all)?;
                        let from = self.hidden(from, out);
                        let end = self.math(BinOp::Sub, &from, &far)?;
                        (from, end)
                    }
                } else {
                    let end = self.math(BinOp::Add, &base, &far)?;
                    if *len != 0 { (self.hidden(base, out), end) } else {
                        let from = self.hidden(base, out);
                        let end = self.math(BinOp::Add, &from, &far)?;
                        (from, end)
                    }
                };
                // Only compared: nobody looks at what is there, so what the turn does there is free.
                let end = if *places != 0 { te(TEK::Cast(Box::new(addr_to(end, false))), Ty::Usize, line) } else { end };
                let end = if end.still() { end } else { self.hidden(end, out) };
                let at = if *places != 0 { te(TEK::Cast(Box::new(from.clone())), Ty::Usize, line) } else { from.clone() };
                let more = self.bin(BinOp::Ne, at, end, line)?;
                let step = two(self, &from, if c.back { BinOp::Sub } else { BinOp::Add }, &by)?;
                let item = if *places != 0 { self.shows(from, t, *places) } else { te(TEK::Deref(Box::new(from)), (**t).clone(), line) };
                let (front, step) = if c.back { (step, vec![]) } else { (vec![], step) };
                Ok(Way { more: Some(more), front, step, item })
            }
            Src::Range(lo, hi, t) => {
                let by = te(TEK::Int(c.by), t.clone(), line);
                // A plain one is watched by its own value.
                let own = c.by == 1 && n.is_none();
                let count = match n {
                    Some(n) => Some(self.hidden(n, out)),
                    None => None,
                };
                let i = if c.back {
                    let i = self.hidden(TE { ty: t.clone(), ..hi.clone() }, out);
                    if c.by != 1 {
                        let b = te(TEK::Int(c.by - 1), t.clone(), line);
                        out.push(TS::Set(i.clone(), self.bin(BinOp::Add, i.clone(), b, line)?))
                    }
                    i
                } else {
                    self.hidden(TE { ty: t.clone(), ..lo.clone() }, out)
                };
                let mut step = vec![TS::Set(i.clone(), self.bin(if c.back { BinOp::Sub } else { BinOp::Add }, i.clone(), by, line)?)];
                let more = if own {
                    let end = self.once(if c.back { lo.clone() } else { hi.clone() }, out);
                    self.bin(if c.back { BinOp::Gt } else { BinOp::Lt }, i.clone(), end, line)?
                } else {
                    self.bin(BinOp::Ne, count.clone().unwrap(), num(0, line), line)?
                };
                let front = if c.back { std::mem::take(&mut step) } else { vec![] };
                if let Some(n) = count {
                    step.extend(two(self, &n, BinOp::Sub, &num(1, line))?)
                }
                Ok(Way { more: Some(more), front, step, item: i })
            }
        }
    }
    /// The whole chain. False when `base` is nothing that one starts from.
    fn chain(&mut self, base: &Expr, steps: &[Step], end: End, out: &mut Vec<TS>) -> Res<bool> {
        self.scope.push(vec![]);
        let r = self.chain_in(base, steps, end, out);
        self.scope.pop();
        r
    }
    fn chain_in(&mut self, base: &Expr, mut steps: &[Step], end: End, out: &mut Vec<TS>) -> Res<bool> {
        let Some(c) = self.cursor(base, &mut steps, out)? else { return Ok(false) };
        let was = (std::mem::take(&mut self.behind), std::mem::take(&mut self.sieved));
        let r = self.chain_on(c, steps, end, out);
        (self.behind, self.sieved) = was;
        r?;
        Ok(true)
    }
    fn chain_on(&mut self, c: Cursor, mut steps: &[Step], end: End, out: &mut Vec<TS>) -> Res<()> {
        let line = c.line;
        // What comes before the first closure is worked out as one.
        let mut all = vec![c];
        let mut shape: Vec<bool> = vec![];
        while let Some((n, args, l)) = steps.first() {
            match *n {
                "enumerate" => {
                    self.empty(n, args, *l)?;
                    all.push(Cursor { src: Src::Numbers, back: false, by: 1, line: *l });
                    shape.push(true)
                }
                "zip" => {
                    // One with a 'next' is asked in the loop: the step makes it, not this look.
                    if all[0].src.asked() {
                        break;
                    }
                    if args.first().is_some_and(is_follow) {
                        break;
                    }
                    let was = out.len();
                    let c = self.other(args, *l, out)?;
                    if c.src.asked() {
                        out.truncate(was);
                        break;
                    }
                    if matches!(&c.src, Src::Items(e, ..) if e.acts()) || !quiet(&out[was..]) {
                        self.settle(&mut all, was, out)
                    }
                    all.push(c);
                    shape.push(false)
                }
                _ => break,
            }
            steps = &steps[1..]
        }
        // How far: to the end of the shortest one.
        let mut n: Option<TE> = None;
        let limits = all.iter().filter(|c| !matches!(c.src, Src::Numbers | Src::Next(..) | Src::Follow(..))).count();
        let alone = limits == 1 && all.iter().all(|c| !matches!(c.src, Src::Range(..)) || c.by == 1);
        let fixed = matches!(&all[0].src, Src::Range(a, b, _) if matches!((&a.k, &b.k), (TEK::Int(_), TEK::Int(_))));
        if !alone || !matches!(all[0].src, Src::Range(..)) || fixed {
            for c in &all {
                if let Some(m) = self.length(c, out)? {
                    n = Some(match n {
                        None => m,
                        Some(n) => self.least(n, m, out)?,
                    })
                }
            }
        }
        // What goes on behind the turn needs a loop with a place for it.
        let plain = !steps.iter().any(|s| s.0 == "zip" && s.1.first().is_some_and(is_follow));
        // As a plain `for` where that is all there is to it.
        if plain && all.len() == 1 && all[0].by == 1 && !all[0].back {
            match &all[0].src {
                Src::Range(a, b, t) => {
                    let v = self.declare(".i", t.clone(), false, line);
                    let item = te(TEK::Local(v), t.clone(), line);
                    let mut body = vec![];
                    self.rest(Item::One(item), steps, end, out, &mut body)?;
                    out.push(TS::For(v, a.clone(), b.clone(), body));
                    return Ok(());
                }
                Src::Items(_, t, n, places) => {
                    let pt = if *places != 0 { Ty::Lent(t.clone(), *places == 2) } else { Ty::Ptr(t.clone()) };
                    let p = self.declare(".p", pt.clone(), false, line);
                    let (v, item) = if *places != 0 {
                        (None, te(TEK::Local(p), pt, line))
                    } else {
                        let v = self.declare(".i", (**t).clone(), false, line);
                        (Some(v), te(TEK::Local(v), (**t).clone(), line))
                    };
                    let (t, n, was) = (t.clone(), *n, out.len());
                    let mut body = vec![];
                    self.rest(Item::One(item), steps, end, out, &mut body)?;
                    if !quiet(&out[was..]) {
                        self.settle(&mut all, was, out)
                    }
                    let Src::Items(a, ..) = &all[0].src else { unreachable!() };
                    let a = match &a.k {
                        TEK::Addr(a, _) if n != 0 => (**a).clone(),
                        _ if n != 0 => te(TEK::Deref(Box::new(a.clone())), Ty::Arr(n, t), line),
                        _ => a.clone(),
                    };
                    out.push(TS::Each(p, v, a, n, body));
                    return Ok(());
                }
                _ => (),
            }
        }
        if all[0].src.asked() {
            let numbers: Vec<Way> = all[1..].iter().map(|c| self.start(c, None, true, out)).collect::<Res<_>>()?;
            let mut body = vec![];
            let mut step = vec![];
            self.pull(&all[0].src, None, line, &mut |s, x, body| {
                let mut item = Item::One(x);
                for w in &numbers {
                    item = Item::Two(Box::new(Item::One(w.item.clone())), Box::new(item))
                }
                s.rest(item, steps, end, out, body)
            }, &mut body)?;
            for w in numbers {
                step.extend(w.step)
            }
            step.append(&mut self.behind);
            out.push(TS::Steps(None, false, body, step));
            return Ok(());
        }
        // With numbers beside elements that come in their order, the number finds the elements:
        // then all that is known of the number in a plain `for` is known here too.
        if plain && all.iter().any(|c| matches!(c.src, Src::Numbers))
            && all.iter().all(|c| matches!(c.src, Src::Numbers | Src::Items(_, _, _, 0)) && !c.back && c.by == 1)
            && let Some(n) = n.clone()
        {
            let v = self.declare(".i", Ty::Usize, false, line);
            let i = te(TEK::Local(v), Ty::Usize, line);
            let mut body = vec![];
            let mut item = None;
            for (k, c) in all.iter().enumerate() {
                let x = match &c.src {
                    Src::Items(p, t, len, _) => {
                        let base = match &p.k {
                            _ if *len != 0 => p.clone(),
                            TEK::Slice(p, _) => (**p).clone(),
                            _ => te(TEK::Half(Box::new(p.clone()), true), Ty::Ptr(t.clone()), line),
                        };
                        // A variable has it, also of an array: it looks at that as long as the loop goes.
                        let base = self.hidden(base, out);
                        let e = te(TEK::Index(Box::new(base), Box::new(i.clone()), false), (**t).clone(), line);
                        self.hidden_const(e, &mut body)
                    }
                    _ => i.clone(),
                };
                let x = Item::One(x);
                item = Some(match item {
                    None => x,
                    Some(o) if shape[k - 1] => Item::Two(Box::new(x), Box::new(o)),
                    Some(o) => Item::Two(Box::new(o), Box::new(x)),
                })
            }
            self.rest(item.unwrap(), steps, end, out, &mut body)?;
            out.push(TS::For(v, num(0, line), n, body));
            return Ok(());
        }
        // The first one that watches its own end does so for all; ranges need a count.
        let lead = all.iter().position(|c| matches!(c.src, Src::Items(..))).unwrap_or(0);
        let mut body = vec![];
        let mut step = vec![];
        let mut cond = None;
        let mut item = None;
        let mut parts = vec![];
        let turns = match n.as_ref().map(|n| &n.k) { Some(TEK::Int(n)) => *n, _ => -1 };
        let before = out.len();
        for (k, c) in all.iter().enumerate() {
            let limit = if matches!(c.src, Src::Items(..)) || k == lead { n.clone() } else { None };
            // One that does not lead needs no end.
            let mut w = if let (Src::Range(..), true) = (&c.src, k != lead) { self.start(c, Some(num(1, c.line)), false, out)? } else { self.start(c, limit, limits == 1, out)? };
            if let (Src::Range(..), true) = (&c.src, k != lead) {
                // Its count goes unused.
                w.step.pop();
            }
            if k == lead {
                cond = w.more
            }
            body.extend(w.front);
            step.extend(w.step);
            parts.push(w.item)
        }
        for (k, x) in parts.into_iter().enumerate() {
            let x = if matches!(x.k, TEK::Local(_)) { x } else { self.hidden_const(x, &mut body) };
            let x = Item::One(x);
            item = Some(match item {
                None => x,
                Some(i) if shape[k - 1] => Item::Two(Box::new(x), Box::new(i)),
                Some(i) => Item::Two(Box::new(i), Box::new(x)),
            })
        }
        self.rest(item.unwrap(), steps, end, out, &mut body)?;
        step.append(&mut self.behind);
        if turns != 0 {
            out.push(TS::Steps(cond, turns < 1, body, step));
            return Ok(());
        }
        // Without any turn it does nothing, but what is wrong in there is told, the type of a sum
        // comes from there, and what would be given away in there goes here.
        out.truncate(before);
        out.push(TS::Steps(Some(te(TEK::Int(0), Ty::Bool, line)), true, body, vec![]));
        Ok(())
    }
    fn empty(&self, n: &str, args: &[Expr], line: u32) -> Res<()> {
        if args.is_empty() { Ok(()) } else { err(line, format!("{n} takes nothing")) }
    }
    /// A source with the steps that belong to it: rev and step_by.
    fn cursor(&mut self, base: &Expr, steps: &mut &[Step], out: &mut Vec<TS>) -> Res<Option<Cursor>> {
        if let Some(("follow", args, line)) = steps.first() {
            let [f] = args else { return err(*line, FOLLOW) };
            let first = self.expr(base)?;
            if self.behind_it(&first).is_none() {
                return err(*line, FOLLOW);
            }
            *steps = &steps[1..];
            let (ty, l) = (first.ty.clone(), first.line);
            let v = self.fresh_var(first, ty, l, out);
            return Ok(Some(Cursor { src: Src::Follow(v, f.clone()), back: false, by: 1, line: *line }));
        }
        let Some(src) = self.source(base, false, out)? else { return Ok(None) };
        let mut c = Cursor { src, back: false, by: 1, line: base.line };
        while let Some((n, args, line)) = steps.first() {
            match *n {
                "rev" if c.by == 1 && !c.back => {
                    self.empty(n, args, *line)?;
                    c.back = true
                }
                "step_by" if c.by == 1 => {
                    let [k] = args else { return err(*line, "step_by takes how far to go") };
                    let k = self.expr(k)?;
                    let TEK::Int(k) = k.k else { return err(*line, "step_by takes a constant") };
                    if !(1..256).contains(&k) {
                        return err(*line, "step_by takes 1 to 255");
                    }
                    c.by = k
                }
                _ => break,
            }
            if matches!(c.src, Src::Next(..)) {
                return err(*line, format!("{n} needs a range, an array, a slice or a list in front of it"));
            }
            *steps = &steps[1..]
        }
        let own = match &c.src {
            Src::Items(_, t, _, places) => self.cx.own(&self.res(t)) || *places == 0 && self.cx.solo(&self.res(t)),
            _ => false,
        };
        if own {
            return err(base.line, "the elements have owners and are not copied; write 'for x in &...'");
        }
        Ok(Some(c))
    }
    fn other(&mut self, args: &[Expr], line: u32, out: &mut Vec<TS>) -> Res<Cursor> {
        let [e] = args else { return err(line, "zip takes one more to go over") };
        let (b, v) = self::steps(e);
        let mut rest = &v[..];
        let c = self.cursor(&b, &mut rest, out)?;
        match c {
            Some(c) if rest.is_empty() => Ok(c),
            Some(_) => err(line, "what zip takes may have rev and step_by, but no other steps"),
            None => err(line, "zip takes a range, an array, a slice, a list or a struct with a 'next'"),
        }
    }
    fn least(&mut self, a: TE, b: TE, out: &mut Vec<TS>) -> Res<TE> {
        if let (TEK::Int(x), TEK::Int(y)) = (&a.k, &b.k) {
            return Ok(if x < y { a } else { b });
        }
        let b = self.once(b, out);
        let r = self.hidden(a, out);
        let less = self.bin(BinOp::Lt, b.clone(), r.clone(), r.line)?;
        out.push(TS::If(less, vec![TS::Set(r.clone(), b)], vec![]));
        Ok(r)
    }
    /// What the Option in `e` may hold.
    pub(crate) fn behind_it(&mut self, e: &TE) -> Option<Ty> {
        match self.res(&e.ty) {
            Ty::Enum(o, args) if self.cx.enum_ids.get("Option") == Some(&o) => Some(args[0].clone()),
            _ => None,
        }
    }
    /// The next value, or the end of the loop.
    fn pull(&mut self, src: &Src, on: Option<TE>, line: u32, then: &mut dyn FnMut(&mut Self, TE, &mut Vec<TS>) -> Res<()>, body: &mut Vec<TS>) -> Res<()> {
        let (it, id) = match src {
            Src::Next(it, id) => (it.clone(), *id),
            Src::Follow(at, f) => return self.go_on(at, f, on, line, then, body),
            _ => unreachable!(),
        };
        let f = self.next_of(id).unwrap();
        let ret = self.cx.sigs[f].ret.clone();
        let Ty::Enum(o, args) = &ret else { unreachable!() };
        if self.cx.own(&args[0]) {
            return err(line, "its values have owners; go over them with loop and match");
        }
        self.mark_addr(&it);
        let ty = it.ty.clone();
        let call = te(TEK::Call(f, vec![te(TEK::Addr(Box::new(it), true), Ty::Lent(Rc::new(ty), true), line)]), ret.clone(), line);
        let some = self.cx.variant(*o, "Some", line)?;
        let v = self.declare(".i", args[0].clone(), false, line);
        let mut b = vec![];
        then(self, te(TEK::Local(v), args[0].clone(), line), &mut b)?;
        body.push(TS::MatchE(call, vec![(vec![some as i64], vec![(v, 0)], b)], vec![TS::Break], false));
        Ok(())
    }
    /// The value of an Option. What is behind it is asked after the turn: what the turn makes of
    /// the links counts.
    fn go_on(&mut self, at: &TE, f: &Expr, on: Option<TE>, line: u32, then: &mut dyn FnMut(&mut Self, TE, &mut Vec<TS>) -> Res<()>, body: &mut Vec<TS>) -> Res<()> {
        let of = self.behind_it(at).unwrap();
        if self.cx.moves(&of) {
            return err(line, "its values have owners; go over them with loop and match");
        }
        let &id = self.cx.enum_ids.get("Option").unwrap();
        let some = self.cx.variant(id, "Some", line)?;
        let v = self.declare(".i", of.clone(), false, line);
        let x = te(TEK::Local(v), of, line);
        let mut step = vec![];
        let y = self.apply("follow", std::slice::from_ref(f), vec![Item::One(x.clone())], line, &mut step)?;
        let y = self.fit(y, &at.ty)?;
        step.push(TS::Set(at.clone(), y));
        let mut b = vec![];
        if let Some(on) = on {
            let no = te(TEK::Int(0), Ty::Bool, line);
            b.push(TS::Set(on.clone(), te(TEK::Int(1), Ty::Bool, line)));
            step.insert(0, TS::Set(on.clone(), no));
            step = vec![TS::If(on, step, vec![])];
        }
        then(self, x, &mut b)?;
        self.behind.extend(step);
        body.push(TS::MatchE(at.clone(), vec![(vec![some as i64], vec![(v, 0)], b)], vec![TS::Break], false));
        Ok(())
    }
    /// The steps from here on, for one value; `pre` goes before the loop.
    fn rest(&mut self, item: Item, steps: &[Step], end: End, pre: &mut Vec<TS>, body: &mut Vec<TS>) -> Res<()> {
        let Some((n, args, line)) = steps.first() else { return end(self, item, body) };
        let (line, more) = (*line, &steps[1..]);
        match *n {
            "map" => {
                let x = self.apply(n, args, vec![item], line, body)?;
                if self.res(&x.ty) == Ty::Void {
                    return err(line, "what map gets must give a value");
                }
                let x = self.one(x, body);
                self.rest(Item::One(x), more, end, pre, body)
            }
            "filter" => {
                let c = self.apply(n, args, vec![item.clone()], line, body)?;
                if !self.unify(&c.ty, &Ty::Bool) {
                    return err(line, "what filter gets must give a bool");
                }
                let mut b = vec![];
                let was = std::mem::replace(&mut self.sieved, true);
                self.rest(item, more, end, pre, &mut b)?;
                self.sieved = was;
                body.push(TS::If(c, b, vec![]));
                Ok(())
            }
            "enumerate" => {
                self.empty(n, args, line)?;
                let c = self.hidden(num(0, line), pre);
                let i = self.hidden_const(c.clone(), body);
                body.push(TS::Set(c.clone(), self.math(BinOp::Add, &c, &num(1, line))?));
                self.rest(Item::Two(Box::new(Item::One(i)), Box::new(item)), more, end, pre, body)
            }
            "zip" => {
                let c = self.other(args, line, pre)?;
                if c.src.asked() {
                    // Only the turns that a filter lets come here go on.
                    let on = if self.sieved && matches!(c.src, Src::Follow(..)) { Some(self.hidden(te(TEK::Int(0), Ty::Bool, line), pre)) } else { None };
                    return self.pull(&c.src, on, line, &mut |s, x, b| s.rest(Item::Two(Box::new(item.clone()), Box::new(Item::One(x))), more, end, pre, b), body);
                }
                let n = self.length(&c, pre)?;
                let plain = matches!(c.src, Src::Range(..)) && c.by == 1;
                let w = self.start(&c, if plain { None } else { n }, true, pre)?;
                body.push(TS::If(w.more.unwrap(), vec![], vec![TS::Break]));
                body.extend(w.front);
                let x = self.hidden_const(w.item, body);
                body.extend(w.step);
                self.rest(Item::Two(Box::new(item), Box::new(Item::One(x))), more, end, pre, body)
            }
            "follow" => err(line, FOLLOW),
            _ => err(line, format!("{n} belongs right behind a range, an array, a slice or a list")),
        }
    }
    /// The pointer that goes along there, for who names it.
    fn shows(&mut self, p: TE, t: &Rc<Ty>, places: u8) -> TE {
        let ty = Ty::Lent(t.clone(), places == 2);
        if let TEK::Local(v) = p.k {
            self.vars[v].ty = ty.clone();
            self.vars[v].walks = true
        }
        TE { ty, ..p }
    }
    /// In a variable that does not change.
    fn hidden_const(&mut self, e: TE, out: &mut Vec<TS>) -> TE {
        let (ty, line) = (e.ty.clone(), e.line);
        let v = self.declare(".v", ty.clone(), false, line);
        let me = te(TEK::Local(v), ty, line);
        out.push(TS::Init(me.clone(), e));
        me
    }
    fn one(&mut self, e: TE, out: &mut Vec<TS>) -> TE {
        match e.k {
            TEK::Int(_) => e,
            TEK::Local(v) if !self.vars[v].is_mutable() => e,
            _ => self.hidden_const(e, out),
        }
    }
    /// The body of a closure in place, or a call of a function.
    fn apply(&mut self, n: &str, args: &[Expr], items: Vec<Item>, line: u32, out: &mut Vec<TS>) -> Res<TE> {
        let [f] = args else { return err(line, format!("{n} takes one closure or function")) };
        self.body(n, f, items, line, out)
    }
    fn body(&mut self, n: &str, f: &Expr, items: Vec<Item>, line: u32, out: &mut Vec<TS>) -> Res<TE> {
        let EK::Closure(names, body, short) = &f.k else {
            let mut args = vec![];
            for (k, i) in items.into_iter().enumerate() {
                let name = format!(".a{k}");
                self.bind(&Pat::Name(name.clone()), i, line, out)?;
                args.push(Expr { k: EK::Name(name), line })
            }
            let k = match &f.k {
                EK::Name(n) => EK::Call(n.clone(), args),
                _ => EK::CallP(Box::new(f.clone()), args),
            };
            return self.expr(&Expr { k, line });
        };
        if names.len() != items.len() {
            return err(f.line, format!("{n} gives its closure {} value{}, this one names {}", items.len(), if items.len() == 1 { "" } else { "s" }, names.len()));
        }
        self.scope.push(vec![]);
        let old = self.vars.len();
        for (p, i) in names.iter().zip(items) {
            self.bind(p, i, line, out)?
        }
        let r = if *short {
            let SK::Expr(x) = &body[0].k else { unreachable!() };
            self.expr(x)?
        } else {
            let Some((last, b)) = body.split_last() else {
                return err(f.line, "in a chain a closure ends with its value");
            };
            let x = &match &last.k {
                SK::Return(Some(x)) | SK::Expr(x) => x.clone(),
                SK::If(..) | SK::Match(..) | SK::Block(_) | SK::Unsafe(_) | SK::Loop(_) => Expr { k: EK::Stmt(Box::new(last.clone())), line: last.line },
                _ => return err(last.line, "in a chain a closure ends with its value"),
            };
            let was = std::mem::replace(&mut self.chained, true);
            let loops = std::mem::take(&mut self.loops);
            for s in b {
                self.stmt(s, out)?
            }
            (self.chained, self.loops) = (was, loops);
            let x = self.expr(x)?;
            self.one(x, out)
        };
        // What the turn has at hand goes on behind the closure.
        self.scope.last_mut().unwrap().retain(|x| x.1 >= old);
        self.end_scope(out);
        Ok(r)
    }
    /// Two values as a pair.
    fn whole(&mut self, item: Item, line: u32, out: &mut Vec<TS>) -> Res<TE> {
        let (a, b) = match item {
            Item::One(e) => return Ok(e),
            Item::Two(a, b) => (*a, *b),
        };
        self.scope.push(vec![]);
        self.bind(&Pat::Name(".x".into()), a, line, out)?;
        self.bind(&Pat::Name(".y".into()), b, line, out)?;
        let name = |n: &str| Expr { k: EK::Name(n.into()), line };
        let t = self.expr(&Expr { k: EK::Call(crate::tuple(2), vec![name(".x"), name(".y")]), line });
        self.scope.pop();
        t
    }
    fn bind(&mut self, p: &Pat, item: Item, line: u32, out: &mut Vec<TS>) -> Res<()> {
        match (p, item) {
            (Pat::Name(n), _) if n == "_" => (),
            (Pat::Mut(n), _) => return err(line, format!("'{n}' of a chain or a loop does not change; put it in a variable of your own")),
            (Pat::Name(n), Item::One(e)) => {
                let e = self.one(e, out);
                let e = if matches!(e.k, TEK::Local(_)) { e } else { self.hidden_const(e, out) };
                let TEK::Local(v) = e.k else { unreachable!() };
                if self.vars[v].kind != Kind::Named && !n.starts_with('.') {
                    self.vars[v].name = n.clone();
                    self.vars[v].kind = Kind::Named
                }
                self.scope.last_mut().unwrap().push((n.clone(), v))
            }
            (Pat::Name(n), two @ Item::Two(..)) => {
                let t = self.whole(two, line, out)?;
                let t = self.hidden_const(t, out);
                self.bind(&Pat::Name(n.clone()), Item::One(t), line, out)?
            }
            (Pat::Both(v), Item::Two(a, b)) => {
                let [x, y] = &v[..] else { return err(line, format!("there are 2 values here, not {}", v.len())) };
                self.bind(x, *a, line, out)?;
                self.bind(y, *b, line, out)?
            }
            (Pat::Both(v), Item::One(e)) => {
                self.scope.push(vec![]);
                self.bind(&Pat::Name(".q".into()), Item::One(e), line, out)?;
                let mut parts = vec![];
                for k in 0..v.len() {
                    let q = Expr { k: EK::Name(".q".into()), line };
                    parts.push(self.expr(&Expr { k: EK::Field(Box::new(q), k.to_string()), line })?)
                }
                self.scope.pop();
                for (p, x) in v.iter().zip(parts) {
                    self.bind(p, Item::One(x), line, out)?
                }
            }
        }
        Ok(())
    }
    /// `for pattern in chain { ... }`
    pub(crate) fn for_chain(&mut self, p: &Pat, e: &Expr, b: &ast::Block, line: u32, out: &mut Vec<TS>) -> Res<()> {
        let (base, v) = steps(e);
        let done = self.chain(&base, &v, &mut |s, item, body| {
            s.scope.push(vec![]);
            s.bind(p, item, line, body)?;
            let b = s.loop_block(b)?;
            s.scope.pop();
            body.extend(b);
            Ok(())
        }, out)?;
        if done { Ok(()) } else { err(line, "'for' goes over a range, an array, a slice, a list or a struct with a 'next'") }
    }
    /// A chain with an end, as a value.
    pub(crate) fn chain_value(&mut self, r: &Expr, n: &str, args: &[Expr], line: u32) -> Res<Option<TE>> {
        let (base, v) = steps(r);
        if !self.starts(&base, v.first().map_or(n, |s| s.0)) {
            return Ok(None);
        }
        if STEPS.contains(&n) {
            if n == "follow" && (!v.is_empty() || self.is_source(&base)) {
                return err(line, FOLLOW);
            }
            return err(line, "a chain is no value of its own: go over it with 'for', or end it with sum, count, fold, any, all, find or position");
        }
        let mut out = vec![];
        self.scope.push(vec![]);
        let mut acc: Option<TE> = None;
        match n {
            "count" => acc = Some(self.hidden(num(0, line), &mut out)),
            "any" | "all" => acc = Some(self.hidden(te(TEK::Int((n == "all") as i64), Ty::Bool, line), &mut out)),
            "fold" if args.len() != 2 => return err(line, "fold takes a first value and a closure"),
            _ => (),
        }
        if matches!(n, "sum" | "count") {
            self.empty(n, args, line)?
        }
        // The sum starts before the loop, but its type comes from inside; the first value of a
        // fold is worked out behind what the chain goes over.
        let mut first = vec![];
        self.chain(&base, &v, &mut |s, item, body| {
            let set = |a: &TE, v: i64| vec![TS::Set(a.clone(), te(TEK::Int(v), Ty::Bool, line)), TS::Break];
            match n {
                "count" => {
                    let a = acc.clone().unwrap();
                    body.push(TS::Set(a.clone(), s.math(BinOp::Add, &a, &num(1, line))?))
                }
                "sum" => {
                    let Item::One(x) = item else { return err(line, "sum adds numbers; pick one with map first") };
                    s.need_int(&x)?;
                    // Bytes are added as words.
                    let (ty, x) = match s.res(&x.ty) {
                        Ty::U8 => (Ty::U16, te(TEK::Cast(Box::new(x)), Ty::U16, line)),
                        Ty::I8 => (Ty::I16, te(TEK::Cast(Box::new(x)), Ty::I16, line)),
                        t => (t, x),
                    };
                    let v = s.declare(".t", ty.clone(), true, line);
                    let a = te(TEK::Local(v), ty, line);
                    body.push(TS::Set(a.clone(), s.bin(BinOp::Add, a.clone(), x, line)?));
                    acc = Some(a)
                }
                "fold" => {
                    let x = s.expr(&args[0])?;
                    let a = s.hidden(x, &mut first);
                    acc = Some(a.clone());
                    let x = s.body(n, &args[1], vec![Item::One(a.clone()), item], line, body)?;
                    let x = s.fit(x, &a.ty)?;
                    body.push(TS::Set(a, x))
                }
                "find" | "position" => {
                    let i = if n == "position" { Some(s.hidden(num(0, line), &mut first)) } else { None };
                    let c = s.apply(n, args, vec![item.clone()], line, body)?;
                    if !s.unify(&c.ty, &Ty::Bool) {
                        return err(line, format!("what {n} gets must give a bool"));
                    }
                    let mut b = vec![];
                    let x = match &i {
                        Some(i) => i.clone(),
                        None => s.whole(item, line, &mut b)?,
                    };
                    let &id = s.cx.enum_ids.get("Option").unwrap();
                    let (none, some) = (s.cx.variant(id, "None", line)?, s.cx.variant(id, "Some", line)?);
                    let ty = Ty::Enum(id, Rc::new(vec![x.ty.clone()]));
                    let a = s.hidden(te(TEK::Make(Some(none), vec![]), ty.clone(), line), &mut first);
                    b.extend([TS::Set(a.clone(), te(TEK::Make(Some(some), vec![x]), ty, line)), TS::Break]);
                    body.push(TS::If(c, b, vec![]));
                    if let Some(i) = i {
                        body.push(TS::Set(i.clone(), s.math(BinOp::Add, &i, &num(1, line))?))
                    }
                    acc = Some(a)
                }
                _ => {
                    let a = acc.clone().unwrap();
                    let c = s.apply(n, args, vec![item], line, body)?;
                    if !s.unify(&c.ty, &Ty::Bool) {
                        return err(line, format!("what {n} gets must give a bool"));
                    }
                    body.push(if n == "any" { TS::If(c, set(&a, 1), vec![]) } else { TS::If(c, vec![], set(&a, 0)) })
                }
            }
            Ok(())
        }, &mut out)?;
        self.scope.pop();
        let acc = acc.unwrap();
        if n == "sum" {
            first.push(TS::Init(acc.clone(), te(TEK::Int(0), acc.ty.clone(), line)))
        }
        let at = out.len() - 1;
        out.splice(at..at, first);
        let ty = acc.ty.clone();
        Ok(Some(te(TEK::Do(out, Box::new(acc)), ty, line)))
    }
}
/// Only values are worked out there.
fn quiet(b: &[TS]) -> bool {
    b.iter().all(|s| matches!(s, TS::Init(_, e) if !e.acts()))
}
