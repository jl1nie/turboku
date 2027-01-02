//! The eight rules (docs/LANGUAGE.md 26), in the form in which they are proven: this file says what
//! `verify/core/KuCore/Judge.lean` says, in the same order and with the same names.
//!
//! One function at a time, forward over its events. Of another function only its type is read. What is known of a
//! variable is where it may look (`St::Has`). What ends that is the same everywhere: who looks at something that
//! goes, changes or is given away is `Gone`, and whoever is `Gone` cannot be used. So nobody has to know who is
//! used later.
//!
//! What is different from the proof: the ways meet where the events say, a field is one step, and a mistake has a
//! place and a text.
use super::own::Plan;
use super::trace::{Code, Do, Ev, Part, Place, Root as At0, Step, Trace, Who};
use super::types::{deep, drops, loose, numbers, plain, stores};
use crate::ir::V;
use crate::sema::{FnCx, FnTy, Kind, Ty};
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::rc::Rc;

/// Where a reference may lead.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum At {
    /// To this variable.
    Loc(V),
    /// To what this parameter leads to.
    Par(V),
    /// To what lies behind that, however far.
    Past(V),
    /// To a global variable, a node or a text.
    Stat,
}
/// `deep`: to something with references in it, or that is not known.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Root {
    at: At,
    deep: bool,
}
const STAT: Root = Root { at: At::Stat, deep: false };
/// Variable `x`, from there on this way, is lent: to be changed, if `change`. The line is for the text of a mistake.
#[derive(Clone, PartialEq, Debug)]
struct Loan {
    x: V,
    way: Rc<[Step]>,
    change: bool,
    line: u32,
}
/// Why it cannot be used any more.
#[derive(PartialEq, Debug)]
struct Why {
    line: u32,
    text: String,
}
/// What is known of a value.
#[derive(Clone, PartialEq, Debug, Default)]
struct Has {
    rs: Vec<Root>,
    ls: Vec<Loan>,
}
#[derive(Clone, PartialEq, Debug)]
enum St {
    /// What it looks at is not there any more, or has changed: only the numbers in it can be read.
    Gone(Rc<Why>),
    Has(Has),
}
/// Who is not in it has no value: none yet, or it was given away. Nobody uses that one then (`own`), so where ways
/// meet it is what it is on the others.
type Ctx = BTreeMap<V, St>;

/// A value on its way, as long as others are worked out beside it.
const PARTS: V = V::MAX;

fn flat(rs: &[Root]) -> Vec<Root> {
    rs.iter().map(|r| Root { deep: false, ..*r }).collect()
}
fn add<T: PartialEq>(to: &mut Vec<T>, more: impl IntoIterator<Item = T>) -> bool {
    let n = to.len();
    for x in more {
        if !to.contains(&x) {
            to.push(x)
        }
    }
    to.len() > n
}

/// A place, as it is known.
#[derive(Clone)]
struct Pi {
    ty: Ty,
    rs: Vec<Root>,
    /// It can be written by this way.
    w: bool,
    /// The variable and the way to it.
    x: Option<V>,
    way: Vec<Step>,
    /// The loans of the references on the way.
    ls: Vec<Loan>,
    /// There is an `&` on the way: then the variable is not needed any more.
    free: bool,
    /// Since the last reference the way goes into an enum or a list with more than integers.
    shut: bool,
}
impl Pi {
    /// No reference is on the way.
    fn own(&self) -> bool {
        self.x.is_some() && !self.way.contains(&Step::To)
    }
    /// Rule 3: a reference into an enum or a list is made only where nobody else can put another one.
    fn lends(&self) -> bool {
        !self.shut || self.own()
    }
}
/// What an argument leads to.
struct Arg {
    ty: Ty,
    d: Vec<Root>,
    /// What lies behind that.
    b: Vec<Root>,
    ls: Vec<Loan>,
    /// Those of what can be found there.
    ks: Vec<Loan>,
}
/// Something of `way` is something of the lent part. What is put into a reference does not change what that led to.
fn meets(deep: bool, lent: &[Step], way: &[Step]) -> bool {
    for (x, y) in lent.iter().zip(way) {
        let apart = match (x, y) {
            (Step::Part(a, b), Step::Part(c, d)) => b <= c || d <= a,
            (Step::In(k, x), Step::In(n, y)) => k != n || x != y,
            (Step::Part(..) | Step::Elem | Step::To | Step::In(..), _) => false,
        };
        if apart {
            return false;
        }
    }
    lent.len() <= way.len() || deep || !lent[way.len()..].contains(&Step::To)
}
/// The reference that was there is another one now: what was lent by way of it is not lent by this variable any more.
fn over(x: Option<V>, way: &[Step], ls: &mut Vec<Loan>) {
    if !way.contains(&Step::Elem) {
        ls.retain(|l| !(Some(l.x) == x && l.way.starts_with(way) && l.way[way.len()..].contains(&Step::To)))
    }
}

struct Judge<'a, 'b> {
    f: &'a FnCx<'b>,
    t: &'a Trace,
    level: usize,
    /// The variables from outside of a closure: whether it has the variable itself, and may change it.
    around: BTreeMap<V, (bool, bool)>,
    /// Those of all closures of the function.
    caught: &'a [BTreeMap<V, (bool, bool)>],
    /// What the compiler made to walk over something, or to find a place once: a reference, though its type is that of
    /// a pointer.
    refs: HashMap<V, Ty>,
    me: usize,
    line: Cell<u32>,
    /// The event at hand has no line.
    quiet: Cell<bool>,
    /// Mistakes are told in the last walk only.
    tells: bool,
    said: RefCell<HashSet<(u32, String)>>,
}
impl Judge<'_, '_> {
    fn tell(&self, line: u32, text: String) {
        if self.tells && self.said.borrow_mut().insert((line, text.clone())) {
            self.f.cx.view(line, text)
        }
    }
    fn wrong(&self, text: String) {
        self.tell(self.line.get(), text)
    }
    fn name(&self, v: V) -> String {
        match self.f.vars.get(v) {
            Some(x) if matches!(x.kind, Kind::Named | Kind::Walks) => format!("'{}'", x.name.trim_end_matches("$p")),
            _ => "a value on its way".to_string(),
        }
    }
    fn plain(&self, t: &Ty) -> bool {
        plain(self.f.cx, t)
    }

    // What is known

    /// Where a value of this type leads.
    fn of_val(&self, t: &Ty, rs: Vec<Root>) -> Vec<Root> {
        if self.plain(t) {
            vec![]
        } else if !deep(self.f.cx, t) {
            flat(&rs)
        } else if stores(self.f.cx, t) {
            rs
        } else {
            rs.into_iter().map(|r| if r.at == At::Stat { STAT } else { r }).collect()
        }
    }
    /// The roots of a place of this type.
    fn of_place(&self, t: &Ty, rs: Vec<Root>) -> Vec<Root> {
        if self.plain(t) { flat(&rs) } else { rs.into_iter().filter(|r| r.deep || r.at == At::Stat).collect() }
    }
    /// What `v` has. That it cannot be used any more is told here.
    fn has(&self, s: &Ctx, v: V) -> Has {
        match s.get(&v) {
            Some(St::Has(h)) => h.clone(),
            Some(St::Gone(w)) => {
                self.tell(w.line, w.text.clone());
                Has::default()
            }
            // That it has a value is what `own` sees to.
            None => Has::default(),
        }
    }
    /// What the references in such a place lead to.
    fn conts(&self, s: &Ctx, rs: &[Root]) -> Vec<Root> {
        let mut out = vec![];
        for r in rs.iter().filter(|r| r.deep || r.at == At::Stat) {
            match r.at {
                At::Loc(y) => _ = add(&mut out, self.has(s, y).rs),
                At::Par(p) | At::Past(p) => _ = add(&mut out, [Root { at: At::Past(p), deep: true }, STAT]),
                At::Stat => _ = add(&mut out, [*r]),
            }
        }
        out
    }
    fn loans_at(&self, s: &Ctx, rs: &[Root]) -> Vec<Loan> {
        let mut out = vec![];
        for r in rs {
            if let At::Loc(y) = r.at && let Some(St::Has(h)) = s.get(&y) {
                add(&mut out, h.ls.iter().cloned());
            }
        }
        out
    }
    /// Variables that it leads to have a value, as far as numbers go.
    fn filled(&self, s: &Ctx, rs: &[Root]) {
        for r in rs {
            if let At::Loc(y) = r.at && !s.contains_key(&y) {
                self.has(s, y);
            }
        }
    }

    // Places

    /// Any place in global variables or nodes, and where a pointer leads: who follows that answers for it.
    fn stat(&self, t: &Ty) -> Pi {
        Pi { ty: t.clone(), rs: self.of_place(t, vec![Root { at: At::Stat, deep: true }]), w: true, x: None, way: vec![], ls: vec![], free: true, shut: false }
    }
    fn place(&self, s: &mut Ctx, p: &Place) -> Pi {
        let first = p.way.first().map_or(&p.ty, |w| &w.1);
        let first = if let At0::Var(v) = p.root { self.refs.get(&v).unwrap_or(first) } else { first };
        let mut i = match p.root {
            At0::Global(_) => self.stat(first),
            At0::Var(v) => {
                let mut i = Pi { ty: first.clone(), rs: self.of_place(first, vec![Root { at: At::Loc(v), deep: true }]), w: true, x: Some(v), way: vec![], ls: vec![], free: false, shut: false };
                // What is outside of a closure is where a parameter of it leads.
                if let Some((true, change)) = self.around.get(&v) {
                    let h = self.has(s, v);
                    i = Pi { rs: self.of_place(first, h.rs), w: *change, way: vec![Step::To], ls: h.ls, free: !change, ..i }
                }
                i
            }
        };
        // Whether the next element is one of a slice, whose type is that of an element already.
        let mut cut = false;
        for (n, (step, of)) in p.way.iter().enumerate() {
            let of = if let At0::Var(v) = p.root && n == 0 { self.refs.get(&v).unwrap_or(of) } else { of };
            let to = p.way.get(n + 1).map_or(&p.ty, |w| &w.1);
            match (step, of) {
                (Step::To, Ty::Ptr(_) | Ty::Ref(_)) => {
                    // Where it leads is read.
                    self.conts(s, &i.rs);
                    self.touch(s, i.x, &i.way, false, true);
                    i = self.stat(to)
                }
                (Step::To, Ty::Lent(_, m) | Ty::Slice(_, m)) => {
                    i.ls.extend(self.loans_at(s, &i.rs));
                    i.rs = self.of_place(to, self.conts(s, &i.rs));
                    i.w &= m;
                    i.free |= !m;
                    i.shut = false;
                    i.way.push(Step::To)
                }
                // A node stays the variant that it is.
                (Step::In(..), _) if self.f.cx.node(of) => i = self.stat(to),
                (step, _) => {
                    if !cut && (matches!(step, Step::Elem) || matches!(to, Ty::Arr(..))) && let Ty::List(_, e) = of {
                        self.filled(s, &i.rs);
                        i.shut |= !numbers(self.f.cx, e)
                    }
                    if let Step::In(..) = step {
                        self.filled(s, &i.rs);
                        i.shut |= !loose(self.f.cx, of)
                    }
                    i.rs = self.of_place(to, i.rs);
                    // How many there are goes with all of them.
                    if !matches!((step, of), (Step::Part(..), Ty::List(..))) {
                        i.way.push(*step)
                    }
                }
            }
            cut = *step == Step::To && matches!(of, Ty::Slice(..) | Ty::Ptr(_));
            i.ty = to.clone()
        }
        i
    }
    /// What the value in a place has.
    fn value_of(&self, s: &Ctx, i: &Pi, t: &Ty) -> Has {
        if self.plain(t) {
            self.filled(s, &i.rs);
            return Has::default();
        }
        let rs = self.of_val(t, self.conts(s, &i.rs));
        Has { rs, ls: self.loans_at(s, &i.rs) }
    }

    // Two ways to one thing do not meet

    /// Something is used: to be changed, if `w`. Whoever looks there and may not is gone.
    fn touch(&self, s: &mut Ctx, x: Option<V>, way: &[Step], w: bool, deep: bool) {
        let Some(x) = x else { return };
        for (v, st) in s.iter_mut() {
            let St::Has(h) = st else { continue };
            if let Some(l) = h.ls.iter().find(|l| l.x == x && (w || l.change) && meets(deep, &l.way, way)) {
                let (does, how) = (if w { "changes" } else { "is looked at" }, if l.change { "changed" } else { "looked at" });
                let who = self.name(*v);
                let text = format!("{} {does}, but {who} from line {} is used later, by which it is {how}", self.lent(l), l.line);
                *st = St::Gone(Rc::new(Why { line: self.line.get(), text }))
            }
        }
    }
    fn lent(&self, l: &Loan) -> String {
        if l.way.contains(&Step::To) && !matches!(self.around.get(&l.x), Some((true, _))) { format!("what {} leads to", self.name(l.x)) } else { self.name(l.x) }
    }
    /// It is given away: then it has no value any more.
    fn given(&self, s: &mut Ctx, v: V) {
        self.touch(s, Some(v), &[], true, true);
        s.remove(&v);
    }
    /// No type on the way makes more of a view to read: what may be put where it leads was not asked then.
    fn fits(&self, from: &Ty, to: &Ty) {
        if let (Ty::Slice(_, false) | Ty::Lent(_, false), Ty::Slice(_, true) | Ty::Lent(_, true)) = (from, to) {
            self.to_read()
        }
    }
    /// Only by a way that lets one write something changes, or is lent to be changed.
    fn written(&self, i: &Pi) {
        if !i.w {
            self.to_read()
        }
    }
    fn to_read(&self) {
        self.wrong("this is only a view to read; to write through it takes a []mut or &mut where it is made".to_string())
    }
    /// The value of a variable: a copy, or the variable is gone.
    fn take(&self, s: &mut Ctx, v: V, t: &Ty) -> Has {
        let h = self.has(s, v);
        let h = Has { rs: self.of_val(t, h.rs), ls: h.ls };
        if self.f.cx.moves(t) { self.given(s, v) } else { self.touch(s, Some(v), &[], false, true) }
        h
    }
    /// Who looks at the place has these loans.
    fn loans_of(&self, i: &Pi, change: bool, line: u32) -> Vec<Loan> {
        let mut l: Vec<Loan> = i.x.iter().filter(|_| !i.free).map(|x| Loan { x: *x, way: i.way[..].into(), change, line }).collect();
        l.extend(i.ls.iter().cloned());
        l
    }
    /// `&place`, `&mut place`, `place[..]`, and a name with `ref`. `t`: what comes out.
    fn lend(&self, s: &mut Ctx, p: &Place, t: &Ty, change: bool) -> (Pi, Has) {
        let mut i = self.place(s, p);
        if let (Ty::Slice(..), Ty::List(_, e)) = (t, &p.ty) {
            i.shut |= !numbers(self.f.cx, e)
        }
        if change {
            self.written(&i)
        }
        if !i.lends() {
            self.wrong("this would lead into an enum or a list that is not in a variable of this function; take a copy, and put the changed value back".to_string())
        }
        // A pointer is nothing that anybody follows.
        let h = if let Ty::Ptr(_) = t { Has::default() } else { Has { rs: self.of_val(t, i.rs.clone()), ls: self.loans_of(&i, change, self.line.get()) } };
        (i, h)
    }

    // Where a value goes

    /// Where it may be kept, for the text.
    fn to(&self, at: At) -> String {
        match at {
            At::Stat => "a global".to_string(),
            At::Loc(v) => self.name(v),
            At::Par(p) | At::Past(p) => format!("what {} leads to", self.name(p)),
        }
    }
    /// What goes to where `r` leads stays there: behind a parameter only what was there already, and what stays anyway.
    fn keeps(&self, rs: &[Root], r: &Root, who: Option<&str>) {
        let fits = |x: &Root| match r.at {
            At::Loc(_) => true,
            At::Par(p) | At::Past(p) => *x == STAT || x.at == At::Past(p) && !matches!(self.t.types[p], Ty::Clo(_)),
            At::Stat => x.at == At::Stat,
        };
        if !r.deep {
            return;
        }
        for x in rs.iter().filter(|x| !fits(x)) {
            let to = who.map_or_else(|| self.to(r.at), str::to_string);
            self.wrong(match (x.at, r.at) {
                (_, At::Par(p) | At::Past(p)) if self.around.contains_key(&p) => format!("a closure cannot put a view of {} into {}, which is a variable from outside of it", self.to(x.at), self.name(p)),
                (At::Loc(v), _) => format!("{to} would keep a view of {}, which is gone after the return", self.name(v)),
                (at, _) => format!("{to} would keep a view of {}, and nobody said that it lives long enough", self.to(at)),
            })
        }
    }
    fn add_to(&self, s: &mut Ctx, h: &Has, to: &[Root]) {
        for r in to.iter().filter(|r| r.deep) {
            if let At::Loc(y) = r.at && let Some(St::Has(q)) = s.get_mut(&y) {
                add(&mut q.rs, h.rs.iter().copied());
                add(&mut q.ls, h.ls.iter().cloned());
            }
        }
    }
    /// A value is put into a place.
    fn put(&self, s: &mut Ctx, i: &Pi, p: &Place, mut h: Has, deep: bool) {
        let (all, t) = (p.all_of(), &p.ty);
        self.written(i);
        // What is put there must not look at what is there now.
        if let Some(l) = h.ls.iter().find(|l| Some(l.x) == i.x && meets(deep, &l.way, &i.way)).filter(|_| !self.plain(t)) {
            self.wrong(format!("{} changes, but {} from line {} is used later, by which it is {}", self.lent(l), self.name(i.x.unwrap()), l.line, if l.change { "changed" } else { "looked at" }))
        }
        self.touch(s, i.x, &i.way, true, deep);
        for st in s.values_mut() {
            if let St::Has(q) = st {
                over(i.x, &i.way, &mut q.ls)
            }
        }
        over(i.x, &i.way, &mut h.ls);
        if let Some(v) = all.filter(|v| !matches!(self.around.get(v), Some((true, _)))) {
            s.insert(v, St::Has(h));
        } else if !self.plain(t) {
            let node = p.way.iter().any(|w| matches!(w, (Step::To, Ty::Ref(_)))).then_some("a node");
            i.rs.iter().for_each(|r| self.keeps(&h.rs, r, node));
            self.add_to(s, &h, &i.rs)
        }
    }

    // Calls

    /// All that lies behind these roots.
    fn behind(&self, s: &Ctx, mut b: Vec<Root>) -> Vec<Root> {
        loop {
            let c = self.conts(s, &b);
            if !add(&mut b, c) {
                return b;
            }
        }
    }
    fn arg(&self, s: &Ctx, ty: Ty, h: Has) -> Arg {
        if !deep(self.f.cx, &ty) {
            self.filled(s, &h.rs);
            return Arg { ty, d: h.rs, b: vec![], ls: h.ls, ks: vec![] };
        }
        let mut b = self.conts(s, &h.rs);
        add(&mut b, [STAT]);
        let b = self.behind(s, b);
        let all: Vec<Root> = h.rs.iter().chain(&b).copied().collect();
        self.filled(s, &all);
        let ks = self.loans_at(s, &all);
        let mut ls = h.ls;
        add(&mut ls, ks.iter().cloned());
        Arg { ty, d: h.rs, b, ls, ks }
    }
    /// A function of type `t` is called; `src`: into which of them the result leads.
    fn call(&self, s: &mut Ctx, types: &[Ty], ret: &Ty, src: &[usize], l: Vec<Has>) -> Has {
        let mut args: Vec<Arg> = types.iter().zip(&l).map(|(t, h)| self.arg(s, t.clone(), h.clone())).collect();
        // A closure puts nothing from one of its variables into another one: so each of them is an argument more.
        for (t, h) in types.iter().zip(&l) {
            if let Ty::Clo(_) = t {
                for r in h.rs.iter().filter(|r| r.deep && matches!(r.at, At::Loc(_) | At::Past(_))) {
                    args.push(self.arg(s, Ty::Lent(Rc::new(t.clone()), true), Has { rs: vec![*r], ls: h.ls.clone() }))
                }
            }
        }
        for a in args.iter().filter(|a| stores(self.f.cx, &a.ty) && !matches!(a.ty, Ty::Clo(_))) {
            let to: Vec<Root> = a.d.iter().chain(&a.b).copied().collect();
            to.iter().for_each(|r| self.keeps(&a.b, r, None));
            self.add_to(s, &Has { rs: a.b.clone(), ls: a.ks.clone() }, &to)
        }
        let mut out = Has { rs: vec![Root { at: At::Stat, deep: true }], ls: vec![] };
        for a in src.iter().map(|n| &args[*n]) {
            add(&mut out.rs, a.d.iter().chain(&a.b).copied());
            add(&mut out.ls, a.ls.iter().cloned());
        }
        Has { rs: self.of_val(ret, out.rs), ls: if self.plain(ret) { vec![] } else { out.ls } }
    }

    // What gives a value

    /// The value that is made from these goes to a place of type `t`.
    fn value(&self, s: &mut Ctx, v: V, parts: &[Part]) -> Has {
        let t = self.ty(v);
        let made = if let Some(Ty::Slice(_, m) | Ty::Lent(_, m)) = self.refs.get(&v) { Some(*m) } else { None };
        s.insert(PARTS, St::Has(Has::default()));
        for (n, p) in parts.iter().enumerate() {
            let h = match p {
                Part::New | Part::Code(Code::Fn(_)) | Part::Code(Code::Closure(_)) => continue,
                // A name for a place only lends what is there.
                Part::Take(p) if let (Some(change), Ty::Slice(to, _) | Ty::Lent(to, _)) = (made, &p.ty) && !matches!(p.all_of(), Some(v) if v >= self.f.vars.len()) => {
                    let (i, h) = self.lend(s, &p.clone().then(Step::To, to), t, change);
                    self.touch(s, i.x, &i.way, change, true);
                    h
                }
                Part::Take(p) => {
                    self.fits(p.all_of().map_or(&p.ty, |v| self.ty(v)), t);
                    self.get(s, p)
                }
                Part::Lend(p, change) => {
                    let change = made.unwrap_or(*change);
                    // Who only counts where something is does not look there.
                    if t.int() {
                        self.place(s, p);
                        continue;
                    }
                    let (i, h) = self.lend(s, p, t, change);
                    self.touch(s, i.x, &i.way, change, true);
                    h
                }
                Part::Uses(p, _) => {
                    let Some(Part::Code(Code::Closure(k))) = parts.last() else { unreachable!() };
                    let At0::Var(v) = p.root else { unreachable!() };
                    // It may use it at more than one place.
                    if parts[..n].iter().any(|q| matches!(q, Part::Uses(q, _) if q.root == p.root)) {
                        continue;
                    }
                    self.catches(s, p, self.caught[*k][&v])
                }
            };
            if let Some(St::Has(q)) = s.get_mut(&PARTS) {
                add(&mut q.rs, h.rs);
                add(&mut q.ls, h.ls);
            }
        }
        let h = self.has(s, PARTS);
        s.remove(&PARTS);
        if self.plain(t) { Has::default() } else { Has { rs: self.of_val(t, h.rs), ls: h.ls } }
    }
    /// Each variable from outside is lent to the closure; what is lent already is lent on.
    fn catches(&self, s: &mut Ctx, p: &Place, (whole, change): (bool, bool)) -> Has {
        let (p, t, change) = match &p.ty {
            Ty::Clo(_) => return self.get(s, p),
            Ty::Lent(t, m) | Ty::Slice(t, m) if !whole => {
                let change = change && *m;
                (p.clone().then(Step::To, t), if let Ty::Lent(..) = p.ty { Ty::Lent(t.clone(), change) } else { Ty::Slice(t.clone(), change) }, change)
            }
            t => (p.clone(), Ty::Lent(Rc::new(t.clone()), change), change),
        };
        let i = self.place(s, &p);
        self.touch(s, i.x, &i.way, change, true);
        Has { rs: self.of_val(&t, i.rs.clone()), ls: self.loans_of(&i, change, self.line.get()) }
    }
    /// What is in a place: a copy, or the thing itself.
    fn get(&self, s: &mut Ctx, p: &Place) -> Has {
        if let Some(v) = p.all_of().filter(|v| !matches!(self.around.get(v), Some((true, _)))) {
            return self.take(s, v, &p.ty);
        }
        let i = self.place(s, p);
        let h = self.value_of(s, &i, &p.ty);
        if self.f.cx.moves(&p.ty) && let Some(x) = i.x && i.own() {
            self.given(s, x)
        } else {
            self.touch(s, i.x, &i.way, false, true)
        }
        h
    }

    // Events

    /// This variable ends, or begins again: who looks at it is gone.
    fn pop(&self, s: &mut Ctx, v: V) {
        s.remove(&v);
        for (z, st) in s.iter_mut() {
            let St::Has(h) = st else { continue };
            if h.rs.iter().any(|r| r.at == At::Loc(v)) {
                let line = h.ls.iter().find(|l| l.x == v).map_or(self.line.get(), |l| l.line);
                *st = St::Gone(Rc::new(Why { line, text: format!("{} is gone where {} is still used", self.name(v), self.name(*z)) }))
            } else {
                h.ls.retain(|l| l.x != v)
            }
        }
    }
    /// It is cleaned up: who does that gets it as a whole.
    fn clean(&self, s: &mut Ctx, v: V) {
        if drops(self.f.cx, &self.t.types[v], &mut vec![]) {
            self.has(s, v);
        }
        let at = self.line.get();
        if self.quiet.get() {
            self.line.set(self.f.vars[v].line)
        }
        let way: Vec<V> = s.iter().filter(|(_, x)| matches!(x, St::Has(h) if !h.rs.iter().any(|r| r.at == At::Loc(v)))).map(|x| *x.0).collect();
        let mut rest: Ctx = way.iter().filter_map(|v| s.remove_entry(v)).collect();
        self.touch(&mut rest, Some(v), &[], true, true);
        s.append(&mut rest);
        self.pop(s, v);
        self.line.set(at)
    }
    fn ends(&self, s: &mut Ctx, of: &[V], gone: &[V]) {
        // Who is cleaned up last may not look at what has ended before.
        for v in gone.iter().filter(|v| !of.contains(v)) {
            self.clean(s, *v)
        }
        for v in of.iter().rev() {
            if gone.contains(v) {
                self.clean(s, *v)
            }
            self.pop(s, *v)
        }
    }
    fn ty(&self, v: V) -> &Ty {
        self.refs.get(&v).unwrap_or(&self.t.types[v])
    }
    fn event(&self, e: &Ev, s: &mut Ctx, gone: &[V]) {
        if e.line > 0 {
            self.line.set(e.line)
        }
        self.quiet.set(e.line == 0);
        match &e.what {
            Do::Join | Do::Either | Do::Head | Do::Out(_) | Do::Point(_) | Do::Drop(_) => gone.iter().for_each(|v| self.clean(s, *v)),
            Do::Begin(v) => {
                self.pop(s, *v);
                s.insert(*v, St::Has(Has::default()));
            }
            Do::Def(v, parts) => {
                let h = self.value(s, *v, parts);
                // A value on its way was there in the turn before, too.
                if *v >= self.f.vars.len() {
                    self.pop(s, *v)
                }
                s.insert(*v, St::Has(h));
            }
            Do::Put(p, v) => {
                self.fits(self.ty(*v), &p.ty);
                let h = self.take(s, *v, self.ty(*v));
                gone.iter().for_each(|v| self.clean_old(s, *v));
                // What walks over something goes on there.
                if p.all_of().is_some_and(|w| matches!(self.ty(w), Ty::Lent(..))) && matches!(self.ty(*v), Ty::Ptr(_)) {
                    return;
                }
                let i = self.place(s, p);
                self.put(s, &i, p, h, false)
            }
            Do::Swap(old, p, v) => {
                self.fits(self.ty(*v), &p.ty);
                let h = self.take(s, *v, self.ty(*v));
                let i = self.place(s, p);
                let was = self.value_of(s, &i, &p.ty);
                if let Some(l) = was.ls.iter().find(|l| Some(l.x) == i.x && meets(true, &l.way, &i.way)) {
                    self.wrong(format!("{} changes, but {} from line {} is used later, by which it is {}", self.lent(l), self.name(i.x.unwrap()), l.line, if l.change { "changed" } else { "looked at" }))
                }
                self.put(s, &i, p, h, true);
                self.pop(s, *old);
                s.insert(*old, St::Has(was));
            }
            Do::Fill(p, v) => {
                self.fits(self.ty(*v), &p.ty);
                self.place(s, p);
                let h = self.take(s, *v, self.ty(*v));
                self.keeps(&h.rs, &Root { at: At::Stat, deep: true }, Some("a node"))
            }
            Do::Look(p, true) => _ = self.get_look(s, p),
            Do::Look(p, false) | Do::Tag(p) => {
                let i = self.place(s, p);
                self.filled(s, &i.rs);
                self.touch(s, i.x, &i.way, false, matches!(e.what, Do::Tag(_)))
            }
            Do::Aim(p) => _ = self.place(s, p),
            Do::Change(p, more) => {
                let i = self.place(s, p);
                self.written(&i);
                self.filled(s, &i.rs);
                self.touch(s, i.x, &i.way, true, !more)
            }
            Do::Open(p, names, _) => {
                // All of them at once: they are of different parts.
                let whole = self.place(s, p);
                let mut was = s.clone();
                self.touch(s, whole.x, &whole.way, false, true);
                let mut all = vec![];
                for (v, part) in names {
                    all.push((*v, match part {
                        Part::Take(q) => {
                            let i = self.place(&mut was, q);
                            if self.f.cx.moves(&q.ty) && let Some(x) = i.x.filter(|_| i.own()) {
                                self.given(s, x)
                            }
                            self.value_of(&was, &i, &q.ty)
                        }
                        Part::Lend(q, change) => {
                            let (i, h) = self.lend(&mut was, q, self.ty(*v), *change);
                            self.touch(s, i.x, &i.way, *change, true);
                            h
                        }
                        Part::Uses(..) | Part::New | Part::Code(_) => unreachable!("a name for a part of a value"),
                    }))
                }
                for (v, h) in all {
                    s.insert(v, St::Has(h));
                }
            }
            Do::Call(r, who, args) => {
                let (kind, src): (Rc<FnTy>, _) = match who {
                    Who::Fn(f) => (self.f.cx.sigs[*f].clone(), self.f.cx.froms.get(*f).cloned().flatten()),
                    Who::Value(v) => {
                        let (Ty::Fn(t) | Ty::Clo(t)) = self.ty(*v) else { unreachable!() };
                        (t.clone(), None)
                    }
                };
                let first: Vec<V> = if let Who::Value(v) = who { vec![*v] } else { vec![] };
                let types: Vec<Ty> = first.iter().map(|v| self.ty(*v).clone()).chain(kind.params.iter().cloned()).collect();
                let l: Vec<Has> = first.iter().chain(args.iter().map(|a| &a.0)).zip(&types).map(|(v, t)| {
                    self.fits(self.ty(*v), t);
                    let h = self.take(s, *v, self.ty(*v));
                    if self.plain(t) { Has::default() } else { Has { rs: self.of_val(t, h.rs), ls: h.ls } }
                }).collect();
                let src = src.unwrap_or_else(|| if self.plain(&kind.ret) { vec![] } else { (0..types.len()).filter(|n| !self.plain(&types[*n])).collect() });
                let h = self.call(s, &types, &kind.ret, &src, l);
                self.pop(s, *r);
                s.insert(*r, St::Has(h));
            }
            Do::End(of) | Do::Turn(of) | Do::Fail(of) => self.ends(s, of, gone),
            Do::Return(v) => {
                if let Some(v) = v && self.level == 0 {
                    self.fits(self.ty(*v), &self.f.cx.sigs[self.me].ret)
                }
                let h = v.map(|v| self.take(s, v, self.ty(v)));
                for v in gone {
                    self.clean(s, *v)
                }
                let from = self.f.cx.froms[self.me].as_deref().unwrap_or(&[]);
                for r in h.iter().flat_map(|h| &h.rs) {
                    match r.at {
                        At::Loc(x) => self.wrong(format!("this leads to {}, which is gone after the return", self.name(x))),
                        At::Par(p) | At::Past(p) if self.level == 0 && !from.contains(&p) => self.wrong(format!("this leads into {}, which 'from' does not name", self.name(p))),
                        At::Par(_) | At::Past(_) | At::Stat => (),
                    }
                }
            }
        }
    }
    /// What was there is cleaned up before another value comes: the variable stays.
    fn clean_old(&self, s: &mut Ctx, v: V) {
        if drops(self.f.cx, self.ty(v), &mut vec![]) && s.contains_key(&v) {
            self.has(s, v);
            self.touch(s, Some(v), &[], true, true)
        }
    }
    /// Only looked at: nothing is given away.
    fn get_look(&self, s: &mut Ctx, p: &Place) -> Has {
        let i = self.place(s, p);
        let h = self.value_of(s, &i, &p.ty);
        self.touch(s, i.x, &i.way, false, true);
        h
    }

    // Where ways meet

    /// What is right on both ways; whether it is less than `a` was.
    fn join(a: &mut Ctx, b: &Ctx) -> bool {
        let mut less = false;
        for (v, y) in b {
            match (a.get_mut(v), y) {
                (None, y) => {
                    a.insert(*v, y.clone());
                    less = true
                }
                (Some(St::Gone(_)), _) => (),
                (Some(x), St::Gone(_)) => {
                    *x = y.clone();
                    less = true
                }
                (Some(St::Has(a)), St::Has(b)) => {
                    less |= add(&mut a.rs, b.rs.iter().copied());
                    less |= add(&mut a.ls, b.ls.iter().cloned())
                }
            }
        }
        less
    }
    /// What a function starts with.
    fn start(&self) -> Ctx {
        let main = self.level == 0 && self.f.cx.roots.contains(&self.me);
        let mut s = Ctx::new();
        for v in (0..self.f.vars.len()).filter(|v| self.f.vars[*v].param && self.f.vars[*v].level == self.level) {
            let at = if main { At::Stat } else { At::Par(v) };
            s.insert(v, St::Has(Has { rs: self.of_val(self.ty(v), vec![Root { at, deep: true }]), ls: vec![] }));
        }
        for (v, (whole, change)) in &self.around {
            let t = if *whole { Ty::Lent(Rc::new(self.ty(*v).clone()), *change) } else { self.ty(*v).clone() };
            s.insert(*v, St::Has(Has { rs: self.of_val(&t, vec![Root { at: At::Par(*v), deep: true }]), ls: vec![] }));
        }
        s
    }
}
/// Whether the closure has a variable from outside itself, and whether it changes it. What is lent already is lent
/// on, if it stays what it is.
fn catch(f: &FnCx, t: &Trace, uses: &Part) -> (V, (bool, bool)) {
    let Part::Uses(p, change) = uses else { unreachable!() };
    let At0::Var(v) = p.root else { unreachable!() };
    let all = |p: &Place| p.root == At0::Var(v) && !p.way.iter().any(|w| w.0 == Step::To);
    let refs = refs(f, t);
    let sets = |p: &Part, on: bool| matches!(p, Part::Lend(p, m) | Part::Uses(p, m) if (on || *m) && all(p));
    let set = t.evs.iter().any(|e| match &e.what {
        Do::Def(v, parts) => parts.iter().any(|p| sets(p, refs.get(v).is_some_and(changing))),
        Do::Open(_, names, _) => names.iter().any(|n| sets(&n.1, false)),
        Do::Put(p, _) | Do::Swap(_, p, _) | Do::Change(p, _) => all(p),
        Do::Join | Do::Either | Do::Head | Do::Out(_) | Do::Begin(_) | Do::Fill(..) | Do::Look(..) | Do::Aim(_) | Do::Tag(_) | Do::Call(..) | Do::Drop(_)
        | Do::End(_) | Do::Turn(_) | Do::Fail(_) | Do::Return(_) | Do::Point(_) => false,
    });
    let on = match f.res(&f.vars[v].ty) {
        Ty::Clo(_) => true,
        Ty::Lent(..) | Ty::Slice(..) => !set,
        _ => false,
    };
    (v, (!on, *change))
}
/// Something is changed by way of this.
pub(super) fn changing(t: &Ty) -> bool {
    matches!(t, Ty::Lent(_, true) | Ty::Slice(_, true))
}
/// The type of what the compiler made to find a place once, or to walk over something: a name for that place. It is
/// lent to be changed only if that is done by way of it. A slice on its way is to be changed if it goes where one is.
pub(super) fn refs(f: &FnCx, t: &Trace) -> HashMap<V, Ty> {
    let made = |v: V| f.vars.get(v).is_some_and(|x| !matches!(x.kind, Kind::Named));
    let way = |v: V| v >= f.vars.len();
    let mut of: HashMap<V, bool> = HashMap::new();
    for e in &t.evs {
        if let Do::Def(v, parts) = &e.what && (made(*v) || way(*v)) {
            match (&t.types[*v], &parts[..]) {
                (Ty::Ptr(_), [Part::Lend(..)]) if made(*v) => _ = of.insert(*v, false),
                (Ty::Slice(..) | Ty::Lent(..), [Part::Lend(..) | Part::Take(_)]) if made(*v) => _ = of.insert(*v, false),
                (Ty::Slice(_, m) | Ty::Lent(_, m), [Part::Lend(..)]) => _ = of.insert(*v, *m),
                // Nobody knows what a pointer leads to, nor that it may not change.
                (Ty::Slice(_, m), [Part::Take(p)]) if matches!(p.ty, Ty::Ptr(_)) => _ = of.insert(*v, *m),
                _ => (),
            }
        }
    }
    // One of these gets another one, or a step further.
    while let Some(v) = t.evs.iter().find_map(|e| match &e.what {
        Do::Def(v, parts) if matches!(t.types[*v], Ty::Ptr(_) | Ty::Slice(..) | Ty::Lent(..)) && (made(*v) || way(*v)) && !of.contains_key(v) => match &parts[..] {
            [Part::Take(p)] => p.all_of().filter(|w| of.contains_key(w)).map(|_| *v),
            _ => None,
        },
        _ => None,
    }) {
        of.insert(v, way(v) && matches!(t.types[v], Ty::Slice(_, true) | Ty::Lent(_, true)));
    }
    let root = |p: &Place| if let At0::Var(v) = p.root { Some(v) } else { None };
    loop {
        let more = RefCell::new(vec![]);
        let part = |p: &Part, to: Option<bool>| match p {
            Part::Lend(p, m) | Part::Uses(p, m) if to.unwrap_or(*m) => more.borrow_mut().extend(root(p)),
            Part::Take(p) if to == Some(true) || f.cx.solo(&p.ty) && to.is_none() => more.borrow_mut().extend(root(p)),
            Part::Lend(..) | Part::Uses(..) | Part::Take(_) | Part::New | Part::Code(_) => (),
        };
        for e in &t.evs {
            match &e.what {
                Do::Def(v, parts) => {
                    let to = of.get(v).copied().or_else(|| if let Ty::Slice(_, m) | Ty::Lent(_, m) = t.types[*v] { Some(m) } else { None });
                    parts.iter().for_each(|p| part(p, to))
                }
                Do::Open(_, names, _) => names.iter().for_each(|n| part(&n.1, None)),
                Do::Put(p, v) | Do::Swap(_, p, v) => {
                    more.borrow_mut().extend(root(p).filter(|_| !p.way.is_empty()));
                    if let Ty::Slice(_, true) | Ty::Lent(_, true) = p.ty {
                        more.borrow_mut().push(*v)
                    }
                }
                Do::Change(p, _) => more.borrow_mut().extend(root(p)),
                Do::Join | Do::Either | Do::Head | Do::Out(_) | Do::Begin(_) | Do::Fill(..) | Do::Look(..) | Do::Aim(_) | Do::Tag(_) | Do::Call(..) | Do::Drop(_)
                | Do::End(_) | Do::Turn(_) | Do::Fail(_) | Do::Return(_) | Do::Point(_) => (),
            }
        }
        let n = more.into_inner().into_iter().filter(|v| of.get(v) == Some(&false)).collect::<Vec<V>>();
        if n.is_empty() {
            break;
        }
        n.into_iter().for_each(|v| _ = of.insert(v, true))
    }
    of.into_iter().map(|(v, m)| (v, match &t.types[v] {
        Ty::Slice(t, _) => Ty::Slice(t.clone(), m),
        Ty::Lent(t, _) | Ty::Ptr(t) => Ty::Lent(t.clone(), m),
        _ => unreachable!(),
    })).collect()
}
/// A function and the closures in it. Each body is gone over until nothing is new, and once more to tell.
pub(crate) fn all(f: &FnCx, t: &[Trace], me: usize, plan: &Plan) {
    if f.cx.is_extern(me) {
        return;
    }
    let mut caught = vec![BTreeMap::new(); f.clos.len()];
    for e in t.iter().flat_map(|t| &t.evs) {
        if let Do::Def(_, parts) = &e.what && let Some(Part::Code(Code::Closure(k))) = parts.last() {
            caught[*k] = parts[..parts.len() - 1].iter().map(|p| catch(f, &t[*k + 1], p)).collect()
        }
    }
    for (level, body) in t.iter().enumerate() {
        let around = if level == 0 { BTreeMap::new() } else { caught[level - 1].clone() };
        let mut j = Judge { f, t: body, level, around, caught: &caught, refs: refs(f, body), me, line: Cell::new(0), quiet: Cell::new(false), tells: false, said: RefCell::default() };
        let gone = |i: usize| plan.bodies.get(level).map_or(&[][..], |b| &b[i].0);
        let n = body.evs.len();
        let mut from = vec![vec![]; n];
        for (i, e) in body.evs.iter().enumerate() {
            e.to.iter().for_each(|t| from[*t].push(i))
        }
        // What is known is kept only where ways meet.
        let meets: Vec<bool> = (0..n).map(|i| i == 0 || from[i][..] != [i - 1] || body.evs[i - 1].to.len() > 1).collect();
        let mut at: HashMap<usize, Ctx> = HashMap::from([(0, j.start())]);
        loop {
            let mut again = false;
            let mut s: Option<Ctx> = None;
            for (i, e) in body.evs.iter().enumerate() {
                if meets[i] {
                    s = at.get(&i).cloned()
                }
                let Some(s) = &mut s else { continue };
                j.event(e, s, gone(i));
                if j.tells && !f.cx.fn_name(me).contains('.') && std::env::var("KU_TRACE").is_ok() { let st: Vec<String> = s.iter().filter(|x| !matches!(x.1, St::Has(h) if h.rs.is_empty() && h.ls.is_empty())).map(|(v, x)| match x { St::Has(h) => format!("{}#{v}={:?}{:?}", j.name(*v), h.rs.iter().map(|r| format!("{:?}{}", r.at, if r.deep { "+" } else { "" })).collect::<Vec<_>>(), h.ls.iter().map(|l| format!("{}{:?}{}", l.x, l.way, if l.change { "!" } else { "" })).collect::<Vec<_>>()), St::Gone(w) => format!("{}#{v} GONE {}", j.name(*v), w.text) }).collect(); eprintln!("{level}:{i} L{} {} gone{:?}\n      {}", e.line, format!("{:?}", e.what).replace("ty: ", "").replace("Place ", "").replace("root: ", "").replace("way: ", "").replace("Void", "-"), gone(i), st.join("  ").replace('"', "")) } // DEBUG
                for to in e.to.iter().filter(|t| meets[**t]) {
                    let less = if let Some(a) = at.get_mut(to) { Judge::join(a, s) } else { at.insert(*to, s.clone()).is_none() };
                    again |= less && *to <= i
                }
            }
            if j.tells {
                break;
            }
            j.tells = !again
        }
    }
}
