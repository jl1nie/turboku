//! The eight rules (docs/LANGUAGE.md 26) for the small core, in the form in which they are proven: this file says what
//! `verify/core/KuCore/Judge.lean` says, in the same order and with the same names.
//!
//! Function by function. Of another function only its type is read: `&`, `&mut`, and `from`. What is known of a variable
//! is one set of places that it may look at (`St::Has`). What ends that is the same everywhere: who looks at something
//! that goes, changes, or is given away is `Gone`, and whoever is `Gone` cannot be used. So nobody has to know who is
//! used later.
//!
//! What is different from the proof: where it gives nothing, a mistake is written down here (`wrong`, with the number of
//! the rule), and it goes on as if that were right. What a type does not allow is no mistake in a program but one of
//! `unfold`, or of the checks before it: `odd`.
use super::lang::{Block, Exp, Fn, Op, Place, Prog, SIZE, Sig, Stmt, Ty, X};
use crate::sema::HELD;
use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::rc::Rc;

/// What a rule says against a program; rule 0: the core does not know this.
#[derive(Clone, PartialEq, Debug)]
pub(crate) struct Mistake {
    pub rule: u8,
    pub line: u32,
    pub text: String,
}

// ---- What a type says ----

impl Ty {
    /// There is no reference in it.
    fn plain(&self) -> bool {
        match self {
            Ty::Int(..) | Ty::Bool | Ty::Unit | Ty::Node(_) => true,
            Ty::Pair(a, b) | Ty::Alt(a, b) => a.plain() && b.plain(),
            Ty::Arr(_, t) | Ty::List(_, t) | Ty::Own(_, t) => t.plain(),
            Ty::Ref(..) | Ty::Slice(..) | Ty::Rec(_) => false,
            Ty::Fn(k, _) => !k,
        }
    }
    /// Behind a reference in it there are references.
    fn deep(&self) -> bool {
        match self {
            Ty::Int(..) | Ty::Bool | Ty::Unit | Ty::Node(_) => false,
            Ty::Pair(a, b) | Ty::Alt(a, b) => a.deep() || b.deep(),
            Ty::Arr(_, t) | Ty::List(_, t) | Ty::Own(_, t) => t.deep(),
            Ty::Ref(_, t) | Ty::Slice(_, t) => !t.plain(),
            Ty::Fn(k, _) => *k,
            Ty::Rec(_) => unreachable!("only a reference leads there"),
        }
    }
    /// It can be copied: there is no `&mut` and no `[]mut` in it, and nothing with an owner.
    pub fn copy(&self) -> bool {
        match self {
            Ty::Int(..) | Ty::Bool | Ty::Unit | Ty::Node(_) => true,
            Ty::Pair(a, b) | Ty::Alt(a, b) => a.copy() && b.copy(),
            Ty::Arr(_, t) | Ty::List(_, t) => t.copy(),
            Ty::Own(..) => false,
            Ty::Ref(m, _) | Ty::Slice(m, _) => !m,
            Ty::Fn(k, _) => !k,
            Ty::Rec(_) => unreachable!("only a reference leads there"),
        }
    }
    fn is_fn(&self) -> bool {
        matches!(self, Ty::Fn(..))
    }
    /// It stays in a variable when it is taken from there: it can be copied, or it is a closure, which is lent again.
    fn again(&self) -> bool {
        self.copy() || self.is_fn()
    }
    /// Whoever has it can put references where it leads.
    fn stores(&self) -> bool {
        match self {
            Ty::Int(..) | Ty::Bool | Ty::Unit | Ty::Node(_) => false,
            Ty::Pair(a, b) | Ty::Alt(a, b) => a.stores() || b.stores(),
            Ty::Arr(_, t) | Ty::List(_, t) | Ty::Own(_, t) => t.stores(),
            Ty::Ref(m, t) | Ty::Slice(m, t) => *m && !t.plain(),
            Ty::Fn(k, _) => *k,
            Ty::Rec(_) => unreachable!("only a reference leads there"),
        }
    }
    fn is_view(&self) -> bool {
        matches!(self, Ty::Ref(..) | Ty::Slice(..))
    }
    /// What a closure may have of one variable of outside: a reference, a slice, what it was given to call, or something
    /// that nobody can put references into. And all that it has is pairs of these, with `Unit` behind.
    fn caught(&self) -> bool {
        match self {
            Ty::Pair(a, b) => (a.is_fn() || a.is_view() || !a.stores()) && b.caught(),
            Ty::Unit => true,
            _ => false,
        }
    }
    /// A variable of this type may be without a first value.
    pub fn starts(&self) -> bool {
        match self {
            Ty::Int(..) | Ty::Bool | Ty::Unit | Ty::Slice(..) | Ty::List(..) => true,
            Ty::Pair(a, b) => a.starts() && b.starts(),
            Ty::Arr(_, t) => t.starts(),
            Ty::Alt(a, _) => a.starts(),
            Ty::Ref(..) | Ty::Node(_) | Ty::Own(..) | Ty::Fn(..) | Ty::Rec(_) => false,
        }
    }
}

// ---- What is known ----

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum At {
    /// This variable.
    Loc(X),
    /// What this parameter leads to.
    Par(usize),
    /// What lies behind that, however far.
    Past(usize),
    /// The global variables and the nodes.
    Stat,
}
/// Where a reference may lead. `deep`: to something with references in it, or that is not known. Without it, it leads
/// to something without references; to a global variable it may lead to any thing then, but nobody writes references
/// by way of it. `w`: references may be written by way of it. Without it there is an `&` on the way, or it leads to
/// something without references: what lies there is looked at, and stays.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Root {
    at: At,
    deep: bool,
    w: bool,
}
const STAT: Root = Root { at: At::Stat, deep: false, w: false };
impl Root {
    fn new(at: At) -> Root {
        Root { at, deep: true, w: true }
    }
    /// It is only looked at by that way.
    fn calm(self) -> Root {
        if self.at == At::Stat { STAT } else { Root { w: false, ..self } }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Step {
    Fld(bool),
    Elem,
    Deref,
}
/// This variable, from there on this way, is lent: to be changed, if `m`.
#[derive(Clone, Debug)]
struct Loan {
    x: X,
    way: Rc<[Step]>,
    m: bool,
    /// Where that was, for the text of a mistake only.
    line: u32,
}
impl PartialEq for Loan {
    fn eq(&self, o: &Loan) -> bool {
        self.x == o.x && self.m == o.m && self.way == o.way
    }
}
#[derive(Clone, Debug)]
enum St {
    /// No value yet, or given away.
    Empty,
    /// What it looks at is not there any more, or has changed. What to say, if somebody uses it.
    Gone(Rc<Mistake>),
    Has(Vec<Root>, Vec<Loan>),
}
type Ctx = BTreeMap<X, St>;

/// All of them lead to something without references.
fn flat(rs: &[Root]) -> Vec<Root> {
    union(rs.iter().map(|r| Root { deep: false, w: false, ..*r }), vec![])
}
/// The roots of a value of this type.
fn of_val(t: &Ty, rs: Vec<Root>) -> Vec<Root> {
    if t.plain() {
        vec![]
    } else if !t.deep() {
        flat(&rs)
    } else if t.stores() {
        rs
    } else {
        union(rs.into_iter().map(Root::calm), vec![])
    }
}
/// The roots of a place of this type.
fn of_place(t: &Ty, rs: &[Root]) -> Vec<Root> {
    if t.plain() { flat(rs) } else { rs.iter().copied().filter(|r| r.deep || r.at == At::Stat).collect() }
}
fn loans_at(a: &Ctx, rs: &[Root]) -> Vec<Loan> {
    let mut out = vec![];
    for r in rs {
        if let At::Loc(y) = r.at && let Some(St::Has(_, ls)) = a.get(&y) {
            out = union(ls.iter().cloned(), out)
        }
    }
    out
}
fn union<T: PartialEq>(a: impl IntoIterator<Item = T>, mut b: Vec<T>) -> Vec<T> {
    for x in a {
        if !b.contains(&x) {
            b.push(x)
        }
    }
    b
}

// ---- Places ----

#[derive(Clone)]
struct Pi {
    ty: Ty,
    rs: Vec<Root>,
    /// It can be written by this way.
    w: bool,
    /// The variable and the way to it.
    x: Option<X>,
    way: Vec<Step>,
    /// The loans of the references on the way.
    ls: Vec<Loan>,
    /// There is an `&` on the way: then the variable is not needed any more.
    free: bool,
    /// Since the last reference the way goes into a list of more than integers.
    shut: bool,
}
impl Pi {
    /// The place is in a variable of this function: no reference is on the way.
    fn own(&self) -> bool {
        self.x.is_some() && !self.way.contains(&Step::Deref)
    }
    /// Rule 3: a reference into an enum or a list is made only where nobody else can put another one: in an own
    /// variable. Where all is integers it does not matter.
    fn lends(&self) -> bool {
        !self.shut || self.own()
    }
    fn part(self, t: &Ty, s: Step) -> Pi {
        let mut way = self.way;
        way.push(s);
        Pi { rs: of_place(t, &self.rs), ty: t.clone(), way, ..self }
    }
}
/// Any place in global variables or nodes.
fn stat_pi(t: &Ty, w: bool) -> Pi {
    Pi { ty: t.clone(), rs: of_place(t, &[Root::new(At::Stat)]), w, x: None, way: vec![], ls: vec![], free: true, shut: false }
}
impl Place {
    /// The variables that say which element, and which node.
    fn nums(&self, out: &mut Vec<X>) {
        match self {
            Place::Var(_) | Place::Glob(_) => (),
            Place::Com(p) => {
                p.nums(out);
                out.extend(p.root())
            }
            Place::Fld(p, _) | Place::Deref(p) => p.nums(out),
            Place::Idx(p, _, x) | Place::At(p, x) | Place::Ent(p, x) => {
                p.nums(out);
                out.push(*x)
            }
        }
    }
    /// The variable where the way begins.
    pub fn root(&self) -> Option<X> {
        match self {
            Place::Var(x) => Some(*x),
            Place::Glob(_) | Place::Com(_) => None,
            Place::Fld(p, _) | Place::Idx(p, ..) | Place::Ent(p, _) | Place::Deref(p) | Place::At(p, _) => p.root(),
        }
    }
}

// ---- Two ways to one thing do not meet ----

/// Something of `way` is something of the lent part. What is put into a reference does not change what that led to: so
/// without `deep` a loan from behind a reference stays.
fn meets(deep: bool, lent: &[Step], way: &[Step]) -> bool {
    match (lent, way) {
        ([Step::Fld(b), l @ ..], [Step::Fld(c), w @ ..]) => b == c && meets(deep, l, w),
        ([_, l @ ..], [_, w @ ..]) => meets(deep, l, w),
        (l, []) => deep || !l.contains(&Step::Deref),
        ([], _) => true,
    }
}
/// The reference that was there is another one now: what was lent by way of it is not lent by this variable any more.
fn over(x: Option<X>, way: &[Step], ls: &mut Vec<Loan>) {
    if !way.contains(&Step::Elem) {
        ls.retain(|l| !(Some(l.x) == x && l.way.starts_with(way) && l.way[way.len()..].contains(&Step::Deref)))
    }
}
fn forget(a: &mut Ctx, x: Option<X>, way: &[Step]) {
    for s in a.values_mut() {
        if let St::Has(_, ls) = s {
            over(x, way, ls)
        }
    }
}

// ---- What gives a value ----

struct Given {
    ty: Ty,
    rs: Vec<Root>,
    ls: Vec<Loan>,
}
impl Given {
    fn plain(ty: Ty) -> Given {
        Given { ty, rs: vec![], ls: vec![] }
    }
    fn st(self) -> St {
        St::Has(self.rs, self.ls)
    }
}
#[derive(Clone)]
struct Arg {
    ty: Ty,
    /// Where it leads.
    d: Vec<Root>,
    /// What lies behind that.
    b: Vec<Root>,
    ls: Vec<Loan>,
    /// Those of what can be found there.
    ks: Vec<Loan>,
}
impl Arg {
    /// Who is called can put what lies behind this argument where it leads. A closure does not do that with all that it
    /// has, but with each of the variables by itself: so for each of them there is an argument more (`each`).
    fn puts(&self) -> bool {
        self.ty.stores() && !self.ty.is_fn()
    }
    fn all(&self) -> Vec<Root> {
        union(self.b.iter().copied(), self.d.clone())
    }
}

/// What is known at each way out; nothing: nobody gets there.
#[derive(Default)]
struct Out {
    next: Option<Ctx>,
    brk: Option<Ctx>,
    cont: Option<Ctx>,
}

struct Judge<'a> {
    p: &'a Prog,
    f: &'a Fn,
    line: Cell<u32>,
    /// A variable is cleaned up where it ends.
    ends: Cell<bool>,
    /// What is known may still grow: what is said now may be wrong.
    quiet: Cell<bool>,
    said: RefCell<Vec<Mistake>>,
}
impl Judge<'_> {
    fn tell(&self, m: Mistake) {
        if !self.quiet.get() && !self.said.borrow().contains(&m) {
            self.said.borrow_mut().push(m)
        }
    }
    fn wrong(&self, rule: u8, text: String) {
        self.tell(Mistake { rule, line: self.line.get(), text })
    }
    fn odd(&self, what: &str) {
        self.wrong(0, format!("whether this is safe cannot be told: {what}"))
    }
    fn to_read(&self) {
        self.wrong(2, "this is only a view to read; to write through it takes a []mut or &mut where it is made".to_string())
    }
    fn ty(&self, x: X) -> &Ty {
        &self.f.vars[x].ty
    }

    // ---- How things are called ----

    fn name(&self, x: X) -> String {
        self.f.vars[x].name.as_ref().map_or("a value on its way".to_string(), |n| format!("'{n}'"))
    }
    /// It stands for an `atomic { }`: who looks at it looks at an `atomic var`.
    fn stops(&self, x: X) -> bool {
        self.f.vars[x].name.as_deref() == Some(HELD)
    }
    fn short(&self, x: X) -> String {
        if self.stops(x) { "an atomic var for longer than its atomic { }".into() } else { format!("{}, which is gone after the return", self.name(x)) }
    }
    fn param(&self, p: usize) -> String {
        self.name(self.f.params[p])
    }
    fn lent(&self, l: &Loan) -> String {
        let way = if self.f.vars[l.x].stands && l.way.first() == Some(&Step::Deref) { &l.way[1..] } else { &l.way[..] };
        if way.contains(&Step::Deref) { format!("what {} leads to", self.name(l.x)) } else { self.name(l.x) }
    }
    fn to(&self, at: At) -> String {
        match at {
            At::Stat => "a global".to_string(),
            At::Loc(x) => self.name(x),
            At::Par(p) | At::Past(p) => format!("what {} leads to", self.param(p)),
        }
    }

    // ---- What is known ----

    /// What this variable looks at, or that it cannot be used.
    fn has(&self, a: &Ctx, x: X) -> (Vec<Root>, Vec<Loan>) {
        match a.get(&x) {
            Some(St::Has(rs, ls)) => return (rs.clone(), ls.clone()),
            Some(St::Gone(why)) => self.tell((**why).clone()),
            // It was taken apart when what it looked at had changed; only in a loop it is wanted again.
            Some(St::Empty) if self.ty(x).copy() && self.f.vars[x].name.is_some() => self.wrong(1, format!("what {0} looks at changes, but {0} is used later again, in the next turn of this loop; take it apart before the loop", self.name(x))),
            Some(St::Empty) | None => self.odd(&format!("{} has no value here", self.name(x))),
        }
        (vec![], vec![])
    }
    /// What the references in such a place lead to.
    fn conts(&self, a: &Ctx, rs: &[Root]) -> Vec<Root> {
        let mut out = vec![];
        for r in rs.iter().filter(|r| r.deep || r.at == At::Stat) {
            let there = match r.at {
                At::Loc(y) => self.has(a, y).0,
                At::Par(p) | At::Past(p) => vec![Root::new(At::Past(p)), STAT],
                At::Stat => vec![*r],
            };
            // Behind an `&` nothing can be written.
            out = union(there.into_iter().map(|s| if r.w { s } else { s.calm() }), out)
        }
        out
    }
    /// Variable roots have a value, as far as numbers go.
    fn filled(&self, a: &Ctx, rs: &[Root]) {
        for r in rs {
            if let At::Loc(y) = r.at && !matches!(a.get(&y), Some(St::Has(..) | St::Gone(_))) {
                self.has(a, y);
            }
        }
    }

    // ---- Places ----

    fn place(&self, a: &Ctx, p: &Place) -> Pi {
        match p {
            Place::Var(x) => {
                let t = self.ty(*x);
                Pi { ty: t.clone(), rs: of_place(t, &[Root::new(At::Loc(*x))]), w: true, x: Some(*x), way: vec![], ls: vec![], free: false, shut: false }
            }
            Place::Glob(g) => stat_pi(&self.p.globs[*g].0, self.p.globs[*g].1),
            Place::Fld(p, b) => {
                let i = self.place(a, p);
                match i.ty.clone() {
                    Ty::Pair(s, t) => i.part(if *b { &t } else { &s }, Step::Fld(*b)),
                    Ty::Own(_, t) if *b => i.part(&t, Step::Fld(true)),
                    _ => self.no_place(i, "a field"),
                }
            }
            Place::Idx(p, n, _) => {
                let i = self.place(a, p);
                match i.ty.clone() {
                    Ty::Arr(k, t) if k == *n => i.part(&t, Step::Elem),
                    _ => self.no_place(i, "an element of an array"),
                }
            }
            Place::Ent(p, _) => {
                let i = self.place(a, p);
                self.filled(a, &i.rs);
                match i.ty.clone() {
                    Ty::List(_, t) => {
                        let i = i.part(&t, Step::Elem);
                        Pi { shut: i.shut || !t.nums(), ..i }
                    }
                    _ => self.no_place(i, "an element of a list"),
                }
            }
            Place::Com(p) => {
                let i = self.place(a, p);
                self.filled(a, &i.rs);
                match i.ty {
                    Ty::Node(n) => stat_pi(&self.p.nodes[n].common, true),
                    _ => self.no_place(i, "what a node has"),
                }
            }
            Place::Deref(p) => {
                let i = self.place(a, p);
                match i.ty.clone() {
                    Ty::Ref(m, t) => self.behind_it(a, i, m, self.p.open(&t), &[Step::Deref]),
                    _ => self.no_place(i, "what a reference leads to"),
                }
            }
            Place::At(p, _) => {
                let i = self.place(a, p);
                match i.ty.clone() {
                    Ty::Slice(m, t) => self.behind_it(a, i, m, self.p.open(&t), &[Step::Deref, Step::Elem]),
                    _ => self.no_place(i, "an element of a slice"),
                }
            }
        }
    }
    fn no_place(&self, i: Pi, what: &str) -> Pi {
        self.odd(&format!("{what} in a {:?}", i.ty));
        stat_pi(&i.ty, true)
    }
    /// Where the reference or the slice in this place leads.
    fn behind_it(&self, a: &Ctx, i: Pi, m: bool, t: &Ty, steps: &[Step]) -> Pi {
        let rs = self.conts(a, &i.rs);
        let (mut way, ls) = (i.way, union(loans_at(a, &i.rs), i.ls));
        way.extend(steps);
        Pi { ty: t.clone(), rs: of_place(t, &rs), w: i.w && m, x: i.x, way, ls, free: i.free || !m, shut: false }
    }
    /// The roots of the value in a place, and its loans.
    fn value_of(&self, a: &Ctx, i: &Pi) -> (Vec<Root>, Vec<Loan>) {
        if i.ty.plain() {
            self.filled(a, &i.rs);
            (vec![], vec![])
        } else {
            (of_val(&i.ty, self.conts(a, &i.rs)), loans_at(a, &i.rs))
        }
    }

    // ---- Two ways to one thing do not meet ----

    /// Variable `x` is used from there on: to be changed, if `w`. Whoever looks there and may not is gone.
    fn touch(&self, a: &mut Ctx, x: Option<X>, way: &[Step], w: bool, deep: bool) {
        let Some(x) = x else { return };
        for (y, s) in a.iter_mut() {
            let St::Has(_, ls) = s else { continue };
            if let Some(l) = ls.iter().find(|l| l.x == x && (w || l.m) && meets(deep, &l.way, way)) {
                let text = self.meeting(l, *y, w);
                *s = St::Gone(Rc::new(Mistake { rule: 1, line: self.line.get(), text }))
            }
        }
    }
    fn meeting(&self, l: &Loan, by: X, w: bool) -> String {
        let (does, how) = (if w { "changes" } else { "is looked at" }, if l.m { "changed" } else { "looked at" });
        format!("{} {does}, but {} from line {} is used later, by which it is {how}", self.lent(l), self.name(by), l.line)
    }
    fn nums(&self, a: &mut Ctx, p: &Place, more: &[X]) {
        let mut xs = vec![];
        p.nums(&mut xs);
        for x in xs.iter().chain(more) {
            self.touch(a, Some(*x), &[], false, true)
        }
    }

    // ---- What gives a value ----

    fn owned(&self, x: X) -> bool {
        self.ty(x).owns()
    }
    /// Nobody has to clean up this variable when it ends.
    fn done(&self, x: X, s: &St) -> bool {
        !self.owned(x) || matches!(s, St::Empty)
    }
    /// It is given away, and one of these looks into it: that one would look where nothing is any more.
    fn lost(&self, ls: &[Loan], x: X) {
        if self.owned(x) && let Some(l) = ls.iter().find(|l| l.x == x && !l.way.contains(&Step::Deref)) {
            self.wrong(1, format!("{} is given away, and what goes with it looks at it since line {}", self.name(x), l.line))
        }
    }
    fn give(&self, a: &mut Ctx, x: X) {
        if self.ends.get() && self.owned(x) {
            self.line.set(self.f.vars[x].line);
            for (z, s) in a.iter_mut() {
                self.look(x, *z, s)
            }
        }
        self.touch(a, Some(x), &[], true, true);
        a.insert(x, St::Empty);
    }
    /// The value of a variable: a copy, or the variable is gone.
    fn take(&self, a: &mut Ctx, x: X) -> Given {
        let (mut rs, ls) = self.has(a, x);
        let t = self.ty(x).clone();
        if self.ends.get() && self.owned(x) {
            self.line.set(self.f.vars[x].line)
        }
        self.lost(&ls, x);
        if self.owned(x) && rs.iter().any(|r| r.at == At::Loc(x)) {
            rs.retain(|r| r.at != At::Loc(x));
            if !ls.iter().any(|l| l.x == x && !l.way.contains(&Step::Deref)) {
            // A function that got a `&mut` of a `&mut` of it can have put that there.
                self.wrong(1, format!("{} is given away, and what goes with it may look at it", self.name(x)))
            }
        }
        if t.again() { self.touch(a, Some(x), &[], false, true) } else { self.give(a, x) }
        Given { rs: of_val(&t, rs), ls, ty: t }
    }
    /// What is known of a part of type `t`, when that is known of the whole. A part with no references in it can be used
    /// in any case.
    fn part(&self, t: &Ty, s: &St) -> St {
        match s {
            St::Has(rs, ls) if !t.plain() => St::Has(of_val(t, rs.clone()), ls.clone()),
            St::Gone(w) if !t.plain() => St::Gone(w.clone()),
            St::Has(..) | St::Gone(_) => St::Has(vec![], vec![]),
            St::Empty => St::Empty,
        }
    }
    /// A variable is given away to be taken apart: that can be done also when what it looks at is gone.
    fn halve(&self, a: &mut Ctx, x: X, s: &Ty, t: &Ty) -> (St, St) {
        let q = match a.get(&x) {
            Some(St::Gone(w)) => {
                let w = St::Gone(w.clone());
                self.give(a, x);
                w
            }
            _ => self.take(a, x).st(),
        };
        (self.part(s, &q), self.part(t, &q))
    }
    fn takes(&self, a: &mut Ctx, xs: &[X]) -> Vec<Given> {
        xs.iter().enumerate().map(|(n, x)| {
            let g = self.take(a, *x);
            xs[n + 1..].iter().for_each(|y| self.lost(&g.ls, *y));
            g
        }).collect()
    }
    /// What lies behind parameter `p` can be put where that leads, if anything can. Of a closure nobody knows which of
    /// its variables that is.
    fn stores(&self, p: usize) -> bool {
        !self.ty(self.f.params[p]).is_fn()
    }
    /// These roots can be kept in such a place: `Par` and `Past` only what was there already, and what stays anyway.
    fn can_keep(&self, rs: &[Root], r: &Root, node: bool) {
        if !r.deep || !r.w {
            return;
        }
        let fits = |s: &Root| match r.at {
            At::Loc(_) => true,
            At::Par(p) | At::Past(p) => self.stores(p) && (*s == STAT || s.at == At::Past(p)),
            At::Stat => s.at == At::Stat,
        };
        for s in rs.iter().filter(|s| !fits(s)) {
            let to = if node { "a node".to_string() } else { self.to(r.at) };
            self.wrong(5, match (s.at, r.at) {
                (_, At::Par(p) | At::Past(p)) if p < self.f.around => format!("a closure cannot put a view of {} into {}, which is a variable from outside of it", self.to(s.at), self.param(p)),
                (At::Loc(x), _) => format!("{to} would keep a view of {}", self.short(x)),
                (at, _) => format!("{to} would keep a view of {}, and nobody said that it lives long enough", self.to(at)),
            })
        }
    }
    fn add_to(&self, a: &mut Ctx, rs: &[Root], ls: &[Loan], to: &[Root]) {
        for r in to.iter().filter(|r| r.deep && r.w) {
            if let At::Loc(y) = r.at && let Some(St::Has(qs, ks)) = a.get_mut(&y) {
                *qs = union(rs.iter().copied(), std::mem::take(qs));
                *ks = union(ls.iter().cloned(), std::mem::take(ks))
            }
        }
    }
    /// A value is put into a place. `more`: what was there stays, as with `push`.
    fn put(&self, a: &mut Ctx, i: &Pi, p: &Place, mut g: Given, deep: bool, more: bool) {
        self.same(&g.ty, &i.ty);
        if !i.w {
            self.to_read()
        }
        // What is put there must not look at what is there now.
        if !g.ty.plain() && let Some(l) = g.ls.iter().find(|l| Some(l.x) == i.x && meets(deep, &l.way, &i.way)) {
            self.wrong(1, self.meeting(l, l.x, true))
        }
        self.touch(a, i.x, &i.way, true, deep);
        if !more {
            forget(a, i.x, &i.way);
            over(i.x, &i.way, &mut g.ls)
        }
        if let Place::Var(x) = p {
            a.insert(*x, g.st());
        } else if !g.ty.plain() {
            i.rs.iter().for_each(|r| self.can_keep(&g.rs, r, in_node(p)));
            self.add_to(a, &g.rs, &g.ls, &i.rs)
        }
    }
    /// A value of the first type is wanted as one of the second.
    fn same(&self, t: &Ty, u: &Ty) {
        if !self.p.same(t, u) {
            match (t, u) {
                (Ty::Ref(false, a), Ty::Ref(true, b)) | (Ty::Slice(false, a), Ty::Slice(true, b)) if self.p.same(a, b) => self.to_read(),
                _ => self.odd(&format!("a {t:?} where a {u:?} goes")),
            }
        }
    }

    // ---- Calls ----

    /// All that lies behind these roots.
    fn behind(&self, a: &Ctx, mut b: Vec<Root>) -> Vec<Root> {
        loop {
            let (n, c) = (b.len(), self.conts(a, &b));
            b = union(c, b);
            if b.len() == n {
                return b;
            }
        }
    }
    fn arg_of(&self, a: &Ctx, ty: &Ty, rs: &[Root], ls: &[Loan]) -> Arg {
        let (ty, d) = (ty.clone(), rs.to_vec());
        if !ty.deep() {
            self.filled(a, &d);
            return Arg { ty, d, b: vec![], ls: ls.to_vec(), ks: vec![] };
        }
        let b = self.behind(a, union([STAT], self.conts(a, &d)));
        let all = union(b.iter().copied(), d.clone());
        self.filled(a, &all);
        let ks = loans_at(a, &all);
        Arg { ty, d, b, ls: union(ks.iter().cloned(), ls.to_vec()), ks }
    }
    fn call_of(&self, a: &mut Ctx, f: &Sig, l: &[Given]) -> Given {
        if l.len() != f.params.len() {
            self.odd("a call with more or less than it takes")
        }
        l.iter().zip(&f.params).for_each(|(g, t)| self.same(&g.ty, t));
        let args: Vec<Arg> = l.iter().map(|g| self.arg_of(a, &g.ty, &g.rs, &g.ls)).collect();
        // What `Par` and the global variables lead to was seen to when that was given.
        let more: Vec<Arg> = l.iter().filter(|g| g.ty.is_fn()).flat_map(|g| {
            let each: Vec<Root> = g.rs.iter().copied().filter(|r| r.deep && r.w && matches!(r.at, At::Loc(_) | At::Past(_))).collect();
            each.into_iter().map(|r| self.arg_of(a, &Ty::Ref(true, Rc::new(g.ty.clone())), &[r], &g.ls)).collect::<Vec<_>>()
        }).collect();
        for x in args.iter().chain(&more).filter(|x| x.puts()) {
            let all = x.all();
            all.iter().for_each(|r| self.can_keep(&x.b, r, false));
            self.add_to(a, &x.b, &x.ks, &all)
        }
        let (mut rs, mut ls) = (vec![Root::new(At::Stat)], vec![]);
        for x in f.src.iter().filter_map(|n| args.get(*n)) {
            rs = union(x.all(), rs);
            ls = union(x.ls.iter().cloned(), ls)
        }
        let rs = of_val(&f.ret, rs);
        Given { ls: if f.ret.plain() { vec![] } else { ls }, ty: f.ret.clone(), rs }
    }

    // ---- Expressions ----

    /// The loans of who looks at the place.
    fn loan_of(&self, i: &Pi, m: bool) -> Vec<Loan> {
        let own = i.x.filter(|_| !i.free).map(|x| Loan { x, way: i.way[..].into(), m, line: self.line.get() });
        union(i.ls.iter().cloned(), own.into_iter().collect())
    }
    /// Somebody looks at this place now, or at elements of it: `t` is the type of that.
    fn lend(&self, a: &mut Ctx, i: &Pi, p: &Place, more: &[X], m: bool, t: Ty) -> Given {
        if m && !i.w {
            self.to_read()
        }
        if !i.lends() {
            self.inside()
        }
        let g = Given { rs: of_val(&t, i.rs.clone()), ls: self.loan_of(i, m), ty: t };
        self.nums(a, p, more);
        self.touch(a, i.x, &i.way, m, true);
        g
    }
    fn inside(&self) {
        self.wrong(3, "this would lead into an enum or a list that is not in a variable of this function; take a copy, and put the changed value back".to_string())
    }
    fn exp(&self, a: &mut Ctx, e: &Exp) -> Given {
        match e {
            Exp::Lit(t, n) => {
                if t.wrap(*n) != *n {
                    self.odd(&format!("{n} as {t:?}"))
                }
                Given::plain(t.clone())
            }
            Exp::Ask(t) if !matches!(t, Ty::Int(..)) => self.nothing("an integer"),
            Exp::Ask(t) => Given::plain(t.clone()),
            Exp::Unit => Given::plain(Ty::Unit),
            Exp::Start(t) => {
                if !t.starts() {
                    self.odd(&format!("a {t:?} without a value"))
                }
                Given::plain(t.clone())
            }
            Exp::Op(s, b, o, x, y) => {
                let (t, u) = (self.ty(*x), self.ty(*y));
                let fits = *t == Ty::Int(*s, *b) && (u == t || *u == Ty::Int(false, 8) && matches!(o, Op::Shl | Op::Shr));
                if !fits && !(*t == Ty::Bool && *u == Ty::Bool && matches!(o, Op::Eq | Op::Ne)) {
                    self.odd(&format!("{t:?} {o:?} {u:?}"))
                }
                for x in [x, y] {
                    self.touch(a, Some(*x), &[], false, true)
                }
                Given::plain(if matches!(o, Op::Eq | Op::Ne | Op::Lt | Op::Le | Op::Gt | Op::Ge) { Ty::Bool } else { Ty::Int(*s, *b) })
            }
            Exp::Conv(t, x) => {
                if !matches!((self.ty(*x), t), (Ty::Int(..) | Ty::Bool, Ty::Int(..))) {
                    self.odd(&format!("{:?} as {t:?}", self.ty(*x)))
                }
                self.touch(a, Some(*x), &[], false, true);
                Given::plain(t.clone())
            }
            Exp::Get(Place::Var(x)) => self.take(a, *x),
            Exp::Get(p) => {
                let i = self.place(a, p);
                let (rs, ls) = self.value_of(a, &i);
                self.nums(a, p, &[]);
                if i.ty.copy() {
                    self.touch(a, i.x, &i.way, false, true)
                } else if let Some(x) = i.x.filter(|x| i.w && i.way.iter().all(|s| matches!(s, Step::Fld(_))) && !self.owned(*x)) {
                    // A field of a variable: then the rest of it is gone too.
                    self.give(a, x)
                } else {
                    self.wrong(7, "this cannot be taken out of there; replace(&mut ..., ...) puts another one in its place".to_string())
                }
                Given { ty: i.ty, rs, ls }
            }
            Exp::Swap(p, x) => {
                let g = self.take(a, *x);
                let i = self.place(a, p);
                let (rs, ls) = self.value_of(a, &i);
                self.old(&i, &ls);
                self.nums(a, p, &[]);
                self.put(a, &i, p, g, true, false);
                Given { ty: i.ty, rs, ls }
            }
            Exp::Lend(m, p) => {
                let i = self.place(a, p);
                let t = Ty::Ref(*m, Rc::new(i.ty.clone()));
                self.lend(a, &i, p, &[], *m, t)
            }
            Exp::CutA(m, p, n, l, h) => {
                let i = self.place(a, p);
                let Ty::Arr(k, t) = &i.ty else { return self.nothing("a part of an array") };
                if k != n {
                    self.odd("an array of another length")
                }
                let t = Ty::Slice(*m, t.clone());
                self.lend(a, &i, p, &[*l, *h], *m, t)
            }
            Exp::CutS(m, p, l, h) => {
                let i = self.place(a, p);
                let Ty::Slice(k, t) = i.ty.clone() else { return self.nothing("a part of a slice") };
                let i = self.behind_it(a, i, k, &t, &[Step::Deref]);
                self.lend(a, &i, p, &[*l, *h], *m, Ty::Slice(*m, t))
            }
            Exp::CutL(m, p, l, h) => {
                let i = self.place(a, p);
                self.filled(a, &i.rs);
                let Ty::List(_, t) = i.ty.clone() else { return self.nothing("a part of a list") };
                let i = Pi { shut: i.shut || !t.nums(), ..i };
                self.lend(a, &i, p, &[*l, *h], *m, Ty::Slice(*m, t))
            }
            Exp::Count(p) | Exp::Len(p) => {
                let i = self.place(a, p);
                if !matches!((e, &i.ty), (Exp::Count(_), Ty::List(..)) | (Exp::Len(_), Ty::Slice(..))) {
                    self.odd("how many are in something else")
                }
                self.filled(a, &i.rs);
                self.nums(a, p, &[]);
                self.touch(a, i.x, &i.way, false, false);
                Given::plain(SIZE)
            }
            Exp::Push(p, x) => {
                let g = self.take(a, *x);
                let i = self.place(a, p);
                self.filled(a, &i.rs);
                let Ty::List(_, t) = i.ty.clone() else { return self.nothing("a list") };
                if t.owns() {
                    self.odd("a list of what has an owner gets another one")
                }
                self.nums(a, p, &[]);
                self.put(a, &Pi { ty: (*t).clone(), ..i }, &Place::Ent(Box::new(p.clone()), *x), g, false, true);
                Given::plain(Ty::Bool)
            }
            Exp::Last(p) => {
                let i = self.place(a, p);
                self.filled(a, &i.rs);
                let Ty::List(_, t) = i.ty.clone() else { return self.nothing("a list") };
                if !i.w {
                    self.to_read()
                }
                if t.owns() {
                    self.odd("a list of what has an owner gives the last one")
                }
                let (rs, ls) = self.value_of(a, &Pi { ty: (*t).clone(), rs: of_place(&t, &i.rs), ..i.clone() });
                self.old(&i, &ls);
                self.nums(a, p, &[]);
                self.put(a, &Pi { ty: Ty::Unit, ..i }, &Place::Ent(Box::new(p.clone()), 0), Given::plain(Ty::Unit), true, true);
                Given { ty: (*t).clone(), rs, ls }
            }
            Exp::New(n, j, x) => {
                let g = self.take(a, *x);
                let k = &self.p.nodes[*n];
                match (&g.ty, k.variants.get(*j)) {
                    (Ty::Pair(c, v), Some(w)) if **c == k.common && **v == *w => (),
                    _ => self.odd("a node with something else in it"),
                }
                // Nodes stay: so what is kept there has to. And nobody cleans them up.
                if g.ty.owns() {
                    self.odd("a node with an owner")
                }
                if !g.ty.plain() {
                    self.can_keep(&g.rs, &Root::new(At::Stat), true)
                }
                Given::plain(Ty::Node(*n))
            }
            Exp::Same(x, y) => {
                if !matches!((self.ty(*x), self.ty(*y)), (Ty::Node(n), Ty::Node(m)) if n == m) {
                    self.odd("these are not nodes of one kind")
                }
                for x in [x, y] {
                    self.touch(a, Some(*x), &[], false, true)
                }
                Given::plain(Ty::Bool)
            }
            Exp::Mk(x, y) => {
                let g = self.takes(a, &[*x, *y]);
                let [x, y] = <[Given; 2]>::try_from(g).unwrap_or_else(|_| unreachable!());
                let t = Ty::Pair(Rc::new(x.ty), Rc::new(y.ty));
                Given { rs: of_val(&t, union(y.rs, x.rs)), ls: union(y.ls, x.ls), ty: t }
            }
            Exp::Inj(t, j, x) => {
                let g = self.take(a, *x);
                match t.variant(*j) {
                    Some(u) => self.same(&g.ty, u),
                    None => self.odd("a variant that is not there"),
                }
                Given { rs: of_val(t, g.rs), ls: g.ls, ty: t.clone() }
            }
            Exp::Is(p, j) => {
                let i = self.place(a, p);
                if i.ty.variant(*j).is_none() {
                    self.odd("a variant that is not there")
                }
                self.filled(a, &i.rs);
                self.nums(a, p, &[]);
                self.touch(a, i.x, &i.way, false, false);
                Given::plain(Ty::Bool)
            }
            Exp::Own(n, x) => {
                let g = self.take(a, *x);
                Given { ty: Ty::Own(*n, Rc::new(g.ty)), ..g }
            }
            Exp::Apart(n, x) => {
                let g = self.take(a, *x);
                match &g.ty {
                    Ty::Own(m, t) if m == n => Given { ty: (**t).clone(), ..g },
                    _ => self.nothing("something to take apart"),
                }
            }
            Exp::Call(f, xs) => {
                let l = self.takes(a, xs);
                self.call_of(a, &self.p.fns[*f], &l)
            }
            Exp::Fn(k, n, f, t, x) => {
                let g = self.take(a, *x);
                let (f, s) = (&self.p.fns[*f], &self.p.sigs[*n]);
                let m = t.parts().len();
                let want = t.parts().into_iter().chain(&s.params);
                let fits = f.params.len() == m + s.params.len() && f.params.iter().zip(want).all(|(t, u)| self.p.same(t, u)) && self.p.same(&f.ret, &s.ret) && f.src.iter().all(|p| s.src.contains(&if *p < m { 0 } else { p - m + 1 }));
                if !self.p.same(&g.ty, t) || !fits || !t.caught() || t.owns() || !k && !t.plain() {
                    self.odd("a function that is not what is wanted")
                }
                let u = Ty::Fn(*k, *n);
                Given { rs: of_val(&u, g.rs), ls: g.ls, ty: u }
            }
            Exp::Via(x, xs) => {
                // Nothing is read but the type: whoever is called has what the closure has, and may be called again and again.
                let t = self.ty(*x).clone();
                let Ty::Fn(_, n) = t else { return self.nothing("a function") };
                let s = &self.p.sigs[n];
                let all: Vec<X> = [*x].into_iter().chain(xs.iter().copied()).collect();
                let l = self.takes(a, &all);
                let params = [t].into_iter().chain(s.params.iter().cloned()).collect();
                self.call_of(a, &Sig { params, ret: s.ret.clone(), src: s.src.clone() }, &l)
            }
        }
    }
    fn nothing(&self, what: &str) -> Given {
        self.odd(&format!("{what} is wanted here"));
        Given::plain(Ty::Unit)
    }
    /// What was in a place that gets another value must not look at it.
    fn old(&self, i: &Pi, ls: &[Loan]) {
        if let Some(l) = ls.iter().find(|l| Some(l.x) == i.x && meets(true, &l.way, &i.way)) {
            self.wrong(1, self.meeting(l, l.x, true))
        }
    }

    // ---- Statements ----

    /// The variable ends: who looks at it is gone. What has an owner was given away before, as cleaning it up is a use
    /// of it.
    fn pop(&self, a: &mut Ctx, x: X) {
        let Some(s) = a.remove(&x) else { return };
        if !self.done(x, &s) {
            self.odd(&format!("nobody cleans up {}", self.name(x)))
        }
        for (z, s) in a.iter_mut() {
            self.look(x, *z, s);
            if let St::Has(_, ls) = s {
                ls.retain(|l| l.x != x)
            }
        }
    }
    /// Variable `x` is not there any more: who looks at it is gone.
    fn look(&self, x: X, z: X, s: &mut St) {
        if let St::Has(rs, ls) = s && rs.iter().any(|r| r.at == At::Loc(x)) {
            let line = ls.iter().find(|l| l.x == x).map_or(self.line.get(), |l| l.line);
            *s = St::Gone(Rc::new(Mistake { rule: 1, line, text: if self.stops(x) { format!("{} looks at an atomic var and is used for longer than the atomic {{ }}", self.name(z)) } else { format!("{} is gone where {} is still used", self.name(x), self.name(z)) } }))
        }
    }
    /// What holds where two ways meet.
    fn join(&self, a: &mut Ctx, b: Ctx) {
        for (x, t) in b {
            let Some(s) = a.get_mut(&x) else { continue };
            *s = match (std::mem::replace(s, St::Empty), t) {
                (St::Empty, t) | (t, St::Empty) => {
                    if !self.done(x, &t) {
                        self.odd(&format!("{} is given away on one way only", self.name(x)))
                    }
                    St::Empty
                }
                (St::Gone(w), _) | (_, St::Gone(w)) => St::Gone(w),
                (St::Has(a, k), St::Has(b, l)) => St::Has(union(b, a), union(l, k)),
            }
        }
    }
    fn join_o(&self, a: Option<Ctx>, b: Option<Ctx>) -> Option<Ctx> {
        match (a, b) {
            (Some(mut a), Some(b)) => {
                self.join(&mut a, b);
                Some(a)
            }
            (a, b) => a.or(b),
        }
    }
    /// What the second knows is right wherever the first is.
    fn le(a: &Option<Ctx>, b: &Ctx) -> bool {
        a.iter().flatten().all(|(x, s)| match (s, b.get(x)) {
            (_, None | Some(St::Empty)) | (St::Gone(_), Some(St::Gone(_))) | (St::Has(..), Some(St::Gone(_))) => true,
            (St::Empty | St::Gone(_), _) => false,
            (St::Has(rs, ls), Some(St::Has(qs, ks))) => rs.iter().all(|r| qs.contains(r)) && ls.iter().all(|l| ks.contains(l)),
        })
    }
    /// What a name for what the variant holds is, which has type `u`. `was`: before the enum is looked at, `seen`: after
    /// that. Rule 3 holds here, too.
    fn held(&self, was: &Ctx, a: &mut Ctx, seen: &Ctx, i: &Pi, u: &Ty, how: Option<bool>) -> Given {
        if let Some(m) = how {
            if m && !i.w {
                self.to_read()
            }
            if !(i.ty.loose() && !i.shut || i.own()) {
                self.inside()
            }
            let t = Ty::Ref(m, Rc::new(u.clone()));
            self.touch(a, i.x, &i.way, m, true);
            return Given { rs: of_val(&t, of_place(u, &i.rs)), ls: self.loan_of(i, m), ty: t };
        }
        let (rs, ls) = self.value_of(was, &Pi { ty: u.clone(), ..i.clone() });
        let g = Given { ty: u.clone(), rs, ls };
        let whole = i.w && i.way.is_empty();
        // Who takes the variant out of a variable with an owner has all of it, also where this variant has nothing to clean up.
        if u.copy() && !(whole && i.ty.owns()) {
            a.clone_from(seen);
            return g;
        }
        match i.x {
            Some(x) if i.w && i.way.iter().all(|s| matches!(s, Step::Fld(_))) && (i.way.is_empty() || !self.owned(x) && !u.owns()) => {
                self.lost(&g.ls, x);
                self.give(a, x)
            }
            _ => self.wrong(7, "this cannot be taken out of there; replace(&mut ..., ...) puts another one in its place".to_string()),
        }
        g
    }
    /// The same for the fields of a node: it stays the variant that it is, so a reference can be made whatever they hold
    /// (rule 4).
    fn seen(&self, was: &Ctx, u: &Ty, how: Option<bool>) -> Given {
        if let Some(m) = how {
            let t = Ty::Ref(m, Rc::new(u.clone()));
            return Given { rs: of_val(&t, stat_pi(u, true).rs), ls: vec![], ty: t };
        }
        if !u.copy() {
            self.wrong(7, "this cannot be taken out of a node".to_string())
        }
        let (rs, _) = self.value_of(was, &stat_pi(u, true));
        Given { ty: u.clone(), rs, ls: vec![] }
    }
    /// The statements one behind the other, and the end of the variables that are declared here, on every way out.
    fn block(&self, mut a: Ctx, b: &Block) -> Out {
        let (mut mine, mut out) = (vec![], Out::default());
        for (line, s) in b {
            if *line > 0 {
                self.line.set(*line)
            }
            self.ends.set(*line == 0);
            let o = match s {
                Stmt::Decl(x) => {
                    a.insert(*x, St::Empty);
                    mine.push(*x);
                    continue;
                }
                Stmt::Split(x, y, z) => {
                    let (u, v) = self.halve(&mut a, *x, self.ty(*y), self.ty(*z));
                    a.insert(*y, u);
                    a.insert(*z, v);
                    mine.extend([*y, *z]);
                    continue;
                }
                s => self.stmt(a, s),
            };
            out.brk = self.join_o(out.brk, self.end(&mine, o.brk));
            out.cont = self.join_o(out.cont, self.end(&mine, o.cont));
            match o.next {
                Some(n) => a = n,
                None => return out,
            }
        }
        out.next = self.end(&mine, Some(a));
        out
    }
    fn end(&self, mine: &[X], a: Option<Ctx>) -> Option<Ctx> {
        a.map(|mut a| {
            mine.iter().rev().for_each(|x| self.pop(&mut a, *x));
            a
        })
    }
    /// Two ways from here, and where they meet.
    fn ways(&self, mut o: Out, q: Out) -> Out {
        o.next = self.join_o(o.next, q.next);
        Out { brk: self.join_o(o.brk, q.brk), cont: self.join_o(o.cont, q.cont), ..o }
    }
    fn stmt(&self, mut a: Ctx, s: &Stmt) -> Out {
        let on = |a| Out { next: Some(a), ..Out::default() };
        match s {
            Stmt::Decl(_) | Stmt::Split(..) => unreachable!("a variable stands in a block"),
            Stmt::Block(b) => self.block(a, b),
            Stmt::Set(p, e) => {
                let g = self.exp(&mut a, e);
                let i = self.place(&a, p);
                let vacant = matches!(p, Place::Var(x) if matches!(a.get(x), Some(St::Empty)));
                if i.ty.owns() && !vacant {
                    self.odd("nobody cleans up what was there")
                }
                self.nums(&mut a, p, &[]);
                self.put(&mut a, &i, p, g, false, false);
                on(a)
            }
            Stmt::Ite(x, b, c) => {
                self.same(self.ty(*x), &Ty::Bool);
                self.touch(&mut a, Some(*x), &[], false, true);
                let o = self.block(a.clone(), b);
                self.ways(o, self.block(a, c))
            }
            Stmt::Case(p, j, how, y, b, c) => {
                let i = self.place(&a, p);
                let Some(u) = i.ty.variant(*j).cloned() else {
                    self.odd("a variant that is not there");
                    return on(a);
                };
                self.filled(&a, &i.rs);
                let was = a.clone();
                self.nums(&mut a, p, &[]);
                let mut other = a.clone();
                self.touch(&mut other, i.x, &i.way, false, true);
                let g = self.held(&was, &mut a, &other, &i, &u, *how);
                let o = self.arm(a, *y, g, b);
                self.ways(o, self.block(other, c))
            }
            Stmt::Look(p, j, how, y, b, c) => {
                let i = self.place(&a, p);
                let u = if let Ty::Node(n) = i.ty { self.p.nodes[n].variants.get(*j) } else { None };
                let Some(u) = u else {
                    self.odd("a node is wanted here");
                    return on(a);
                };
                self.filled(&a, &i.rs);
                let g = self.seen(&a, u, *how);
                self.nums(&mut a, p, &[]);
                self.touch(&mut a, i.x, &i.way, false, true);
                let o = self.arm(a.clone(), *y, g, b);
                self.ways(o, self.block(a, c))
            }
            Stmt::Loop(b) => {
                // What holds at the head of it in every turn. Before that is known nothing is said.
                let quiet = self.quiet.replace(true);
                let (line, mut turn) = (self.line.get(), None);
                for _ in 0..64 {
                    self.line.set(line);
                    let o = self.block(a.clone(), b);
                    if Judge::le(&o.next, &a) && Judge::le(&o.cont, &a) {
                        turn = Some(o);
                        break;
                    }
                    a = self.join_o(Some(a), self.join_o(o.next, o.cont)).unwrap()
                }
                self.quiet.set(quiet);
                let Some(mut o) = turn else {
                    self.odd("a loop that does not come to rest");
                    return on(a);
                };
                if !quiet {
                    self.line.set(line);
                    o = self.block(a, b)
                }
                Out { next: o.brk, ..Out::default() }
            }
            Stmt::Brk => Out { brk: Some(a), ..Out::default() },
            Stmt::Cont => Out { cont: Some(a), ..Out::default() },
            Stmt::Ret(x) => {
                let g = self.take(&mut a, *x);
                self.same(&g.ty, &self.f.ret);
                for r in &g.rs {
                    match r.at {
                        At::Loc(x) => self.wrong(5, format!("this leads to {}", self.short(x))),
                        At::Par(p) | At::Past(p) if !self.f.src.contains(&p) => self.wrong(5, format!("this leads into {}, which 'from' does not name", self.param(p))),
                        At::Par(_) | At::Past(_) | At::Stat => (),
                    }
                }
                self.leave(&a);
                Out::default()
            }
            Stmt::Stop => Out::default(),
        }
    }
    /// A block with one variable more, which has this.
    fn arm(&self, mut a: Ctx, y: X, g: Given, b: &Block) -> Out {
        self.same(&g.ty, self.ty(y));
        a.insert(y, g.st());
        let o = self.block(a, b);
        Out { next: self.end(&[y], o.next), brk: self.end(&[y], o.brk), cont: self.end(&[y], o.cont) }
    }
    /// The function is left: everything has been cleaned up.
    fn leave(&self, a: &Ctx) {
        for (x, s) in a {
            if !self.done(*x, s) {
                self.odd(&format!("nobody cleans up {}", self.name(*x)))
            }
        }
    }
}
/// It is in a node, or what one leads to.
fn in_node(p: &Place) -> bool {
    match p {
        Place::Com(_) => true,
        Place::Var(_) | Place::Glob(_) => false,
        Place::Fld(p, _) | Place::Idx(p, ..) | Place::Ent(p, _) | Place::Deref(p) | Place::At(p, _) => in_node(p),
    }
}

// ---- The program ----

/// What the rules say against this function.
pub(crate) fn judge(p: &Prog, f: &Fn) -> Vec<Mistake> {
    let j = Judge { p, f, line: Cell::new(0), ends: Cell::new(false), quiet: Cell::new(false), said: RefCell::default() };
    let start = f.params.iter().enumerate().map(|(i, x)| (*x, St::Has(of_val(j.ty(*x), vec![Root::new(At::Par(i))]), vec![]))).collect();
    let o = j.block(start, &f.body);
    if o.brk.is_some() || o.cont.is_some() {
        j.odd("a break outside of a loop")
    }
    if let Some(a) = o.next {
        j.leave(&a);
        j.same(&Ty::Unit, &f.ret)
    }
    j.said.into_inner()
}
