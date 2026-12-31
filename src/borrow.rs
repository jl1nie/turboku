//! Views: where slices lead, and what may not happen while they are used.
//!
//! A function becomes a row of events in the order things happen, with ways between them.
//! Going forward, every variable has the loans that are in its value; going backward, every
//! event knows which variables are still used. A loan counts up to the last use of whoever has
//! it: until then what it is of may be read (if it is a loan to read) but not changed.
use crate::ast::{self, BinOp, Lend};
use crate::ir::V;
use crate::moves::{inside_of, parts_of};
use crate::sema::{Cx, FnCx, TE, TEK, TS, Ty, subst};
use crate::{Error, Res, err};
use std::collections::{BTreeSet, HashMap, HashSet};

/// Whose memory it is.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Root {
    Local(V),
    /// What the caller has lent by this parameter, or what a `[]mut T` leads to.
    Behind(V),
    Global(usize),
    /// Some global, seen by a function that was called.
    Static(usize),
    /// All that the loans of this variable are of.
    Via(V),
    /// Memory that goes back with this mark.
    Held(V),
}
/// A part that is not there itself: what the slices in it lead to.
const WITHIN: usize = usize::MAX;
/// Of a node that was just made, and got nothing from the time of a mark: only its own memory is
/// from then. Its number is added.
const ITSELF: usize = 1 << 40;
/// With a part, or `ANY`: not what is there, but what a slice there leads to. The place may get
/// another value, and that stays as it was.
const DEEP: usize = 1 << 32;
const ANY: usize = DEEP - 1;
fn deeper(part: Option<usize>) -> Option<usize> {
    Some(part.unwrap_or(ANY) | DEEP)
}
fn is_deep(part: Option<usize>) -> bool {
    part.is_some_and(|p| p & DEEP != 0)
}
fn field(part: Option<usize>) -> Option<usize> {
    part.map(|p| p & ANY).filter(|p| *p != ANY)
}
/// Of the first and the second, whether the one may be a part of the other.
fn meet(a: Option<usize>, b: Option<usize>) -> bool {
    a != Some(WITHIN) && b != Some(WITHIN) && (field(a).is_none() || field(b).is_none() || field(a) == field(b))
}
/// What a slice leads to that is in this place.
fn behind(s: Spot) -> Spot {
    match s.0 {
        Root::Local(v) => (Root::Behind(v), s.1),
        _ => (s.0, deeper(s.1)),
    }
}
/// From here on a "global" stands for all nodes of one type: nobody knows which of them a ref
/// leads to. Even for structs, odd for enums.
pub(crate) const NODES: usize = 1 << 32;
fn node_giver(cx: &Cx, g: usize) -> Option<usize> {
    let i = g.checked_sub(NODES)?;
    if i % 2 == 0 { cx.structs[i / 2].room } else { cx.enums[i / 2].room }
}
fn nodes(t: &Ty) -> Option<Root> {
    let Ty::Ref(t) = t else { return None };
    match &**t {
        Ty::Struct(i, _) => Some(Root::Global(NODES + i * 2)),
        Ty::Enum(i, _) => Some(Root::Global(NODES + i * 2 + 1)),
        _ => None,
    }
}
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct Loan {
    of: Root,
    /// Only this field of it, counted from the outside.
    part: Option<usize>,
    change: bool,
    line: u32,
    /// Which part of what a variable leads to it is of, a number in `Picks`.
    pick: usize,
    /// Not of what the pointer or slice leads to, but of what a value there has in it: who may change
    /// the value may not change that because of it.
    inner: bool,
}
/// A place that is known without following a variable.
type Spot = (Root, Option<usize>);
#[derive(Clone, Copy, Debug)]
enum Src {
    Loan(Loan),
    Var(V),
    /// What the variable has in it, for who gets its address.
    In(V),
    /// What was in what the variable leads to, copied out of there: it is the copy's own now.
    Out(V),
    /// It was copied out of what the variable leads to, and has nothing of the variable itself.
    From(V),
    /// What lies where the variable leads, copied out of there: what that has in it now. Of what is a global
    /// nobody knows where the slices in it lead. Whether something may change by it, and whether somebody
    /// else may write there.
    Load(V, bool, bool),
    /// Inside of what the first variable leads to: the pattern or the variable that leads to a
    /// struct (`field_of`), and the number in it.
    Part(V, usize, usize),
}
impl Src {
    fn var(&self) -> Option<V> {
        if let Src::Var(v) | Src::In(v) | Src::Out(v) | Src::Load(v, ..) | Src::Part(v, ..) = self { Some(*v) } else { None }
    }
}
/// Parts of what variables lead to: inside of which other part, the pattern or the variable
/// that leads to a struct, and the number of the value or field in it. Two of one pattern, or by
/// one variable, are two places, also when it leads elsewhere by now: both times it was the same
/// type, and nothing can be inside of another thing of its own type. Number 0 is no part.
struct Picks(Vec<(usize, usize, usize)>);
impl Picks {
    /// From the outside in.
    fn way(&self, mut p: usize) -> Vec<(usize, usize)> {
        let mut w = vec![];
        while p != 0 {
            let (up, id, at) = self.0[p];
            w.push((id, at));
            p = up
        }
        w.reverse();
        w
    }
    fn inside(&mut self, up: usize, id: usize, at: usize) -> usize {
        // In a loop it could go on without an end.
        if self.way(up).len() > 3 {
            return up;
        }
        let new = (up, id, at);
        self.0.iter().position(|p| *p == new).unwrap_or_else(|| {
            self.0.push(new);
            self.0.len() - 1
        })
    }
    fn apart(&self, a: usize, b: usize) -> bool {
        a != b && self.way(a).iter().zip(&self.way(b)).find(|(a, b)| a != b).is_some_and(|(a, b)| a.0 == b.0)
    }
}
#[derive(Debug)]
enum K {
    Join,
    Use(V),
    /// The sources, whether what was there is gone, and whether it may change what it leads to.
    Def(V, Vec<Src>, bool, Option<bool>),
    At(Root, Option<usize>, bool),
    /// The same for a field of what a variable leads to.
    In(V, usize, bool),
    /// The number of the function, if it is known, and what it gets: whether in what that leads
    /// to a value may become one of another kind.
    Call(Option<usize>, Vec<(V, bool)>),
    Dead(Vec<V>),
    /// A turn of a loop is over: what began in it begins anew.
    Anew(Vec<V>),
    /// This function got the mark; see `Made`.
    Gives(V, Option<usize>),
    Return(V),
    /// Into a global (None) or into what a parameter leads to.
    Keep(Option<V>, V),
    /// Into whatever the first one leads to.
    Store(V, V),
}
struct Ev {
    k: K,
    line: u32,
    to: Vec<usize>,
}
/// What is wrong with views of globals is known only with the whole program.
#[derive(Default)]
pub(crate) struct Flows {
    /// By function: globals it changes, functions it calls, globals its result may lead to.
    sets: HashMap<usize, BTreeSet<usize>>,
    calls: HashMap<usize, BTreeSet<Option<usize>>>,
    gives: HashMap<usize, BTreeSet<Root>>,
    /// What a call of a value may reach: functions and closures that are used as values. One that
    /// is only handed to a function is called there instead.
    pub values: BTreeSet<usize>,
    /// A view of a global that is used again behind a call: file, line, name, what it is of, the call.
    /// Without a name: it is lent to that call itself.
    over: Vec<(std::rc::Rc<str>, u32, Option<String>, Root, Option<usize>)>,
    past: Vec<Past>,
    /// Two things that this function gave are used by turns: file, line and what is wrong. That is right
    /// if they lead to no global.
    twice: Vec<(std::rc::Rc<str>, u32, String, usize)>,
    /// Functions of files with `unsafe`: nobody knows where what they give leads.
    raw: HashSet<usize>,
}
/// A ref that is used again after a mark went that was held when it was made. It is wrong if the
/// node lies in the arena of that mark: if its memory is from the function that the mark names, and
/// both have to do with the same global.
struct Past {
    file: std::rc::Rc<str>,
    line: u32,
    name: String,
    mark: String,
    /// The type of the mark, and how it was made.
    of: usize,
    made: Option<Made>,
    /// Which function got it, if it did not go by itself.
    by: Option<Option<usize>>,
    /// What gave the memory of the node, and of all that its fields lead to by their types.
    givers: Vec<usize>,
}

/// The number of the n-th closure in a function: behind all that functions have.
fn inner(me: usize, n: usize) -> usize {
    1 << 40 | me << 16 | n
}

/// Into which parameters the result leads.
pub(crate) fn leads(cx: &Cx, f: &ast::Func, t: &crate::sema::FnTy) -> Res<Option<Vec<usize>>> {
    let some: Vec<usize> = (0..t.params.len()).filter(|i| views(cx, &t.params[*i])).collect();
    if let Some(v) = &f.from {
        if !views(cx, &t.ret) {
            return err(f.line, "'from' stands behind a result that is a slice or has one in it");
        }
        let mut out = vec![];
        for (n, l) in v {
            let Some(i) = f.params.iter().position(|p| p.0 == *n) else { return err(*l, format!("'{n}' is not a parameter")) };
            if !some.contains(&i) {
                return err(*l, format!("nothing can lead into '{n}': it is neither lent nor a slice"));
            }
            out.push(i)
        }
        return Ok(Some(out));
    }
    if !views(cx, &t.ret) {
        return Ok(Some(vec![]));
    }
    if some.len() > 1 {
        let n: Vec<&str> = some.iter().map(|i| f.params[*i].0.as_str()).collect();
        cx.view(f.line, format!("'{}' has to say into which of {} it leads", f.name, n.join(", ")))
    }
    Ok(Some(some))
}
/// Whether there is a slice in it.
fn views(cx: &Cx, t: &Ty) -> bool {
    match t {
        Ty::Slice(..) | Ty::Lent(..) | Ty::Clo(_) => true,
        Ty::Struct(i, a) => a.iter().any(|t| views(cx, t)) || cx.structs[*i].fields.iter().any(|f| !matches!(f.1, Ty::Param(_)) && views(cx, &subst(&f.1, a))),
        Ty::Enum(i, a) => a.iter().any(|t| views(cx, t)) || cx.enums[*i].variants.iter().any(|v| v.1.iter().any(|f| !matches!(f, Ty::Param(_)) && views(cx, &subst(f, a)))),
        Ty::Arr(_, t) | Ty::List(_, t) => views(cx, t),
        _ => false,
    }
}
/// The functions that clean up what is in it, and whether one of them gets a slice.
fn drops(cx: &Cx, t: &Ty, out: &mut Vec<usize>) -> bool {
    match t {
        _ if !cx.own(t) => false,
        Ty::Struct(i, a) => {
            out.extend(cx.structs[*i].drop);
            let inner = cx.structs[*i].fields.iter().fold(false, |x, f| drops(cx, &subst(&f.1, a), out) || x);
            inner || cx.structs[*i].drop.is_some() && views(cx, t)
        }
        Ty::Enum(i, a) => cx.enums[*i].variants.iter().flat_map(|v| &v.1).fold(false, |x, f| drops(cx, &subst(f, a), out) || x),
        Ty::Arr(_, t) | Ty::List(_, t) => drops(cx, t, out),
        _ => false,
    }
}
/// Whether there is an enum in it that carries values: another variant, and they are something else.
fn turns(cx: &Cx, t: &Ty) -> bool {
    match t {
        Ty::Struct(i, a) => cx.structs[*i].fields.iter().any(|f| turns(cx, &subst(&f.1, a))),
        Ty::Enum(i, _) => cx.enums[*i].variants.iter().any(|v| !v.1.is_empty()),
        Ty::Arr(_, t) | Ty::List(_, t) | Ty::Slice(t, _) | Ty::Lent(t, _) => turns(cx, t),
        _ => false,
    }
}
/// Stands for the struct that `v` leads to: patterns have small numbers.
fn field_of(v: V) -> usize {
    usize::MAX - v
}
struct Make<'a, 'b> {
    f: &'a FnCx<'b>,
    evs: Vec<Ev>,
    /// What the next event comes after.
    cur: Vec<usize>,
    /// Variables and, behind them, values on their way.
    vars: usize,
    /// Of the loops around: where the next turn starts, and who leaves.
    loops: Vec<(usize, Vec<usize>)>,
    /// Variables with something in them that is cleaned up, the last one last, and how many of them
    /// there were when each of the loops began.
    open: Vec<V>,
    outside: Vec<usize>,
    /// The event at which such a variable gave its value away. Since `straight` one event came after
    /// the other.
    given: HashMap<V, usize>,
    straight: usize,
    /// The function around it, and what stands for this body in `Flows`: a closure is one of its own.
    me: usize,
    id: usize,
    part: bool,
    /// Where names of patterns and variables of `for p in &...` lead.
    leads: HashMap<V, Spot>,
    /// Names of patterns for what is right in a node, with the nodes of that type.
    firm: HashMap<V, Root>,
    /// Whether there is a mark in this body: only then is it of interest where a ref comes from.
    marked: bool,
    /// The marks that are held now, and for each loop around those that were when it began.
    held: BTreeSet<V>,
    outer: Vec<Outer>,
    /// The variables of this body that have begun.
    begun: Vec<V>,
    /// The marks that the call at hand gets.
    giving: Vec<V>,
    /// How marks were made, and what gave the memory that values on their way lead to.
    made: Vec<(V, Option<Made>)>,
    /// The marks of this body, the last call, and the last global that was lent
    /// in the call at hand.
    marks: BTreeSet<V>,
    last: Option<Made>,
    lent: Option<usize>,
    /// The next value goes to somebody for good: a slice to write through is no more where it was.
    gives: bool,
    from: HashMap<V, usize>,
}
/// A call: which function, unless that is only known when it runs, and the last global lent to it.
type Made = (Option<usize>, Option<usize>);
/// How many variables of a function may be marks. The ku version has a bit for each.
const MARKS: usize = 8;
/// Of a loop: how many variables began before it; the marks that were held before it, those that
/// every way out of it still holds, and those that some way does.
#[derive(Default)]
struct Outer {
    begun: usize,
    before: BTreeSet<V>,
    all: Option<BTreeSet<V>>,
    some: BTreeSet<V>,
}
impl Outer {
    fn leaves(&mut self, held: &BTreeSet<V>) {
        self.all = Some(self.all.as_ref().map_or_else(|| held.clone(), |a| a & held));
        self.some.extend(held)
    }
}
/// Whether this is a mark; gives its type.
fn mark(cx: &Cx, t: &Ty) -> Option<usize> {
    if let Ty::Struct(i, _) = t && cx.structs[*i].own && cx.structs[*i].room.is_some() { Some(*i) } else { None }
}
/// What gave the memory that a ref, or an Option of one, leads to.
fn giver(cx: &Cx, t: &Ty) -> Option<usize> {
    let r = match t {
        Ty::Enum(i, a) if let Some(n) = cx.niche(t) => subst(&cx.enums[*i].variants[n].1[0], a),
        _ => t.clone(),
    };
    match &r {
        Ty::Ref(t) => match &**t {
            Ty::Struct(i, _) => cx.structs[*i].room.map(|_| i * 2),
            Ty::Enum(i, _) => cx.enums[*i].room.map(|_| i * 2 + 1),
            _ => None,
        },
        _ => None,
    }
}
/// What gave the memory of a node of this type, and of all nodes that one leads to by the types of its fields.
fn givers(cx: &Cx, node: usize) -> Vec<usize> {
    fn go(cx: &Cx, t: &Ty, seen: &mut Vec<Ty>, out: &mut BTreeSet<usize>) {
        match t {
            Ty::Ref(t) | Ty::Arr(_, t) | Ty::Slice(t, _) | Ty::List(_, t) => go(cx, t, seen, out),
            Ty::Struct(i, a) if !seen.contains(t) => {
                seen.push(t.clone());
                if cx.structs[*i].node { out.extend(cx.structs[*i].room) }
                cx.structs[*i].fields.iter().for_each(|f| go(cx, &subst(&f.1, a), seen, out))
            }
            Ty::Enum(i, a) if !seen.contains(t) => {
                seen.push(t.clone());
                out.extend(cx.enums[*i].room);
                cx.enums[*i].variants.iter().flat_map(|v| &v.1).for_each(|f| go(cx, &subst(f, a), seen, out))
            }
            _ => (),
        }
    }
    let mut out = BTreeSet::new();
    let none = std::rc::Rc::new(vec![]);
    go(cx, &if node % 2 == 0 { Ty::Struct(node / 2, none) } else { Ty::Enum(node / 2, none) }, &mut vec![], &mut out);
    out.into_iter().collect()
}
/// The variables that get a mark somewhere in these statements, those without a name too. Gives how
/// many more places hold one for a time: `replace` has the new and the old one, `let _ =` what it gets.
fn marks(f: &FnCx, b: &mut [TS], out: &mut BTreeSet<V>) -> usize {
    fn ex(f: &FnCx, e: &mut TE, out: &mut BTreeSet<V>) -> usize {
        let mut more = if matches!(e.k, TEK::Replace(..)) && mark(f.cx, &f.res(&e.ty)).is_some() { 2 } else { 0 };
        if let TEK::Do(b, _) = &mut e.k {
            more += marks(f, b, out)
        }
        more + parts_of(e).into_iter().map(|e| ex(f, e, out)).sum::<usize>()
    }
    let mut more = 0;
    for s in b {
        if let TS::Expr(TE { k: TEK::Do(b, _), ty, .. }) = s
            && b.is_empty()
            && mark(f.cx, &f.res(ty)).is_some()
        {
            more += 1
        }
        let vars: Vec<V> = match s {
            TS::Init(TE { k: TEK::Local(v), .. }, _) | TS::Set(TE { k: TEK::Local(v), .. }, _) | TS::Decl(v) => vec![*v],
            TS::Take(_, l) => l.iter().map(|v| v.0).collect(),
            TS::MatchE(_, l, ..) => l.iter().flat_map(|w| &w.1).map(|v| v.0).collect(),
            _ => vec![],
        };
        out.extend(vars.into_iter().filter(|v| !f.vars[*v].param && mark(f.cx, &f.res(&f.vars[*v].ty)).is_some()));
        let (e, b) = inside_of(s);
        more += e.into_iter().map(|e| ex(f, e, out)).sum::<usize>();
        more += b.into_iter().map(|b| marks(f, b, out)).sum::<usize>()
    }
    more
}
type Vals = Vec<Src>;
impl Make<'_, '_> {
    fn ev(&mut self, k: K, line: u32) -> usize {
        let (n, there) = (self.evs.len(), !self.cur.is_empty());
        if matches!(k, K::Join) || self.cur.len() != 1 || self.cur[0] + 1 != n {
            self.straight = n
        }
        for c in std::mem::take(&mut self.cur) {
            self.evs[c].to.push(n)
        }
        self.evs.push(Ev { k, line, to: vec![] });
        // Behind a return nobody gets to anything, nor to where ways meet there.
        if n == 0 || there {
            self.cur = vec![n]
        }
        n
    }
    fn temp(&mut self) -> V {
        self.vars += 1;
        self.vars - 1
    }
    fn views(&self, t: &Ty) -> bool {
        views(self.f.cx, &self.f.res(t))
    }
    fn mine(&self, v: V) -> bool {
        let x = &self.f.vars[v];
        x.name.starts_with('.') || x.name.ends_with("$p") || x.lent != Lend::No || self.views(&x.ty) || self.giver(&x.ty).is_some()
    }
    /// Nothing without a mark in this body.
    fn giver(&self, t: &Ty) -> Option<usize> {
        if self.marked { giver(self.f.cx, &self.f.res(t)) } else { None }
    }
    /// A ref that comes from somewhere: it may lead to what was made since the marks that are held.
    fn since(&self, t: &Ty, line: u32) -> Vals {
        if self.giver(t).is_none() {
            return vec![];
        }
        self.held.iter().map(|m| Src::Loan(Loan { of: Root::Held(*m), part: None, change: false, line, pick: 0, inner: false })).collect()
    }
    fn close(&mut self, m: BTreeSet<V>, line: u32) {
        if !m.is_empty() && !self.cur.is_empty() {
            self.ev(K::Dead(m.into_iter().collect()), line);
        }
    }
    /// Where ways meet that hold these: what one of them has given away is not held any more, and
    /// goes here on the others.
    fn meet(&mut self, ways: &[BTreeSet<V>], line: u32) {
        let Some((first, rest)) = ways.split_first() else { return };
        self.held = rest.iter().fold(first.clone(), |a, b| &a & b);
        let some: BTreeSet<V> = ways.iter().flatten().copied().collect();
        self.close(&some - &self.held, line)
    }
    /// A mark is made; what was in the variable goes.
    fn holds(&mut self, v: V, line: u32) {
        if !self.marks.contains(&v) {
            return;
        }
        if self.held.remove(&v) {
            self.close([v].into(), line)
        }
        self.made.push((v, self.last));
        self.held.insert(v);
    }
    /// How many functions it is inside of.
    fn level(&self) -> usize {
        if self.id == self.me { 0 } else { (self.id & 0xffff) + 1 }
    }
    /// The variable gives its value away: from now on nobody cleans up what was in it.
    fn moved(&mut self, v: V, src: Vals, how: Option<bool>, line: u32) -> Vals {
        let t = self.named(src, how, line);
        self.ev(K::Def(v, vec![], true, None), line);
        vec![Src::Var(t)]
    }
    fn owns(&self, v: V) -> bool {
        self.f.cx.own(&self.f.res(&self.f.vars[v].ty)) && self.f.vars[v].lent == Lend::No
    }
    /// From now on there is something in it.
    fn gets(&mut self, v: V) {
        if self.owns(v) && self.f.vars[v].level == self.level() {
            self.given.remove(&v);
            if !self.open.contains(&v) {
                self.open.push(v)
            }
        }
    }
    /// It is cleaned up, unless its value went elsewhere.
    fn clean(&mut self, v: V, over: bool, line: u32) {
        // Who holds a mark is known on all ways; of a parameter, only whether nobody else got it.
        let marks = mark(self.f.cx, &self.f.res(&self.f.vars[v].ty)).is_some();
        if if marks { self.held.contains(&v) || self.f.vars[v].param && !self.given.contains_key(&v) } else { self.owns(v) && self.given.get(&v).is_none_or(|g| *g < self.straight) } {
            self.ends(&self.f.vars[v].ty.clone(), &[v], line);
            self.ev(K::Def(v, vec![], true, None), line);
        }
        if over && !marks {
            self.ev(K::Dead(vec![v]), 0);
        }
    }
    /// What is there in a variable is cleaned up: that uses it once more.
    fn ends(&mut self, t: &Ty, by: &[V], line: u32) {
        let mut out = vec![];
        if drops(self.f.cx, &self.f.res(t), &mut out) {
            by.iter().for_each(|v| _ = self.ev(K::Use(*v), line))
        }
        for d in out {
            self.ev(K::Call(Some(d), vec![]), line);
        }
    }
    /// Parts without a name are cleaned up where it is taken apart.
    fn unnamed(&mut self, e: &TE, f: &[Ty], binds: &[(V, usize)]) {
        if f.iter().enumerate().any(|(n, t)| self.f.cx.own(&self.f.res(t)) && !binds.iter().any(|b| b.1 == n)) {
            let v = if let TEK::Local(v) = e.k { vec![v] } else { vec![] };
            self.ends(&e.ty.clone(), &v, e.line)
        }
    }
    /// It was taken apart: nobody cleans up what was in it.
    fn empties(&mut self, e: &TE) {
        if let TEK::Local(v) = e.k
            && self.owns(v)
        {
            self.given.insert(v, self.evs.len());
            self.ev(K::Def(v, vec![], true, None), e.line);
        }
    }
    /// The function or a loop is left here, and `from` on they are cleaned up.
    fn leaves(&mut self, from: usize, line: Option<u32>) {
        for v in self.open[from..].iter().rev().copied().collect::<Vec<_>>() {
            self.clean(v, true, line.unwrap_or(self.f.vars[v].line))
        }
    }
    /// A value that was copied out of a place. Of what a global or a parameter leads to nobody knows
    /// where the slices in it lead: that is another place than the one they were in, which may get
    /// another value now.
    fn copied(&self, from: Spot, src: Vals, t: &Ty, may: bool, line: u32) -> Vals {
        let (of, part) = if let Root::Via(v) = from.0 { self.leads.get(&v).map_or(from, |s| *s) } else { from };
        if let Some(v) = match of { Root::Via(v) => Some(v), Root::Behind(v) if !self.f.vars[v].param => Some(v), _ => None } {
            let write = self.is_mut(t) != Some(false) || may;
            return src.into_iter().map(|s| if matches!(s, Src::Var(w) if w == v) && self.views(t) { Src::Load(v, self.solo(t), write) } else { s }).collect();
        }
        let far = match of {
            Root::Global(_) => true,
            Root::Behind(v) => self.f.vars[v].param,
            _ => false,
        };
        if !far || !self.views(t) {
            return src;
        }
        let mut out: Vals = src.iter().filter_map(|s| s.var()).map(Src::From).collect();
        // What nobody may write to stays as it is.
        if !matches!(of, Root::Global(_)) || self.is_mut(t) != Some(false) || may {
            out.push(Src::Loan(Loan { of, part: deeper(part), change: self.solo(t), line, pick: 0, inner: false }))
        }
        out
    }
    /// A pointer that has no name in the source.
    fn hidden(&self, e: &TE) -> bool {
        matches!((&e.k, self.f.res(&e.ty)), (TEK::Local(v), Ty::Ptr(_)) if self.f.vars[*v].name.starts_with('.'))
    }
    fn solo(&self, t: &Ty) -> bool {
        self.f.cx.solo(&self.f.res(t))
    }
    /// What is in a place, for who gets its address: that is not the place.
    fn in_it(&self, root: Option<Spot>, src: Vals) -> Vals {
        // What a pointer or slice itself has stands first.
        let far = match root {
            Some((Root::Via(_), _)) => true,
            Some((Root::Behind(v), _)) => matches!(self.f.res(&self.f.vars[v].ty), Ty::Slice(..)),
            _ => false,
        };
        let deep = root.is_some_and(|r| is_deep(r.1));
        src.into_iter().enumerate().map(|(i, s)| match s {
            Src::Var(v) if i == 0 && far && deep => Src::Out(v),
            Src::Var(v) if i > 0 || !far => Src::In(v),
            Src::Loan(l) => Src::Loan(Loan { inner: true, ..l }),
            s => s,
        }).collect()
    }
    /// Whether a slice to write through lies in this place, whatever it is taken for here.
    fn may_write(&self, e: &TE) -> bool {
        let cx = &self.f.cx;
        let t = match &e.k {
            TEK::Local(v) => self.f.vars[*v].ty.clone(),
            TEK::Global(g) => cx.globals[*g].1.clone(),
            TEK::Field(b, n) if let Ty::Struct(i, a) = self.f.res(&b.ty) => subst(&cx.structs[i].fields[*n].1, &a),
            TEK::Index(b, ..) | TEK::Deref(b) if let Ty::Slice(t, _) | Ty::Ptr(t) | Ty::Lent(t, _) | Ty::Ref(t) | Ty::Arr(_, t) | Ty::List(_, t) = self.f.res(&b.ty) => (*t).clone(),
            _ => return false,
        };
        self.is_mut(&t) == Some(true)
    }
    /// Who gets the address of a value with slices to write through in it sees what they lead to, and
    /// changes it if the value is lent to be changed.
    fn far(&self, root: Option<Spot>, t: &Ty, line: u32) -> Option<Src> {
        let root = if let (Root::Via(v), _) = root? { self.leads.get(&v).copied()? } else { root? };
        let (of, part) = behind(root);
        self.f.cx.solo(&self.f.res(t)).then(|| Src::Loan(Loan { of, part, change: false, line, pick: 0, inner: false }))
    }
    fn is_mut(&self, t: &Ty) -> Option<bool> {
        if let Ty::Slice(_, m) | Ty::Lent(_, m) = self.f.res(t) { Some(m) } else { None }
    }
    /// A value gets a name while the rest of the expression is worked out.
    fn named(&mut self, s: Vals, how: Option<bool>, line: u32) -> V {
        let t = self.temp();
        self.ev(K::Def(t, s, true, how), line);
        t
    }
    fn vals<'a>(&mut self, all: impl IntoIterator<Item = &'a mut TE>, gives: bool, line: u32) -> Vals {
        let mut t = vec![];
        for e in all {
            let how = self.is_mut(&e.ty);
            self.gives = gives;
            let s = self.val(e);
            if !s.is_empty() {
                t.push(self.named(s, how, line))
            }
        }
        for v in &t {
            self.ev(K::Use(*v), line);
        }
        t.into_iter().map(Src::Var).collect()
    }
    /// A value is worked out; what is in it comes back.
    fn val(&mut self, e: &mut TE) -> Vals {
        let s = self.val_(e);
        if self.giver(&e.ty).is_none() {
            return s;
        }
        match &e.k {
            TEK::Local(v) => vec![Src::Var(*v)],
            TEK::Cast(a) | TEK::Plain(a) if self.giver(&a.ty).is_some() => s,
            TEK::Make(..) | TEK::Do(..) => s,
            TEK::Replace(..) if !s.is_empty() => s,
            // What the node gets says where that leads (`TS::Init`).
            TEK::Cast(a) if matches!(a.k, TEK::Call(..)) => {
                let mut s = self.since(&e.ty, e.line);
                let n = self.giver(&e.ty).unwrap();
                for s in &mut s {
                    if let Src::Loan(l) = s { l.part = Some(ITSELF + n) }
                }
                s
            }
            _ => self.since(&e.ty, e.line),
        }
    }
    fn given_away(&mut self, e: &mut TE) -> Vals {
        self.gives = true;
        self.val(e)
    }
    fn val_(&mut self, e: &mut TE) -> Vals {
        let gives = std::mem::take(&mut self.gives) && matches!(e.k, TEK::Local(_));
        let line = e.line;
        let led = self.giver(&e.ty).is_some();
        // A pointer that lies in memory is raw; one just made knows what it is of.
        let raw = matches!(e.k, TEK::Global(_) | TEK::Field(..) | TEK::Index(..) | TEK::Deref(_));
        let keeps = self.views(&e.ty) || matches!(self.f.res(&e.ty), Ty::Ptr(_)) && !raw;
        let own = self.f.cx.own(&self.f.res(&e.ty));
        let how = self.is_mut(&e.ty);
        match &mut e.k {
            TEK::Func(n) => {
                self.f.cx.flows.borrow_mut().values.insert(*n);
                vec![]
            }
            TEK::Int(_) | TEK::Str(_) | TEK::Empty | TEK::At(_) | TEK::Is(..) => vec![],
            TEK::Local(_) | TEK::Global(_) | TEK::Field(..) | TEK::Index(..) | TEK::Deref(_) => {
                let (root, mut src) = self.read(e, true);
                if let Some((r, part)) = root {
                    self.done_in(r, part, own, line);
                    if let (TEK::Local(v), true) = (&e.k, own)
                        && self.held.remove(v)
                    {
                        self.giving.push(*v)
                    }
                    // Another way to change the same.
                    if how == Some(true) && !gives || how == Some(false) && self.may_write(e) {
                        let (of, part) = behind((r, part));
                        src.push(Src::Loan(Loan { of, part, change: how == Some(true), line, pick: 0, inner: false }))
                    }
                }
                if own && let TEK::Local(v) = e.k {
                    self.given.insert(v, self.evs.len());
                }
                if !keeps {
                    return vec![];
                }
                if own && let TEK::Local(v) = e.k {
                    return self.moved(v, src, how, line);
                }
                match root {
                    Some(r) if !matches!(e.k, TEK::Local(_)) => self.copied(r, src, &e.ty.clone(), self.may_write(e), line),
                    _ => src,
                }
            }
            TEK::Closure(n) => {
                let n = *n;
                self.f.cx.flows.borrow_mut().values.insert(inner(self.me, n));
                let mut out = vec![];
                let all: Vec<(V, bool)> = self.f.clos[n].caught.iter().map(|c| (c.0, changed(self.f, &self.f.clos[n].body, c.0))).collect();
                // What it changes may not be what something else in it looks at.
                for (v, _) in all.iter().filter(|x| x.1) {
                    let of = if self.leads.contains_key(v) { Root::Via(*v) } else if self.f.vars[*v].lent != Lend::No { Root::Behind(*v) } else { Root::Local(*v) };
                    self.ev(K::At(of, None, true), line);
                }
                for (v, change) in all {
                    self.ev(K::Use(v), line);
                    let (of, part) = if let Some(s) = self.leads.get(&v) { *s } else if self.f.vars[v].lent != Lend::No { (Root::Behind(v), None) } else { (Root::Local(v), None) };
                    out.push(Src::Loan(Loan { of, part, change, line, pick: 0, inner: false }));
                    if self.mine(v) {
                        out.push(Src::Var(v))
                    }
                    if let Root::Local(w) = of
                        && w != v
                        && self.mine(w)
                    {
                        self.ev(K::Use(w), line);
                        out.push(Src::Var(w))
                    }
                }
                out
            }
            TEK::Addr(p, _) => {
                let (root, src) = self.read(p, false);
                let mut src = self.in_it(root, src);
                if let Some((Root::Global(g), _)) = root {
                    self.lent = Some(g)
                }
                // What is right in a node and cannot turn is always there.
                let firm = matches!(root, Some((Root::Global(g), _)) if g >= NODES) && !turns(self.f.cx, &self.f.res(&p.ty));
                if let Some((r, part)) = root
                    && !firm
                    && !matches!(r, Root::Via(_))
                {
                    src.push(Src::Loan(Loan { of: r, part, change: false, line, pick: 0, inner: false }))
                }
                src.extend(self.far(root, &p.ty, line));
                src
            }
            TEK::Half(a, first) => {
                let first = *first;
                let s = self.val(a);
                if first { s } else { vec![] }
            }
            TEK::Slice(p, n) => {
                let s = self.val(p);
                self.val(n);
                match how {
                    Some(h) if !s.is_empty() => {
                        let t = self.named(s, Some(h), line);
                        vec![Src::Var(t)]
                    }
                    _ => s,
                }
            }
            TEK::Cast(a) | TEK::Plain(a) => {
                let s = self.val(a);
                if keeps || led { s } else { vec![] }
            }
            // The length is read together with the address.
            TEK::Un(_, a) | TEK::Panic(a) | TEK::Check(a, ..) => {
                self.val(a);
                vec![]
            }
            TEK::Bin(BinOp::LAnd | BinOp::LOr, a, b) => {
                self.val(a);
                let skip = self.cur.clone();
                self.val(b);
                self.cur.extend(skip);
                self.ev(K::Join, line);
                vec![]
            }
            // How far a chain has come: nobody looks at what is there.
            TEK::Bin(BinOp::Ne, a, b) if self.hidden(a) && self.hidden(b) => vec![],
            TEK::Bin(_, a, b) => {
                let mut s = self.val(a);
                s.extend(self.val(b));
                if keeps { s } else { vec![] }
            }
            TEK::Make(_, a) => self.vals(a, true, line),
            TEK::Replace(p, v) => {
                let h = self.is_mut(&v.ty);
                self.last = None;
                let s = self.given_away(v);
                let t = self.named(s, h, line);
                let (root, src) = self.read(p, true);
                let src = if let Some(r) = root { self.copied(r, src, &e.ty.clone(), true, line) } else { src };
                let old = self.named(src, how, line);
                if let Some((r, part)) = root {
                    self.ev(K::At(r, part, true), line);
                }
                if let TEK::Local(v) = p.k
                    && self.held.remove(&v)
                {
                    self.giving.push(v)
                }
                self.store(p, t, root, led, line);
                if let TEK::Local(v) = p.k {
                    self.holds(v, line)
                }
                if keeps || led && matches!(root, Some((Root::Local(v), _)) if self.mine(v)) { vec![Src::Var(old)] } else { vec![] }
            }
            TEK::Do(b, x) => {
                // A part of a slice: whether it is to change is said by the part.
                let was = std::mem::replace(&mut self.part, matches!(x.k, TEK::Slice(..)));
                self.block(b);
                self.part = was;
                self.val(x)
            }
            TEK::Show(x, _, to) => {
                self.val(x);
                for v in to {
                    self.val(v);
                }
                vec![]
            }
            TEK::Call(..) | TEK::CallP(..) => {
                let (lent, from, id, args): (Vec<Lend>, Option<Vec<usize>>, Option<usize>, &mut Vec<TE>) = match &mut e.k {
                    TEK::Call(f, a) => (self.f.cx.sigs[*f].lent().collect(), self.f.cx.froms[*f].clone(), Some(*f), a),
                    TEK::CallP(f, a) => {
                        self.val(f);
                        let l = match self.f.res(&f.ty) {
                            Ty::Fn(t) | Ty::Clo(t) => t.lent().collect(),
                            _ => vec![Lend::No; a.len()],
                        };
                        (l, None, None, a)
                    }
                    _ => unreachable!(),
                };
                // Closures and functions it gets, which it calls.
                let mut within = vec![];
                let giving = std::mem::take(&mut self.giving);
                let around = self.lent.take();
                let (mut t, mut later, mut other) = (vec![], vec![], vec![]);
                let deep: Vec<bool> = args.iter().map(|a| match self.f.res(&a.ty) {
                    t => turns(self.f.cx, &t),
                }).collect();
                for (i, a) in args.iter_mut().enumerate() {
                    let h = match lent.get(i) {
                        Some(Lend::Read) => Some(false),
                        Some(Lend::Write) => Some(true),
                        _ => self.is_mut(&a.ty),
                    };
                    let h = if matches!(a.k, TEK::Closure(_)) { None } else { h };
                    let handed = match &a.k {
                        TEK::Closure(n) if matches!(self.f.res(&a.ty), Ty::Clo(_)) => Some(inner(self.me, *n)),
                        TEK::Plain(f) if let TEK::Func(n) = f.k => Some(n),
                        _ => None,
                    }.filter(|n| !self.f.cx.flows.borrow().values.contains(n));
                    let s = self.val(a);
                    // It may put another one there.
                    if let (TEK::Addr(p, _), Some(Lend::Write)) = (&a.k, lent.get(i))
                        && let TEK::Local(v) = p.k
                    {
                        other.push(v)
                    }
                    if let Some(n) = handed {
                        self.f.cx.flows.borrow_mut().values.remove(&n);
                    }
                    within.extend(handed);
                    // Of what is lent only the address was taken; it counts from the call on.
                    if lent.get(i).is_some_and(|l| *l != Lend::No) && matches!(a.k, TEK::Addr(..)) {
                        later.push((i, s, h));
                        t.push(None);
                        continue;
                    }
                    t.push(if s.is_empty() { None } else { Some(self.named(s, h, line)) });
                    if let (Some(Some(t)), Some(g)) = (t.last(), self.giver(&a.ty)) {
                        self.from.insert(*t, g);
                    }
                }
                self.last = Some((id, std::mem::replace(&mut self.lent, around)));
                for (i, s, h) in later {
                    if !s.is_empty() {
                        t[i] = Some(self.named(s, h, line))
                    }
                }
                for v in t.iter().flatten() {
                    self.ev(K::Use(*v), line);
                }
                let given: Vec<_> = t.iter().zip(deep).filter_map(|(t, d)| t.map(|t| (t, d))).collect();
                self.ev(K::Call(id, given.clone()), line);
                for n in within {
                    self.ev(K::Call(Some(n), given.clone()), line);
                }
                for m in std::mem::replace(&mut self.giving, giving) {
                    self.ev(K::Gives(m, id), line);
                }
                for v in other {
                    self.holds(v, line)
                }
                if !self.views(&e.ty) {
                    return vec![];
                }
                let from = from.unwrap_or_else(|| (0..t.len()).collect());
                let mut out: Vals = from.iter().filter_map(|i| t[*i]).map(Src::Var).collect();
                if let Some(f) = id {
                    out.push(Src::Loan(Loan { of: Root::Static(f), part: None, change: self.solo(&e.ty), line, pick: 0, inner: false }))
                }
                let r = self.named(out, how, line);
                vec![Src::Var(r)]
            }
        }
    }
    /// Where this address or slice leads, as far as that stands in the source: what the patterns
    /// and variables without a name lead to is in `leads`.
    fn base(&self, e: &TE) -> Option<Spot> {
        match &e.k {
            TEK::Do(_, x) | TEK::Slice(x, _) | TEK::Bin(_, x, _) => self.base(x),
            TEK::Addr(p, _) => self.spot(p),
            TEK::Local(v) if let Some(s) = self.leads.get(v) => Some(*s),
            TEK::Half(a, _) => self.base(a),
            _ if self.is_mut(&e.ty) == Some(true) && e.place() => self.spot(e).map(behind),
            _ => None,
        }
    }
    /// The place without a variable to follow.
    fn spot(&self, e: &TE) -> Option<Spot> {
        match &e.k {
            TEK::Local(v) => Some((Root::Local(*v), None)),
            TEK::Global(g) => Some((Root::Global(*g), None)),
            TEK::Field(b, n) => {
                let top = matches!(b.k, TEK::Local(_) | TEK::Global(_) | TEK::Deref(_)) && matches!(self.f.res(&b.ty), Ty::Struct(..));
                self.spot(b).map(|s| if top { (s.0, Some(*n)) } else { s })
            }
            TEK::Index(b, _, true) => self.spot(b),
            TEK::Deref(b) if let Some(r) = nodes(&self.f.res(&b.ty)) => Some((r, None)),
            TEK::Deref(b) if let TEK::Local(v) = b.k && self.f.vars[v].lent != Lend::No && self.f.vars[v].param => Some((Root::Behind(v), None)),
            TEK::Index(b, ..) | TEK::Deref(b) => self.base(b),
            _ => None,
        }
    }
    /// Whose memory this place is in, and what a value there may have in it.
    fn place(&mut self, e: &mut TE) -> (Option<(Root, Option<usize>)>, Vals) {
        match &mut e.k {
            TEK::Local(v) => {
                let v = *v;
                self.ev(K::Use(v), e.line);
                (Some((Root::Local(v), None)), if self.mine(v) { vec![Src::Var(v)] } else { vec![] })
            }
            TEK::Global(g) => {
                let g = *g;
                let t = &self.f.cx.globals[g];
                (Some((Root::Global(g), None)), if t.2 && !matches!(t.1, Ty::Slice(_, false)) && self.views(&t.1) { vec![Src::Loan(Loan { of: Root::Global(g), part: deeper(None), change: false, line: e.line, pick: 0, inner: false })] } else { vec![] })
            }
            TEK::Field(b, n) if b.place() => {
                let n = *n;
                let top = matches!(b.k, TEK::Local(_) | TEK::Global(_) | TEK::Deref(_)) && matches!(self.f.res(&b.ty), Ty::Struct(..));
                let (r, src) = self.place(b);
                (r.map(|r| if top { (r.0, Some(n)) } else { r }), src)
            }
            TEK::Field(b, _) => (None, self.val(b)),
            TEK::Index(b, i, true) => {
                let r = if b.place() { self.place(b) } else { (None, self.val(b)) };
                self.val(i);
                r
            }
            TEK::Deref(b) if let TEK::Local(v) = b.k && let Some(r) = self.firm.get(&v).copied() => {
                self.ev(K::Use(v), e.line);
                (Some((r, None)), vec![])
            }
            TEK::Deref(b) if let Some(r) = nodes(&self.f.res(&b.ty)) => {
                let s = self.val(b);
                (Some((r, None)), if self.marked { s } else { vec![] })
            }
            TEK::Index(..) | TEK::Deref(_) => {
                let line = e.line;
                let (b, i) = match &mut e.k {
                    TEK::Index(b, i, _) => (b, Some(i)),
                    TEK::Deref(b) => (b, None),
                    _ => unreachable!(),
                };
                // A slice, or a &T: what is done there is done where that leads.
                let view = matches!(self.f.res(&b.ty), Ty::Lent(..));
                let r = match &mut b.k {
                    k if view && !matches!(k, TEK::Local(_)) => self.led(b, line),
                    TEK::Half(a, _) if a.place() => self.led(a, line),
                    TEK::Local(v) if self.mine(*v) => {
                        let v = *v;
                        self.ev(K::Use(v), e.line);
                        (Some((if self.f.vars[v].lent != Lend::No && self.f.vars[v].param { Root::Behind(v) } else { Root::Via(v) }, None)), vec![Src::Var(v)])
                    }
                    TEK::Half(..) => self.led(b, line),
                    _ => (None, self.val(b)),
                };
                if let Some(i) = i {
                    self.val(i);
                }
                r
            }
            _ => (None, self.val(e)),
        }
    }
    /// Where this slice or `&T` leads: one that lies somewhere, or one that was made on the spot.
    fn led(&mut self, a: &mut TE, line: u32) -> (Option<Spot>, Vals) {
        if a.place() {
            let change = self.is_mut(&a.ty) == Some(true);
            let (root, src) = self.read(a, true);
            if let Some((r, part)) = root {
                self.ev(K::At(r, part, false), line);
            }
            return (if change { root.map(behind) } else { None }, src);
        }
        let line = a.line;
        let src = self.val(a);
        if src.is_empty() {
            return (None, src);
        }
        let t = self.named(src, Some(false), line);
        match self.base(a) {
            Some(s) => self.leads.insert(t, s),
            // The number is that of another one in the function around this.
            None => self.leads.remove(&t),
        };
        (Some((Root::Via(t), None)), vec![Src::Var(t)])
    }
    /// The same for a place that is read. What is read through a pointer is what the variable has
    /// to which that leads; a copy has nothing of the pointer, but what is done through it is done in
    /// the name of that.
    fn read(&mut self, e: &mut TE, copy: bool) -> (Option<Spot>, Vals) {
        let (r, mut src) = self.place(e);
        if self.views(&e.ty)
            && let Some((Root::Via(v), _)) = r
            && let Some((Root::Local(w), _)) = self.leads.get(&v).copied()
            && self.mine(w)
        {
            self.ev(K::Use(w), e.line);
            if copy {
                src = vec![Src::From(v)]
            }
            src.push(Src::Var(w))
        }
        (r, src)
    }
    /// Something is done in this place.
    fn done_in(&mut self, r: Root, part: Option<usize>, change: bool, line: u32) {
        let k = if let (Root::Via(v), Some(n)) = (r, part) { K::In(v, n, change) } else { K::At(r, part, change) };
        self.ev(k, line);
    }
    /// `v` leads to this place, or to where the variable leads that the place is behind.
    fn lead(&mut self, v: V, to: Option<Spot>) {
        let to = if let Some((Root::Via(w), _)) = to { self.leads.get(&w).copied() } else { to };
        if let Some(s) = to {
            self.leads.insert(v, s);
        }
    }
    /// The value `t` goes to this place.
    fn store(&mut self, l: &TE, t: V, root: Option<(Root, Option<usize>)>, whole: bool, line: u32) {
        let root = root.map(|r| if let Root::Via(v) = r.0 { self.leads.get(&v).copied().unwrap_or(r) } else { r });
        match root.map(|r| r.0) {
            Some(Root::Local(v)) if self.mine(v) => {
                let whole = whole && matches!(l.k, TEK::Local(_));
                self.ev(K::Def(v, vec![Src::Var(t)], whole, None), line);
            }
            Some(Root::Global(_)) => {
                self.ev(K::Keep(None, t), line);
            }
            Some(Root::Behind(v)) if self.f.vars[v].param => {
                self.ev(K::Keep(Some(v), t), line);
            }
            Some(Root::Behind(v) | Root::Via(v)) => {
                self.ev(K::Store(v, t), line);
            }
            _ => (),
        }
    }
    fn block(&mut self, b: &mut [TS]) {
        for s in b {
            self.stmt(s)
        }
    }
    fn turn(&mut self, line: u32, f: impl FnOnce(&mut Self)) {
        let head = self.ev(K::Join, line);
        self.loops.push((head, vec![]));
        self.outer.push(Outer { begun: self.begun.len(), before: self.held.clone(), ..Outer::default() });
        self.outside.push(self.open.len());
        f(self);
        self.anew();
        for c in std::mem::take(&mut self.cur) {
            self.evs[c].to.push(head)
        }
        self.cur = self.loops.pop().unwrap().1;
        self.outside.pop();
        self.ev(K::Join, line);
        self.left(line)
    }
    /// The condition of a loop, which may end it.
    fn may_leave(&mut self) {
        let out = self.cur.clone();
        self.loops.last_mut().unwrap().1.extend(out);
        self.outer.last_mut().unwrap().leaves(&self.held)
    }
    /// Behind a loop.
    fn left(&mut self, line: u32) {
        let o = self.outer.pop().unwrap();
        self.held = o.all.map_or(BTreeSet::new(), |a| &a & &o.before);
        self.close(&(&o.some & &o.before) - &self.held, line)
    }
    fn stmt(&mut self, s: &mut TS) {
        match s {
            TS::Init(l, e) => {
                self.last = None;
                // A node is new: nothing looks at it yet. It keeps what it gets.
                if let TEK::Deref(b) = &l.k
                    && nodes(&self.f.res(&b.ty)).is_some()
                {
                    let line = l.line;
                    let s = self.val(e);
                    let t = self.named(s, None, line);
                    if self.views(&l.ty) {
                        self.ev(K::Keep(None, t), line);
                    }
                    // From here on it leads to more than itself.
                    if let TEK::Local(v) = b.k
                        && self.marked
                    {
                        self.ev(K::Def(v, vec![Src::Var(t)], false, None), line);
                    }
                    return;
                }
                let TEK::Local(v) = l.k else { return self.set(l, e) };
                self.begun.push(v);
                let line = e.line;
                let how = if self.part && e.place() { self.is_mut(&l.ty).map(|_| false) } else { self.is_mut(&l.ty) };
                // What is done through a pointer counts where it is done.
                let how = if matches!(self.f.res(&l.ty), Ty::Ptr(_)) { Some(false) } else { how };
                self.gives = !self.f.vars[v].name.starts_with('.') || self.f.vars[v].name == ".m";
                let s = self.val(e);
                self.gets(v);
                // What is done through a pointer that stays the same is done to what it leads to.
                let x = &self.f.vars[v];
                if x.name.starts_with('.') && !matches!(self.f.res(&l.ty), Ty::Lent(..))
                    && let Some(s) = self.base(e)
                {
                    self.leads.insert(v, s);
                }
                if self.mine(v) {
                    self.ev(K::Def(v, s, true, how), line);
                }
                self.holds(v, line)
            }
            TS::Set(l, e) => self.set(l, e),
            TS::Update(l, e) => {
                self.val(e);
                let (r, _) = self.place(l);
                if let Some((r, part)) = r {
                    self.done_in(r, part, true, l.line);
                }
            }
            TS::Expr(e) => {
                self.val(e);
                self.ends(&e.ty.clone(), &[], e.line)
            }
            TS::If(c, a, b) => {
                let line = c.line;
                self.val(c);
                let (from, had) = (self.cur.clone(), self.held.clone());
                let mut ways = vec![];
                self.way(a, &mut ways);
                let end = std::mem::replace(&mut self.cur, from);
                self.held = had;
                self.way(b, &mut ways);
                self.cur.extend(end);
                self.ev(K::Join, line);
                self.meet(&ways, line)
            }
            TS::While(c, b) => {
                let line = c.line;
                self.turn(line, |s| {
                    s.val(c);
                    s.may_leave();
                    s.block(b)
                })
            }
            TS::Loop(b, _) => self.turn(0, |s| s.block(b)),
            TS::Steps(c, _, b, step) => {
                // What comes after a turn is seen by `continue` too; a turn that starts there does.
                let step2 = &mut step.clone();
                let head = self.ev(K::Join, 0);
                self.loops.push((head, vec![]));
                self.outer.push(Outer { begun: self.begun.len(), before: self.held.clone(), ..Outer::default() });
                self.outside.push(self.open.len());
                if let Some(c) = c {
                    self.val(c);
                    self.may_leave()
                }
                self.block(b);
                self.block(step2);
                self.anew();
                for c in std::mem::take(&mut self.cur) {
                    self.evs[c].to.push(head)
                }
                self.cur = self.loops.pop().unwrap().1;
                self.outside.pop();
                self.ev(K::Join, 0);
                self.left(0)
            }
            TS::For(_, a, b, body) => {
                self.val(a);
                self.val(b);
                self.turn(0, |s| {
                    s.may_leave();
                    s.block(body)
                })
            }
            TS::Each(p, x, a, _, body) => {
                let (p, line) = (*p, a.line);
                // What each turn finds there, when it is copied.
                let mut there = vec![Src::Var(p)];
                let mut from = (Root::Via(p), None);
                // One with a name is a value like any other; what is done through the compiler's own counts
                // where it is done.
                let named = self.is_mut(&self.f.vars[p].ty);
                let src = if matches!(self.f.res(&a.ty), Ty::Slice(..)) {
                    let s = self.val(a);
                    if let Some(s) = self.base(a) {
                        if named.is_none() { self.leads.insert(p, s); }
                        if let Root::Local(v) = s.0
                            && self.mine(v)
                        {
                            (there, from) = (vec![Src::Var(v)], s)
                        }
                    }
                    s
                } else {
                    let (r, src) = if a.place() { self.read(a, false) } else { (None, self.val(a)) };
                    if named.is_none() { self.lead(p, r) }
                    there = src.clone();
                    let mut src = self.in_it(r, src);
                    from = r.unwrap_or(from);
                    if let Some((r, part)) = r
                        && !matches!(r, Root::Via(_))
                    {
                        src.push(Src::Loan(Loan { of: r, part, change: false, line, pick: 0, inner: false }))
                    }
                    src
                };
                self.ev(K::Def(p, src, true, named.or(Some(false))), line);
                self.turn(line, |s| {
                    s.ev(K::Use(p), line);
                    s.may_leave();
                    if let Some(x) = *x
                        && s.mine(x)
                    {
                        let t = s.f.vars[x].ty.clone();
                        let how = s.is_mut(&t);
                        // What a variable has in it, or what somebody else has there.
                        let src = match s.leads.get(&p) {
                            Some((Root::Local(w), _)) if how != Some(true) => vec![Src::Var(*w)],
                            // What is done through it is done in the name of the one that goes along there.
                            _ => [s.copied(from, there, &t, false, line), vec![Src::From(p)]].concat(),
                        };
                        s.ev(K::Def(x, src, true, how), line);
                    }
                    s.block(body)
                })
            }
            TS::Match(e, arms, o, full) => {
                self.val(e);
                let line = e.line;
                let (from, had) = (self.cur.clone(), self.held.clone());
                let (mut ends, mut ways) = (vec![], vec![]);
                for (_, b) in arms {
                    self.cur = from.clone();
                    self.held = had.clone();
                    self.way(b, &mut ways);
                    ends.append(&mut self.cur)
                }
                if !*full {
                    self.cur = from;
                    self.held = had;
                    self.way(o, &mut ways);
                    ends.append(&mut self.cur)
                }
                self.cur = ends;
                self.ev(K::Join, line);
                self.meet(&ways, line)
            }
            TS::MatchE(e, arms, o, full) => {
                let line = e.line;
                let (root, src) = if e.place() { self.read(e, false) } else { (None, self.val(e)) };
                let given = arms.iter().any(|a| a.1.iter().any(|b| self.f.cx.own(&self.f.res(&self.f.vars[b.0].ty))));
                if let Some((r, part)) = root {
                    self.done_in(r, part, given, line);
                }
                let (from, had) = (self.cur.clone(), self.held.clone());
                let (mut ends, mut ways) = (vec![], vec![]);
                let id = self.evs.len();
                let all: Vec<Vec<Ty>> = match self.f.res(&e.ty) {
                    Ty::Enum(i, a) => self.f.cx.enums[i].variants.iter().map(|v| v.1.iter().map(|t| subst(t, &a)).collect()).collect(),
                    _ => vec![],
                };
                let mut left = !*full;
                for (tags, binds, b) in arms {
                    left |= !binds.iter().any(|b| self.owns(b.0));
                    self.cur = from.clone();
                    self.held = had.clone();
                    for (v, at) in binds.iter() {
                        self.begun.push(*v);
                        self.gets(*v);
                        if let Some((r, _)) = root
                            && self.f.vars[*v].lent != Lend::No
                            && self.f.cx.node(&self.f.res(&e.ty))
                        {
                            // The kind of a node stays, so the name always leads to what it did. It is
                            // as good as the ref, and nothing has to be kept from changing.
                            self.firm.insert(*v, r);
                            self.ev(K::Def(*v, src.clone(), true, None), line);
                            continue;
                        }
                        if self.f.vars[*v].lent != Lend::No {
                            self.lead(*v, root);
                            let mut src = self.in_it(root, src.clone());
                            if let Some((of, part)) = root
                                && !matches!(of, Root::Via(_))
                            {
                                src.push(Src::Loan(Loan { of, part, change: false, line, pick: 0, inner: false }))
                            }
                            src.extend(self.far(root, &e.ty, line));
                            let mut all = self.named(src, Some(false), line);
                            if let Some((Root::Via(w), n)) = root && let Some(n) = field(n) {
                                all = self.named(vec![Src::Part(all, field_of(w), n)], Some(false), line)
                            }
                            // What is done through it counts where it is done.
                            self.ev(K::Def(*v, vec![Src::Part(all, id, *at)], true, Some(false)), line);
                        } else if self.mine(*v) {
                            let t = self.f.vars[*v].ty.clone();
                            let how = self.is_mut(&t);
                            let src = self.part_of(*v, root, &src, line);
                            let src = if let Some(r) = root { self.copied(r, src, &t, false, line) } else { src };
                            self.ev(K::Def(*v, src, true, how), line);
                        }
                    }
                    if binds.iter().any(|b| self.owns(b.0)) {
                        self.unnamed(e, &all[tags[0] as usize], binds);
                        self.empties(e)
                    }
                    self.way(b, &mut ways);
                    ends.append(&mut self.cur)
                }
                if !*full {
                    self.cur = from;
                    self.held = had;
                    self.way(o, &mut ways);
                    ends.append(&mut self.cur)
                }
                self.cur = ends;
                self.ev(K::Join, line);
                self.meet(&ways, line);
                if left && !e.place() {
                    self.ends(&e.ty.clone(), &[], line)
                }
            }
            TS::Take(e, binds) => {
                let line = e.line;
                let (root, src) = if e.place() { self.read(e, false) } else { (None, self.val(e)) };
                if let Some((r, part)) = root {
                    // What gets no name stays where it is, but for what only its own file takes apart.
                    let Ty::Struct(i, _) = self.f.res(&e.ty) else { unreachable!() };
                    let own = self.f.cx.structs[i].own || binds.iter().any(|b| self.owns(b.0));
                    self.ev(K::At(r, part, own), line);
                }
                for (v, _) in binds.iter() {
                    self.begun.push(*v);
                    self.gets(*v);
                    if self.mine(*v) {
                        let t = self.f.vars[*v].ty.clone();
                        let how = self.is_mut(&t);
                        let src = self.part_of(*v, root, &src, line);
                        let src = if let Some(r) = root { self.copied(r, src, &t, false, line) } else { src };
                        self.ev(K::Def(*v, src, true, how), line);
                    }
                }
                let Ty::Struct(i, a) = self.f.res(&e.ty) else { unreachable!() };
                let d = &self.f.cx.structs[i];
                let f: Vec<Ty> = d.fields.iter().map(|f| subst(&f.1, &a)).collect();
                if d.own || !e.place() || binds.iter().any(|b| self.owns(b.0)) {
                    self.unnamed(e, &f, binds);
                    self.empties(e)
                }
            }
            TS::Break => {
                self.leaves(*self.outside.last().unwrap_or(&0), None);
                self.turn_ends();
                if let Some(o) = self.outer.last_mut()
                    && !self.cur.is_empty()
                {
                    o.leaves(&self.held)
                }
                let c = std::mem::take(&mut self.cur);
                if let Some(l) = self.loops.last_mut() {
                    l.1.extend(c)
                }
            }
            TS::Continue => {
                self.leaves(*self.outside.last().unwrap_or(&0), None);
                self.turn_ends();
                self.anew();
                let c = std::mem::take(&mut self.cur);
                if let Some(h) = self.loops.last().map(|l| l.0) {
                    for c in c {
                        self.evs[c].to.push(h)
                    }
                }
            }
            TS::Return(e) => {
                let line = e.as_ref().map(|e| e.line);
                if let Some(e) = e {
                    let how = self.is_mut(&e.ty);
                    let line = e.line;
                    let keeps = self.views(&e.ty);
                    let s = self.given_away(e);
                    let giver = self.giver(&e.ty);
                    if keeps || giver.is_some() {
                        let t = self.named(s, how, line);
                        if let Some(g) = giver {
                            self.from.insert(t, g);
                        }
                        self.close(self.held.clone(), line);
                        self.ev(if keeps { K::Return(t) } else { K::Use(t) }, line);
                    }
                }
                self.leaves(0, line);
                self.cur.clear()
            }
            TS::Never => self.cur.clear(),
            // Nobody gets there behind a return.
            TS::End(_) if self.cur.is_empty() => (),
            TS::End(v) => {
                for v in v.iter().rev() {
                    self.clean(*v, true, self.f.vars[*v].line);
                    // A mark that was given away does not go here.
                    if self.held.remove(v) {
                        self.ev(K::Dead(vec![*v]), 0);
                    }
                    self.open.retain(|o| o != v)
                }
            }
            TS::Decl(v) => self.begun.push(*v),
            TS::Fail | TS::Point(_) => (),
        }
    }
    /// One of several ways: the marks that it holds at its end, if it gets there.
    fn way(&mut self, b: &mut [TS], ways: &mut Vec<BTreeSet<V>>) {
        self.block(b);
        if !self.cur.is_empty() {
            ways.push(self.held.clone())
        }
    }
    /// What is made in a turn goes at the end of it.
    fn turn_ends(&mut self) {
        if let Some(o) = self.outer.last() {
            let m = &self.held - &o.before;
            self.held = &self.held & &o.before;
            self.close(m, 0)
        }
        let v: Vec<V> = self.of_turn().into_iter().filter(|v| mark(self.f.cx, &self.f.res(&self.f.vars[*v].ty)).is_none()).collect();
        if !v.is_empty() {
            self.ev(K::Dead(v), 0);
        }
    }
    fn of_turn(&self) -> Vec<V> {
        if self.cur.is_empty() { vec![] } else { self.begun[self.outer.last().map_or(0, |o| o.begun)..].to_vec() }
    }
    fn anew(&mut self) {
        let v = self.of_turn();
        if !v.is_empty() {
            self.ev(K::Anew(v), 0);
        }
    }
    /// A name of a pattern: a ref out of a variable is what that has, one out of anything else
    /// comes from somewhere.
    fn part_of(&self, v: V, root: Option<Spot>, src: &Vals, line: u32) -> Vals {
        let t = &self.f.vars[v].ty;
        if self.giver(t).is_none() || matches!(root, Some((Root::Local(w), _)) if self.giver(&self.f.vars[w].ty).is_some()) { src.clone() } else { self.since(t, line) }
    }
    fn set(&mut self, l: &mut TE, e: &mut TE) {
        let line = l.line;
        let how = self.is_mut(&l.ty);
        self.last = None;
        let s = self.given_away(e);
        let t = self.named(s, how, line);
        // A variable as a whole is not used by getting a value.
        let (root, src) = if let TEK::Local(v) = l.k { (Some((Root::Local(v), None)), vec![Src::Var(v)]) } else {
            let (at, own) = (self.evs.len(), within(l));
            let r = self.place(l);
            // Nor is the rest of it when a part gets one.
            if own {
                self.evs[at].k = K::Join
            }
            r
        };
        let by: Vec<V> = src.iter().filter_map(|s| s.var()).collect();
        match l.k {
            TEK::Local(v) if self.owns(v) => {
                self.clean(v, false, line);
                self.gets(v)
            }
            _ => self.ends(&l.ty.clone(), &by, line),
        }
        if let Some((r, part)) = root {
            self.done_in(r, part, true, line);
        }
        if self.views(&l.ty) || matches!(l.k, TEK::Local(v) if self.mine(v)) {
            self.store(l, t, root, true, line)
        }
        if let TEK::Local(v) = l.k {
            self.holds(v, line)
        }
    }
}
/// A part of a variable, not behind a pointer.
fn within(e: &TE) -> bool {
    match &e.k {
        TEK::Local(_) => true,
        TEK::Field(b, _) | TEK::Index(b, _, true) => within(b),
        _ => false,
    }
}
/// Whether something in these statements changes the variable, or what it leads to.
pub(crate) fn changed(f: &FnCx, b: &[TS], v: V) -> bool {
    fn root(e: &TE, v: V) -> bool {
        match &e.k {
            TEK::Local(x) => *x == v,
            TEK::Field(b, _) | TEK::Index(b, ..) | TEK::Deref(b) | TEK::Half(b, _) => root(b, v),
            _ => false,
        }
    }
    fn ex(f: &FnCx, e: &mut TE, v: V) -> bool {
        match &mut e.k {
            TEK::Replace(p, _) if root(p, v) => return true,
            TEK::Closure(n) => {
                let mut b = f.clos[*n].body.clone();
                return st(f, &mut b, v);
            }
            TEK::Slice(p, _) if matches!(f.res(&e.ty), Ty::Slice(_, true)) => {
                let mut p = &**p;
                while let TEK::Bin(_, a, _) = &p.k {
                    p = a
                }
                if matches!(&p.k, TEK::Addr(a, _) | TEK::Half(a, _) if root(a, v)) {
                    return true;
                }
            }
            TEK::Call(g, a) => {
                for (a, l) in a.iter().zip(f.cx.sigs[*g].lent()) {
                    if l == Lend::Write && matches!(&a.k, TEK::Addr(p, _) if root(p, v)) {
                        return true;
                    }
                }
            }
            TEK::Do(b, _) => {
                if st(f, b, v) {
                    return true;
                }
            }
            _ => (),
        }
        parts_of(e).into_iter().any(|e| ex(f, e, v))
    }
    fn st(f: &FnCx, b: &mut [TS], v: V) -> bool {
        (0..b.len()).any(|i| {
            // Names that lead into it.
            let names = |b: &[(V, usize)]| b.iter().map(|b| b.0).filter(|b| f.vars[*b].lent != Lend::No).collect::<Vec<_>>();
            if let TS::Take(e, binds) = &b[i]
                && root(e, v)
                && names(binds).into_iter().any(|n| st(f, &mut b[i + 1..].to_vec(), n))
            {
                return true;
            }
            let s = &mut b[i];
            match s {
                TS::Set(l, _) | TS::Update(l, _) if root(l, v) => return true,
                TS::Each(p, _, a, _, b) if root(a, v) => {
                    if st(f, b, *p) {
                        return true;
                    }
                }
                TS::MatchE(e, arms, ..) if root(e, v) => {
                    if arms.iter_mut().any(|a| names(&a.1).into_iter().any(|n| st(f, &mut a.2, n))) {
                        return true;
                    }
                }
                _ => (),
            }
            let (e, b) = inside_of(s);
            e.into_iter().any(|e| ex(f, e, v)) || b.into_iter().any(|b| st(f, b, v))
        })
    }
    st(f, &mut b.to_vec(), v)
}
type State = HashMap<V, BTreeSet<Loan>>;
/// What the value has in it, coming from these.
fn sum(s: &State, src: &[Src], how: Option<bool>, picks: &mut Picks) -> BTreeSet<Loan> {
    let mut out = BTreeSet::new();
    for x in src {
        match x {
            Src::Loan(l) => {
                out.insert(*l);
            }
            Src::From(_) => (),
            Src::Var(v) => out.extend(s.get(v).into_iter().flatten().copied()),
            Src::In(v) => out.extend(s.get(v).into_iter().flatten().map(|l| Loan { inner: true, ..*l })),
            Src::Load(v, change, write) => {
                for l in s.get(v).into_iter().flatten() {
                    match l.of {
                        _ if l.inner || is_deep(l.part) => _ = out.insert(Loan { inner: false, ..*l }),
                        Root::Local(w) => out.extend(s.get(&w).into_iter().flatten().copied()),
                        Root::Global(_) | Root::Static(_) if !write => (),
                        Root::Global(_) | Root::Static(_) | Root::Behind(_) => _ = out.insert(Loan { part: deeper(l.part), change: *change, pick: 0, ..*l }),
                        Root::Via(_) | Root::Held(_) => _ = out.insert(*l),
                    }
                }
            }
            Src::Out(v) => out.extend(s.get(v).into_iter().flatten().map(|l| Loan { inner: false, ..*l })),
            Src::Part(v, id, at) => out.extend(s.get(v).into_iter().flatten().map(|l| Loan { pick: picks.inside(l.pick, *id, *at), ..*l })),
        }
    }
    match how {
        // Who may change a value may not change what the slices to read in it view.
        Some(c) => out.into_iter().map(|l| Loan { change: c && (l.change || !l.inner), ..l }).collect(),
        None => out,
    }
}
/// What something may be stored in through this variable.
fn targets(s: &State, v: V) -> BTreeSet<Root> {
    let (mut out, mut seen, mut todo) = (BTreeSet::new(), HashSet::new(), vec![v]);
    while let Some(v) = todo.pop() {
        if seen.insert(v) {
            for l in s.get(&v).into_iter().flatten() {
                if let Root::Behind(w) = l.of { todo.push(w) }
                out.insert(l.of);
            }
        }
    }
    out
}
pub(crate) fn check(f: &mut FnCx, body: &mut Vec<TS>, me: usize, line: u32) {
    if f.cx.is_extern(me) {
        return;
    }
    let mut start = State::new();
    for (v, x) in f.vars.iter().enumerate().filter(|x| x.1.param && x.1.level == 0) {
        let t = f.res(&x.ty);
        // What is lent itself gets its loan where its address is taken; this is what is in it.
        if views(f.cx, if let (Ty::Lent(t, _), true) = (&t, x.lent != Lend::No) { t } else { &t }) {
            let change = x.lent == Lend::No && f.cx.solo(&t);
            let part = if x.lent != Lend::No || !matches!(t, Ty::Slice(..)) { Some(WITHIN) } else { None };
            start.insert(v, [Loan { of: Root::Behind(v), part, change, line: x.line, pick: 0, inner: false }].into());
        }
    }
    let mut bodies = vec![(body.clone(), start)];
    for c in &f.clos {
        let mut s = State::new();
        // What a variable from outside has in it is seen only there.
        for (v, _) in &c.caught {
            if views(f.cx, &f.res(&f.vars[*v].ty)) {
                s.insert(*v, [Loan { of: Root::Behind(*v), part: Some(WITHIN), change: false, line: f.vars[*v].line, pick: 0, inner: false }].into());
            }
        }
        for v in &c.params {
            if f.vars[*v].lent != Lend::No || views(f.cx, &f.res(&f.vars[*v].ty)) {
                let part = if f.vars[*v].lent != Lend::No || !matches!(f.res(&f.vars[*v].ty), Ty::Slice(..)) { Some(WITHIN) } else { None };
                s.insert(*v, [Loan { of: Root::Behind(*v), part, change: f.vars[*v].lent == Lend::Write || f.vars[*v].lent == Lend::No && f.cx.solo(&f.res(&f.vars[*v].ty)), line: f.vars[*v].line, pick: 0, inner: false }].into());
            }
        }
        bodies.push((c.body.clone(), s))
    }
    let (mut leads, mut firm) = (HashMap::new(), HashMap::new());
    for (n, (mut b, start)) in bodies.into_iter().enumerate() {
        let mut all = BTreeSet::new();
        let more = marks(f, &mut b, &mut all);
        if all.len() + more > MARKS {
            f.cx.view(line, format!("more than {MARKS} marks in one function; split it"))
        }
        let mut m = Make { f, evs: vec![], cur: vec![], vars: f.vars.len(), loops: vec![], open: vec![], outside: vec![], given: HashMap::new(), straight: 0, marked: !all.is_empty(), held: BTreeSet::new(), outer: vec![], begun: vec![], giving: vec![], made: vec![], marks: all, last: None, lent: None, gives: false, from: HashMap::new(), me, id: if n == 0 { me } else { inner(me, n - 1) }, part: false, leads: std::mem::take(&mut leads), firm: std::mem::take(&mut firm) };
        m.ev(K::Join, 0);
        for v in 0..f.vars.len() {
            if f.vars[v].param {
                m.gets(v)
            }
        }
        m.block(&mut b);
        m.leaves(0, None);
        look(&m, start, n > 0);
        (leads, firm) = (m.leads, m.firm)
    }
}
fn look(m: &Make, start: State, inner: bool) {
    let (f, evs) = (m.f, &m.evs);
    let n = evs.len();
    // Backward: who is still used behind an event.
    let mut from = vec![vec![]; n];
    for (i, e) in evs.iter().enumerate() {
        for t in &e.to {
            from[*t].push(i)
        }
    }
    let mut live: Vec<HashSet<V>> = vec![HashSet::new(); n]; // before it
    let mut todo: Vec<usize> = (0..n).collect();
    let after = |live: &Vec<HashSet<V>>, i: usize| -> HashSet<V> { evs[i].to.iter().flat_map(|t| live[*t].iter().copied()).collect() };
    while let Some(i) = todo.pop() {
        let mut l = after(&live, i);
        match &evs[i].k {
            K::Def(v, s, whole, _) => {
                if *whole {
                    l.remove(v);
                }
                l.extend(s.iter().filter_map(|s| s.var()))
            }
            K::Use(v) | K::Return(v) | K::Keep(_, v) => {
                l.insert(*v);
            }
            K::Store(v, t) => l.extend([*v, *t]),
            K::Anew(v) => l.retain(|x| !v.contains(x)),
            _ => (),
        }
        if l != live[i] {
            live[i] = l;
            todo.extend(&from[i])
        }
    }
    // Forward: what everyone has.
    let mut picks = Picks(vec![(0, 0, 0)]);
    let mut has: Vec<Option<State>> = vec![None; n];
    has[0] = Some(start);
    let mut todo = vec![0];
    while let Some(i) = todo.pop() {
        let mut s = has[i].clone().unwrap();
        if let K::Def(v, src, whole, how) = &evs[i].k {
            // Not the variable gets it, but the node where that leads.
            let into = !*whole && f.vars.get(*v).is_some_and(|v| giver(f.cx, &f.res(&v.ty)).is_some());
            let mut x: BTreeSet<Loan> = sum(&s, src, *how, &mut picks).into_iter().map(|l| if let Root::Held(_) = l.of { Loan { line: evs[i].line, part: l.part.filter(|_| !into), change: false, pick: 0, ..l } } else { l }).collect();
            if into {
                x.retain(|l| matches!(l.of, Root::Held(_)))
            }
            if !*whole {
                x.extend(s.get(v).into_iter().flatten().copied())
            }
            s.insert(*v, x);
        }
        if let K::Store(v, t) = &evs[i].k {
            let new = s.get(t).cloned().unwrap_or_default();
            for r in targets(&s, *v) {
                if let Root::Local(w) = r {
                    s.entry(w).or_default().extend(&new)
                }
            }
        }
        if let K::Anew(v) = &evs[i].k {
            s.retain(|x, _| !v.contains(x))
        }
        // A mark that went is looked at once.
        let ends = match &evs[i].k {
            K::Dead(v) => v,
            K::Gives(m, _) => &vec![*m],
            _ => &vec![],
        };
        for m in ends {
            for l in s.values_mut() {
                l.retain(|l| l.of != Root::Held(*m))
            }
        }
        for t in &evs[i].to {
            let new = match &mut has[*t] {
                x @ None => {
                    *x = Some(s.clone());
                    true
                }
                Some(old) => {
                    let mut more = false;
                    for (v, l) in &s {
                        let o = old.entry(*v).or_default();
                        let k = o.len();
                        o.extend(l.iter().copied());
                        more |= o.len() != k
                    }
                    more
                }
            };
            if new {
                todo.push(*t)
            }
        }
    }
    let picks = std::cell::RefCell::new(picks);
    let name = |v: V| match f.vars.get(v) {
        Some(x) if !x.name.starts_with('.') => format!("'{}'", x.name.trim_end_matches("$p")),
        _ => "a value on its way".to_string(),
    };
    let what = |r: Root| match r {
        Root::Local(v) => name(v),
        Root::Behind(v) => format!("what {} leads to", name(v)),
        Root::Global(g) => format!("'{}'", f.cx.global_name(g)),
        Root::Static(g) => format!("what '{}' gave", f.cx.fn_name(g)),
        Root::Via(v) => format!("what {} leads to", name(v)),
        Root::Held(v) => name(v),
    };
    // Where a view was made from: what is done through it is done in the name of those.
    let mut made: HashMap<V, HashSet<V>> = HashMap::new();
    for (i, e) in evs.iter().enumerate() {
        if let K::Def(v, src, ..) = &e.k {
            made.entry(*v).or_default().extend(src.iter().filter_map(|s| if let Src::From(v) = s { Some(*v) } else { s.var() }))
        }
        if let (K::Store(v, t), Some(s)) = (&e.k, &has[i]) {
            for r in targets(s, *v) {
                if let Root::Local(w) = r {
                    made.entry(w).or_default().insert(*t);
                }
            }
        }
    }
    // What was put into `changes` before does not matter for who may put something else there.
    let before = |v: &[V], changes: Root| {
        let (mut all, mut todo) = (HashSet::new(), v.to_vec());
        while let Some(v) = todo.pop() {
            if all.insert(v) && changes != Root::Local(v) {
                todo.extend(made.get(&v).into_iter().flatten())
            }
        }
        all
    };
    let mut flows = f.cx.flows.borrow_mut();
    // What a pointer leads to: the place, or with `deep` what a slice there leads to.
    let led = |s: &State, v: V, deep: bool| -> Vec<Loan> {
        let mut l: Vec<Loan> = s.get(&v).into_iter().flatten().copied().collect();
        if deep {
            l.iter_mut().filter(|l| l.part != Some(WITHIN)).for_each(|l| l.part = deeper(field(l.part)))
        } else if l.iter().any(|l| !is_deep(l.part)) {
            l.retain(|l| !is_deep(l.part))
        }
        // What a slice to write through leads to stays: it may be the one that something is done with.
        if !deep && l.iter().any(|l| !l.inner) {
            l.retain(|l| !l.inner || l.change)
        }
        l
    };
    if !inner && f.cx.trusts() {
        flows.raw.insert(m.id);
    }
    let twice = std::cell::RefCell::new(vec![]);
    let mut said: HashSet<(u32, String)> = HashSet::new();
    let mut tell = |line: u32, text: String| {
        if said.insert((line, text.clone())) {
            f.cx.view(line, text)
        }
    };
    // This is stored where it stays: in a global, or in what a parameter leads to.
    let keep = |to: Option<V>, v: V, s: &State, line: u32, tell: &mut dyn FnMut(u32, String)| {
        for l in s.get(&v).into_iter().flatten() {
            let place = match to {
                None => "a global".to_string(),
                Some(p) => format!("what {} leads to", name(p)),
            };
            match l.of {
                Root::Local(x) => tell(line, format!("{place} would keep a view of {}, which is gone after the return", name(x))),
                // A copy of something: where that leads is said by what else it has.
                Root::Behind(x) if !f.vars[x].param && f.vars[x].lent == Lend::No && f.vars[x].level == m.level() => (),
                // What main gets is there until the end; in an unsafe file who writes it knows.
                Root::Behind(x) if (Some(x) != to || !is_deep(l.part)) && !f.cx.trusts() && (inner || !f.cx.roots.contains(&m.me)) => tell(line, format!("{place} would keep a view of what {} leads to, and nobody said that it lives long enough", name(x))),
                _ => (),
            }
        }
    };
    // The function around it does not see what a closure puts into its variables.
    let outside = |v: V, what_: BTreeSet<Loan>, line: u32, tell: &mut dyn FnMut(u32, String)| {
        for l in what_ {
            if matches!(l.of, Root::Local(_)) || matches!(l.of, Root::Behind(x) if x != v && !f.cx.trusts() && (l.part == Some(WITHIN) || f.vars.get(x).is_some_and(|x| x.param))) {
                tell(line, format!("a closure cannot put a view of {} into {}, which is a variable from outside of it", what(l.of), name(v)))
            }
        }
    };
    for (i, e) in evs.iter().enumerate() {
        let Some(s) = &has[i] else { continue };
        let mut out = after(&live, i);
        // Who looks at a variable may look at what that has in it.
        let mut todo: Vec<V> = out.iter().copied().collect();
        while let Some(x) = todo.pop() {
            for l in s.get(&x).into_iter().flatten() {
                if let Root::Local(w) = l.of && s.contains_key(&w) && out.insert(w) { todo.push(w) }
            }
        }
        // This mark goes, or a function gets it: what was made since it was and is still used.
        let past = |flows: &mut Flows, y: V, by: Option<Option<usize>>| {
            for x in &out {
                let Some(node) = m.from.get(x).copied().or_else(|| f.vars.get(*x).and_then(|x| giver(f.cx, &f.res(&x.ty)))).or_else(|| if let Some(Root::Global(g)) = m.firm.get(x) { node_giver(f.cx, *g).and(g.checked_sub(NODES)) } else { None }) else { continue };
                for l in s.get(x).into_iter().flatten().filter(|l| l.of == Root::Held(y)) {
                    let of = mark(f.cx, &f.res(&f.vars[y].ty)).unwrap();
                    for (_, made) in m.made.iter().filter(|m| m.0 == y) {
                        flows.past.push(Past { file: f.cx.file(), line: l.line, name: name(*x), mark: name(y), of, made: *made, givers: if let Some(n) = l.part.and_then(|p| p.checked_sub(ITSELF)) { node_giver(f.cx, NODES + n).into_iter().collect() } else { givers(f.cx, node) }, by })
                    }
                }
            }
        };
        // Something is done with `r`, by those in `by`.
        let done = |r: Root, part: Option<usize>, pick: usize, change: bool, by: &[V], line: u32, tell: &mut dyn FnMut(u32, String)| {
            let by = before(by, r);
            for x in &out {
                if by.contains(x) || matches!(r, Root::Behind(v) | Root::Via(v) if v == *x) {
                    continue;
                }
                if let Some(l) = s.get(x).into_iter().flatten().find(|l| l.of == r && (change || l.change) && meet(part, l.part) && (is_deep(part) || !is_deep(l.part)) && !picks.borrow().apart(pick, l.pick)) {
                    let (a, b) = if change { ("changes", if l.change { "changed" } else { "looked at" }) } else { ("is looked at", "changed") };
                    let text = format!("{} {a}, but {} from line {} is used later, by which it is {b}", what(r), name(*x), l.line);
                    // Not before all functions are known.
                    if let Root::Static(g) = r { twice.borrow_mut().push((f.cx.file(), line, text, g)) } else { tell(line, text) }
                }
            }
        };
        match &e.k {
            K::In(v, n, change) => {
                for l in led(s, *v, is_deep(Some(*n))) {
                    if let (Root::Global(g), true) = (l.of, change) {
                        flows.sets.entry(m.id).or_default().insert(g);
                    }
                    let pick = field(Some(*n)).map_or(l.pick, |n| picks.borrow_mut().inside(l.pick, field_of(*v), n));
                    done(l.of, l.part, pick, *change, &[*v], e.line, &mut tell)
                }
            }
            K::At(r, part, change) => {
                if let (Root::Global(g), true) = (r, change) {
                    flows.sets.entry(m.id).or_default().insert(*g);
                }
                if let Root::Via(v) = r {
                    for l in led(s, *v, false) {
                        if let (Root::Global(g), true) = (l.of, change) {
                            flows.sets.entry(m.id).or_default().insert(g);
                        }
                        done(l.of, l.part, l.pick, *change, &[*v], e.line, &mut tell)
                    }
                } else {
                    if let (Root::Behind(v), true) = (r, change) {
                        for l in s.get(v).into_iter().flatten() {
                            if let Root::Global(g) = l.of {
                                flows.sets.entry(m.id).or_default().insert(g);
                            }
                        }
                    }
                    done(*r, *part, 0, *change, &[], e.line, &mut tell)
                }
            }
            K::Def(v, src, _, how) if inner && f.vars.get(*v).is_some_and(|x| x.level != m.level()) => {
                outside(*v, sum(s, src, *how, &mut picks.borrow_mut()), e.line, &mut tell)
            }
            K::Def(v, src, _, how) => {
                let mut by: Vec<V> = src.iter().filter_map(|s| s.var()).collect();
                by.push(*v);
                let all = sum(s, src, *how, &mut picks.borrow_mut());
                for l in all {
                    if let (Root::Global(g), true) = (l.of, l.change) {
                        flows.sets.entry(m.id).or_default().insert(g);
                    }
                    done(l.of, l.part, l.pick, l.change, &by, e.line, &mut tell)
                }
            }
            K::Dead(v) => {
                for x in &out {
                    if let Some(l) = s.get(x).into_iter().flatten().find(|l| matches!(l.of, Root::Local(y) if v.contains(&y))) {
                        tell(l.line, format!("{} is gone where {} is still used", what(l.of), name(*x)))
                    }
                }
                for y in v {
                    past(&mut flows, *y, None)
                }
            }
            K::Gives(y, by) => past(&mut flows, *y, Some(*by)),
            K::Return(v) if !inner => {
                let from = f.cx.froms[m.me].as_deref().unwrap_or(&[]);
                for l in s.get(v).into_iter().flatten() {
                    match l.of {
                        Root::Local(x) => tell(e.line, format!("this leads to {}, which is gone after the return", name(x))),
                        Root::Behind(x) if f.vars[x].param && !from.contains(&x) => tell(e.line, format!("this leads into {}, which 'from' does not name", name(x))),
                        r @ (Root::Global(_) | Root::Static(_)) => {
                            flows.gives.entry(m.id).or_default().insert(r);
                        }
                        _ => (),
                    }
                }
            }
            K::Keep(to, v) => keep(*to, *v, s, e.line, &mut tell),
            K::Store(v, t) => {
                let to = targets(s, *v);
                // Nobody knows where: then it may be anywhere.
                if to.is_empty() {
                    keep(None, *t, s, e.line, &mut tell)
                }
                for r in to {
                    match r {
                        Root::Global(_) | Root::Static(_) => keep(None, *t, s, e.line, &mut tell),
                        Root::Behind(x) if inner && f.vars.get(x).is_some_and(|x| x.level != m.level()) => outside(x, s.get(t).into_iter().flatten().copied().collect(), e.line, &mut tell),
                        Root::Behind(x) if f.vars.get(x).is_some_and(|x| x.param) => keep(Some(x), *t, s, e.line, &mut tell),
                        Root::Local(x) if inner && f.vars.get(x).is_some_and(|x| x.level != m.level()) => outside(x, s.get(t).into_iter().flatten().copied().collect(), e.line, &mut tell),
                        _ => (),
                    }
                }
            }
            K::Call(g, given) => {
                // One that does not come back changes nothing for those who call this function.
                if !g.is_some_and(|g| f.cx.never.contains(&g)) {
                    flows.calls.entry(m.id).or_default().insert(*g);
                }
                for (v, deep) in given {
                    for l in s.get(v).into_iter().flatten() {
                        if matches!(l.of, Root::Global(_) | Root::Static(_)) && (*deep || l.pick != 0) {
                            flows.over.push((f.cx.file(), e.line, None, l.of, *g))
                        }
                    }
                }
                for x in &out {
                    for l in s.get(x).into_iter().flatten() {
                        if matches!(l.of, Root::Global(_) | Root::Static(_)) {
                            flows.over.push((f.cx.file(), e.line, Some(name(*x)), l.of, *g))
                        }
                    }
                }
            }
            _ => (),
        }
    }
    flows.twice.extend(twice.into_inner());
}
/// Views of globals that are used again behind a call which changes those in the end.
pub(crate) fn over(cx: &Cx) -> Vec<Error> {
    let w = cx.flows.borrow();
    // To the end of all calls.
    let reach = |g: Option<usize>| -> BTreeSet<usize> {
        let mut seen = HashSet::new();
        let mut todo: Vec<usize> = g.map_or_else(|| w.values.iter().copied().collect(), |g| vec![g]);
        let mut out = BTreeSet::new();
        while let Some(g) = todo.pop() {
            if !seen.insert(g) {
                continue;
            }
            out.extend(w.sets.get(&g).into_iter().flatten().copied());
            for c in w.calls.get(&g).into_iter().flatten() {
                match c {
                    Some(c) => todo.push(*c),
                    None => todo.extend(&w.values),
                }
            }
        }
        out
    };
    // Whether function f is or calls g.
    let calls = |f: Option<usize>, g: usize| -> bool {
        let mut todo: Vec<usize> = f.map_or_else(|| w.values.iter().copied().collect(), |f| vec![f]);
        let mut seen = HashSet::new();
        while let Some(f) = todo.pop() {
            if f == g {
                return true;
            }
            if seen.insert(f) {
                for c in w.calls.get(&f).into_iter().flatten() {
                    match c {
                        Some(c) => todo.push(*c),
                        None => todo.extend(&w.values),
                    }
                }
            }
        }
        false
    };
    let of = |r: Root| -> BTreeSet<usize> {
        let (mut seen, mut todo, mut out) = (HashSet::new(), vec![r], BTreeSet::new());
        while let Some(r) = todo.pop() {
            match r {
                Root::Global(g) => {
                    out.insert(g);
                }
                Root::Static(f) if seen.insert(f) => todo.extend(w.gives.get(&f).into_iter().flatten()),
                _ => (),
            }
        }
        out
    };
    let mut out: Vec<Error> = vec![];
    for p in &w.past {
        let s = &cx.structs[p.of];
        let mut arenas = reach(s.drop);
        if let Some((f, lent)) = p.made {
            arenas.extend(lent);
            arenas.extend(reach(f))
        }
        // Who got it may have let what was made stay.
        if p.by.is_none_or(|f| calls(f, s.drop.unwrap())) && p.givers.iter().any(|g| calls(Some(*g), s.room.unwrap()) && !arenas.is_disjoint(&reach(Some(*g)))) {
            let msg = format!("{} gives back what {} leads to, but that is used later", p.mark, p.name);
            if !out.iter().any(|e| e.line == p.line && e.msg == msg && e.file.as_ref() == Some(&p.file)) {
                out.push(Error { line: p.line, msg, file: Some(p.file.clone()), more: vec![] })
            }
        }
    }
    for (file, line, text, f) in &w.twice {
        let (mut seen, mut todo, mut some) = (HashSet::new(), vec![*f], false);
        while let Some(f) = todo.pop() {
            if !seen.insert(f) {
                continue;
            }
            some |= w.raw.contains(&f);
            for r in w.gives.get(&f).into_iter().flatten() {
                match r {
                    Root::Static(g) => todo.push(*g),
                    _ => some = true,
                }
            }
        }
        if some && !out.iter().any(|e| e.line == *line && e.file.as_ref() == Some(file)) {
            out.push(Error { line: *line, msg: text.clone(), file: Some(file.clone()), more: vec![] })
        }
    }
    for (file, line, name, r, g) in &w.over {
        let sets = reach(*g);
        let Some(x) = of(*r).into_iter().find(|x| sets.contains(x)) else { continue };
        if out.iter().any(|e| e.line == *line && e.file.as_ref() == Some(file)) {
            continue;
        }
        let call = match g {
            Some(g) if *g >> 40 != 0 => "the closure".to_string(),
            Some(g) => format!("'{}'", cx.fn_name(*g)),
            None => "a function that is a value".to_string(),
        };
        let msg = match name {
            Some(n) => format!("{call} changes '{}', but {n} looks at that and is used later", cx.global_name(x)),
            None => format!("{call} changes '{}', but that is used by what it is lent here, and may be of another kind then", cx.global_name(x)),
        };
        out.push(Error { line: *line, msg, file: Some(file.clone()), more: vec![] })
    }
    out
}
