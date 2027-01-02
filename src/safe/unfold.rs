//! From the typed tree to the small core (`lang`): this is the only place where what the language has and the core has
//! not is unfolded. No rule stands here; `judge` has them.
//!
//! It gets the tree when the calls that clean up are in it already. What is unfolded, and how:
//! - Every value on its way gets a variable. A struct is pairs, an enum one of its variants (see `Ty` in `lang`).
//! - A pointer of the compiler that only names a place (`&x[i]` found once, where a `for` is) is a reference or a slice.
//!   Nobody knows where another pointer leads, one of `unsafe { }`: what it leads to is what a function without
//!   parameters gives (`unknown`).
//! - A condition that gives names (`if let A(n) = e && n > 3`) is one way inside of the other, with the block where all
//!   of it holds (`goal`).
//! - A loop that cleans up only if it ends by itself does that where it ends by itself: so no variable has to remember
//!   whether something was given away.
//! - An `atomic { }` is a variable that is there as long as it is, and an `atomic var` what a function gives that looks
//!   at this variable (`atomic`): so no view of it stays longer, by the rules that are there anyway.
//! - A closure is a function that gets the variables from outside first.
//! - A change of a list that is none of `push`, `pop` and `clear` is `last`, which changes all of it.
use super::lang::{BITS, SIZE, Block, Exp, Fn, Node, Op, Place, Prog, Sig, Stmt, Ty, Var, X};
use super::uses::{Changes, Uses};
use crate::ast::{BinOp, Lend, UnOp};
use crate::ir::V;
use crate::sema::{HELD, FnCx, FnTy, Kind, TE, TEK, TS, Ty as T, subst};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

const WIDE: Ty = Ty::Int(true, 32);

#[derive(PartialEq, Eq, Hash, Debug)]
enum Key {
    Fn(usize),
    /// A closure of a function.
    Closure(usize, usize),
    /// A function that is given where a closure is wanted.
    Plain(usize),
    Unknown(Ty),
    /// What cleans up all elements of an array of this type.
    Ends(Ty),
    Global(usize),
    /// What gives an `atomic var`, by the type of the variable that stands for the `atomic { }`.
    Atomic(usize, Ty),
    /// A text of this length.
    Text(u32),
    Node(bool, usize),
}

/// The program as far as it is unfolded, and which number there is for what.
#[derive(Default, Debug)]
pub(crate) struct Core {
    pub prog: Prog,
    /// A mistake was told before: what is wrong there is unfolded as if it were right.
    pub early: bool,
    ids: HashMap<Key, usize>,
    /// The types that lead to themselves, by their numbers.
    recs: Vec<T>,
    /// The signatures that are being unfolded and those in which they came up again, and their numbers if so.
    sigs: Vec<(FnTy, Option<usize>)>,
}

/// More types than this do not lead to each other in any program.
const MOST: usize = 300;

/// Where a pointer to elements leads.
enum Base {
    Arr(Place, u32),
    List(Place),
    Slice(Place),
    /// To a place as a whole.
    One(Place),
    Raw,
}
/// The condition that is being unfolded: the variable that is set where it holds, and both blocks.
struct Goal<'t> {
    t: V,
    /// What has to hold then, too.
    more: Vec<&'t TE>,
    yes: &'t [TS],
    no: &'t [TS],
    /// What is done before that: a loop ends by itself.
    exit: Vec<&'t [TS]>,
    /// The other block stands wherever it does not hold; otherwise once, behind all of it.
    each: bool,
    /// It is in a loop of one turn, which ends behind the first block.
    turn: bool,
}
struct Unfold<'a, 'b, 'c> {
    f: &'a FnCx<'b>,
    c: &'c mut Core,
    me: usize,
    who: &'c Changes<'a, 'b>,
    /// Names of a pattern that are used behind their block too.
    later: &'c HashSet<V>,
    /// Names that nobody uses.
    idle: &'c HashSet<V>,
    /// The variables that say whether something was given away before a loop ended.
    flags: &'c HashSet<V>,
    uses: Uses,
    vars: Vec<Var>,
    at: HashMap<V, Place>,
    /// A pointer of the compiler to elements is all of them, and this says where among them it is.
    off: HashMap<V, X>,
    /// The `atomic { }` around.
    held: Option<X>,
    /// What is read only says how far something goes that has begun.
    counts: bool,
    /// See `still`.
    quiet: bool,
    /// Names that are a place themselves.
    alias: HashMap<V, Place>,
    /// What a variable with an owner was taken apart into.
    halves: HashMap<X, (X, X)>,
    /// Those that are variables of the tree.
    named: HashSet<X>,
    out: Block,
    line: u32,
    /// `break`
    brk: &'a [TS],
    ret: Ty,
    /// For each loop around: what is done behind a turn, its last condition included.
    after: Vec<Option<(&'a [TS], Option<&'a TE>)>>,
    /// The other functions that this one has made.
    made: Vec<(usize, Fn)>,
}

/// The function and the closures in it, each with its number.
pub(crate) fn all(f: &FnCx, body: &[TS], me: usize, flags: &HashSet<V>, c: &mut Core) -> Vec<(usize, Fn)> {
    let brk = [TS::Break];
    let who = Changes::new(f, body);
    let mut look = Look { f, all: HashMap::new(), here: HashMap::new() };
    look.list(body);
    f.clos.iter().for_each(|k| look.list(&k.body));
    let (later, idle) = (look.later(), look.idle());
    let sig = &f.cx.sigs[me];
    let params: Vec<V> = (0..f.vars.len()).filter(|v| f.vars[*v].param && f.vars[*v].level == 0).collect();
    let mut u = Unfold {
        f, c, me, who: &who, later: &later, idle: &idle, flags, uses: Uses::default(), vars: vec![], at: HashMap::new(), off: HashMap::new(), held: None, counts: false, quiet: false, alias: HashMap::new(), halves: HashMap::new(), named: HashSet::new(), out: vec![], line: 0, brk: &brk, ret: Ty::Unit,
        after: vec![], made: vec![],
    };
    u.uses = u.who.of(body);
    u.ret = u.ty(&sig.ret);
    let id = u.function(me);
    let main = f.cx.roots.contains(&me);
    let mut ps = vec![];
    for v in params {
        let t = u.vty(v);
        let x = u.var(t.clone(), Some(v));
        u.named.insert(x);
        u.at.insert(v, Place::Var(x));
        if main {
            // What `main` gets is there as long as the program.
            u.push(Stmt::Decl(x));
            let y = u.unknown(t);
            u.push(Stmt::Set(Place::Var(x), Exp::Get(Place::Var(y))))
        } else {
            ps.push(x)
        }
    }
    u.body(body, 0);
    if main {
        u.c.prog.main = Some(id);
        u.c.prog.fns[id].params.clear()
    }
    let src = if main { vec![] } else { u.c.prog.fns[id].src.clone() };
    let f = Fn { params: ps, ret: u.ret, src, body: u.out, vars: u.vars, around: 0 };
    let mut made = u.made;
    made.insert(0, (id, f));
    made
}

// ---- Before: what the tree says of its variables ----

struct Look<'a, 'b> {
    f: &'a FnCx<'b>,
    /// How often each variable is named, and how often of that in the block that a pattern gives it to.
    all: HashMap<V, usize>,
    here: HashMap<V, usize>,
}
impl<'a> Look<'a, '_> {
    /// Names that nobody uses.
    fn idle(&self) -> HashSet<V> {
        (0..self.f.vars.len()).filter(|v| !self.all.contains_key(v)).collect()
    }
    fn later(&self) -> HashSet<V> {
        self.here.iter().filter(|(v, n)| self.all.get(v).copied().unwrap_or(0) > **n).map(|x| *x.0).collect()
    }
    fn list(&mut self, b: &'a [TS]) {
        for s in b {
            self.stmt(s)
        }
    }
    /// The same, and it is the block of these names.
    fn with(&mut self, names: &[V], b: &'a [TS]) {
        let was: Vec<usize> = names.iter().map(|v| self.all.get(v).copied().unwrap_or(0)).collect();
        self.list(b);
        for (v, n) in names.iter().zip(was) {
            *self.here.entry(*v).or_insert(0) += self.all.get(v).copied().unwrap_or(0) - n
        }
    }
    fn stmt(&mut self, s: &'a TS) {
        if let TS::MatchE(e, arms, o, _) = s {
            self.ex(e);
            for (_, names, b) in arms {
                self.with(&names.iter().map(|n| n.0).collect::<Vec<_>>(), b)
            }
            return self.list(o);
        }
        if let (TS::If(c, ..) | TS::While(c, _), (_, b)) = (s, inside(s)) && let Some(l) = conditions(c) {
            let mut names = vec![];
            l.iter().filter_map(|c| goal(c)).for_each(|g| patterns(g.1, &mut names));
            self.ex(c);
            self.list(b[0]);
            // All of these are names of the block, and of what stands before it, but not of what a loop in there does behind a turn.
            let mut behind = Look { f: self.f, all: HashMap::new(), here: HashMap::new() };
            l.iter().filter_map(|c| goal(c)).for_each(|g| turns(g.1, &mut behind));
            names.iter().for_each(|v| _ = self.here.insert(*v, self.all.get(v).copied().unwrap_or(0) - behind.all.get(v).copied().unwrap_or(0)));
            return b[1..].iter().for_each(|b| self.list(b));
        }
        let (e, b) = inside(s);
        e.into_iter().for_each(|e| self.ex(e));
        b.into_iter().for_each(|b| self.list(b))
    }
    fn ex(&mut self, e: &'a TE) {
        match &e.k {
            TEK::Local(v) => *self.all.entry(*v).or_insert(0) += 1,
            TEK::Closure(n) => self.f.clos[*n].caught.iter().for_each(|c| *self.all.entry(c.0).or_insert(0) += 1),
            TEK::Do(b, _) => self.list(b),
            _ => (),
        }
        parts(e).into_iter().for_each(|e| self.ex(e))
    }
}
/// The names that the patterns in a condition give.
fn patterns(b: &[TS], out: &mut Vec<V>) {
    for s in b {
        if let TS::MatchE(_, arms, ..) = s {
            arms.iter().for_each(|a| out.extend(a.1.iter().map(|n| n.0)))
        }
        inside(s).1.into_iter().for_each(|b| patterns(b, out))
    }
}
/// What loops do behind each turn.
fn turns<'a>(b: &'a [TS], out: &mut Look<'a, '_>) {
    for s in b {
        if let TS::Steps(.., step) = s {
            out.list(step)
        }
        inside(s).1.into_iter().for_each(|b| turns(b, out))
    }
}
/// Whether something behind this was lent for writing in any case.
fn lends(b: &Block, of: &Place) -> bool {
    fn behind(p: &Place, of: &Place) -> bool {
        p == of || match p {
            Place::Deref(p) | Place::Idx(p, ..) | Place::At(p, _) => behind(p, of),
            _ => false,
        }
    }
    b.iter().any(|s| match &s.1 {
        Stmt::Set(_, Exp::Lend(true, p)) => behind(p, of),
        Stmt::Block(b) => lends(b, of),
        _ => false,
    })
}
/// A condition that gives names: the variable that is set where it holds, and how that is found out.
fn goal(c: &TE) -> Option<(V, &[TS])> {
    let (TEK::Do(b, x), none) = (&c.k, |l: &TE, e: &TE, t| matches!((&l.k, &e.k), (TEK::Local(v), TEK::Int(0)) if *v == t)) else { return None };
    let TEK::Local(t) = x.k else { return None };
    match &b[..] {
        [TS::Decl(d), TS::Set(l, e), rest @ ..] if *d == t && none(l, e, t) => Some((t, rest)),
        [TS::Init(l, e), rest @ ..] if none(l, e, t) => Some((t, rest)),
        _ => None,
    }
}
/// Whether an `Option` of something that is never 0 has something: the name for that, and the `Option`.
fn there(c: &TE) -> Option<(V, &TE)> {
    if let TEK::Do(b, x) = &c.k && let [TS::Init(l, e)] = &b[..] && let (TEK::Local(v), TEK::Cast(e)) = (&l.k, &e.k) && let T::Enum(..) = e.ty && let TEK::Bin(BinOp::Ne, a, z) = &x.k && matches!((&a.k, &z.k), (TEK::Local(a), TEK::Int(0)) if a == v) {
        return Some((*v, e));
    }
    None
}
/// The conditions that `&&` joins, if one of them gives names.
fn conditions(c: &TE) -> Option<Vec<&TE>> {
    fn go<'t>(c: &'t TE, out: &mut Vec<&'t TE>) -> bool {
        if let TEK::Bin(BinOp::LAnd, a, b) = &c.k {
            return go(a, out) | go(b, out);
        }
        out.push(c);
        goal(c).is_some() || there(c).is_some()
    }
    let mut out = vec![];
    go(c, &mut out).then_some(out)
}
/// All expressions and blocks right inside of a statement.
pub(crate) fn inside(s: &TS) -> (Vec<&TE>, Vec<&[TS]>) {
    match s {
        TS::Update(a, b) | TS::Init(a, b) | TS::Set(a, b) => (vec![a, b], vec![]),
        TS::Expr(a) | TS::Take(a, _) => (vec![a], vec![]),
        TS::Return(a) => (a.iter().collect(), vec![]),
        TS::If(c, a, b) => (vec![c], vec![a, b]),
        TS::While(c, b) => (vec![c], vec![b]),
        TS::Loop(b, _) => (vec![], vec![b]),
        TS::Steps(c, _, b, d) => (c.iter().collect(), vec![b, d]),
        TS::For(_, a, b, c) => (vec![a, b], vec![c]),
        TS::Each(_, _, a, _, b) => (vec![a], vec![b]),
        TS::Match(e, arms, o, _) => (vec![e], arms.iter().map(|a| &a.1[..]).chain([&o[..]]).collect()),
        TS::MatchE(e, arms, o, _) => (vec![e], arms.iter().map(|a| &a.2[..]).chain([&o[..]]).collect()),
        TS::Break | TS::Continue | TS::Never | TS::Fail | TS::Decl(_) | TS::End(_) | TS::Point(_) => (vec![], vec![]),
    }
}
/// The expressions right inside of one.
pub(crate) fn parts(e: &TE) -> Vec<&TE> {
    match &e.k {
        TEK::Int(_) | TEK::Local(_) | TEK::Global(_) | TEK::Str(_) | TEK::Func(_) | TEK::Closure(_) | TEK::At(_) | TEK::Is(..) | TEK::Empty => vec![],
        TEK::Deref(a) | TEK::Field(a, _) | TEK::Un(_, a) | TEK::Cast(a) | TEK::Addr(a, _) | TEK::Plain(a) | TEK::Half(a, _) | TEK::Panic(a) | TEK::Do(_, a) => vec![a],
        TEK::Index(a, b, _) | TEK::Bin(_, a, b) | TEK::Replace(a, b) | TEK::Slice(a, b) | TEK::Check(a, b, _) => vec![a, b],
        TEK::Call(_, a) | TEK::Make(_, a) => a.iter().collect(),
        TEK::CallP(f, a) => [&**f].into_iter().chain(a).collect(),
        TEK::Show(a, _, b) => [&**a].into_iter().chain(b).collect(),
    }
}
/// Nothing is done by it.
fn quiet(e: &TE) -> bool {
    match &e.k {
        TEK::Call(..) | TEK::CallP(..) | TEK::Replace(..) | TEK::Show(..) | TEK::Panic(_) | TEK::Closure(_) => false,
        TEK::Do(b, x) => b.iter().all(still) && quiet(x),
        _ => parts(e).into_iter().all(quiet),
    }
}
/// It only finds something, and names it.
fn still(s: &TS) -> bool {
    matches!(s, TS::Init(_, e) if quiet(e))
}
/// It may leave the function, or the loop around it.
fn early(e: &TE) -> bool {
    fn any(b: &[TS]) -> bool {
        b.iter().any(|s| {
            let (e, b) = inside(s);
            matches!(s, TS::Return(_) | TS::Break | TS::Continue) || e.into_iter().any(early) || b.into_iter().any(any)
        })
    }
    matches!(&e.k, TEK::Do(b, _) if any(b)) || parts(e).into_iter().any(early)
}
/// Nothing comes behind it in its list.
fn leaves(b: &[TS]) -> bool {
    b.iter().any(|s| match s {
        TS::Return(_) | TS::Break | TS::Continue | TS::Never => true,
        TS::If(_, a, b) => leaves(a) && leaves(b),
        _ => false,
    })
}
/// It leaves the loop around it, or goes on there.
fn jumps(b: &[TS]) -> bool {
    b.iter().any(|s| match s {
        TS::Break | TS::Continue => true,
        TS::While(..) | TS::Loop(..) | TS::Steps(..) | TS::For(..) | TS::Each(..) => false,
        s => inside(s).1.into_iter().any(jumps),
    })
}
/// It is in a variable of this function.
fn at_home(p: &Place) -> bool {
    match p {
        Place::Var(_) => true,
        Place::Fld(p, _) | Place::Idx(p, ..) | Place::Ent(p, _) => at_home(p),
        _ => false,
    }
}
fn fld(mut p: Place, i: usize, of: usize) -> Place {
    for _ in 0..i {
        p = Place::Fld(Box::new(p), true)
    }
    if i + 1 < of { Place::Fld(Box::new(p), false) } else { p }
}
/// A struct, or what a variant holds.
fn product(mut l: Vec<Ty>) -> Ty {
    let Some(last) = l.pop() else { return Ty::Unit };
    l.into_iter().rev().fold(last, |r, t| Ty::Pair(Rc::new(t), Rc::new(r)))
}

impl<'a> Unfold<'a, '_, '_> {
    // ---- Types ----

    fn id(&mut self, k: Key, make: impl FnOnce(&mut Self) -> usize) -> usize {
        if let Some(n) = self.c.ids.get(&k) {
            return *n;
        }
        let n = make(self);
        self.c.ids.insert(k, n);
        n
    }
    fn fields(&mut self, l: impl IntoIterator<Item = T>) -> Vec<Ty> {
        l.into_iter().map(|t| self.ty(&t)).collect()
    }
    fn ty(&mut self, t: &T) -> Ty {
        let t = self.f.res(t);
        match &t {
            T::U8 => Ty::Int(false, 8),
            T::I8 => Ty::Int(true, 8),
            T::U16 | T::Usize | T::Ptr(_) => SIZE,
            T::I16 => Ty::Int(true, 16),
            T::U32 => Ty::Int(false, 32),
            T::I32 => WIDE,
            T::Bool => Ty::Bool,
            T::Void => Ty::Unit,
            T::Lent(t, m) => Ty::Ref(*m, Rc::new(self.there(t))),
            T::Slice(t, m) => Ty::Slice(*m, Rc::new(self.there(t))),
            T::Arr(n, t) => Ty::Arr(*n, Rc::new(self.ty(t))),
            T::List(n, t) => Ty::List(*n, Rc::new(self.ty(t))),
            T::Ref(t) => Ty::Node(self.node(t)),
            T::Fn(s) => Ty::Fn(false, self.sig(s)),
            T::Clo(s) => Ty::Fn(true, self.sig(s)),
            T::Struct(i, a) => {
                let d = &self.f.cx.structs[*i];
                let (own, l) = (d.own, d.fields.iter().map(|f| subst(&f.1, a)).collect::<Vec<_>>());
                let p = product(self.fields(l));
                if own { Ty::Own(*i, Rc::new(p)) } else { p }
            }
            T::Enum(i, a) => {
                let l: Vec<Vec<T>> = self.f.cx.enums[*i].variants.iter().map(|v| v.1.iter().map(|t| subst(t, a)).collect()).collect();
                l.into_iter().rev().fold(Ty::Unit, |r, v| Ty::Alt(Rc::new(product(self.fields(v))), Rc::new(r)))
            }
            T::Param(_) | T::Var(_) => Ty::Unit,
        }
    }
    /// The type where a reference leads. One that has references to itself in it gets a number.
    fn there(&mut self, t: &T) -> Ty {
        let t = self.f.res(t);
        if let Some(n) = self.c.recs.iter().position(|r| *r == t) {
            return Ty::Rec(n);
        }
        let (mut all, mut n) = (vec![], 0);
        let mut next = self.leads_to(&t);
        while n < MOST {
            for x in next {
                if !all.contains(&x) {
                    all.push(x)
                }
            }
            if n == all.len() || all[n] == t {
                break;
            }
            next = self.leads_to(&all[n]);
            n += 1
        }
        if n == all.len() {
            return self.ty(&t);
        }
        if n == MOST {
            self.f.cx.mistake(None, self.line, "this type leads to other ones without end".to_string());
            return Ty::Unit;
        }
        let n = self.c.recs.len();
        self.c.recs.push(t.clone());
        self.c.prog.recs.push(Ty::Unit);
        self.c.prog.recs[n] = self.ty(&t);
        Ty::Rec(n)
    }
    /// The types of what is right inside of this, and of where it leads. Nodes and functions have numbers anyway.
    fn leads_to(&self, t: &T) -> Vec<T> {
        let l = match t {
            T::Struct(i, a) => self.f.cx.structs[*i].fields.iter().map(|f| subst(&f.1, a)).collect(),
            T::Enum(i, a) => self.f.cx.enums[*i].variants.iter().flat_map(|v| &v.1).map(|t| subst(t, a)).collect(),
            T::Arr(_, t) | T::List(_, t) | T::Lent(t, _) | T::Slice(t, _) => vec![(**t).clone()],
            _ => vec![],
        };
        l.iter().map(|t| self.f.res(t)).collect()
    }
    /// What nodes of this type have in all variants, and in each.
    fn node(&mut self, t: &T) -> usize {
        let (k, commons, variants) = match t {
            T::Struct(i, _) => (Key::Node(false, *i), self.f.cx.structs[*i].fields.iter().map(|f| f.1.clone()).collect(), vec![vec![]]),
            T::Enum(i, _) => {
                let d = &self.f.cx.enums[*i];
                let n = d.common.len();
                let first = d.variants.first().map_or(vec![], |v| v.1[..n].to_vec());
                (Key::Node(true, *i), first, d.variants.iter().map(|v| v.1[n..].to_vec()).collect::<Vec<_>>())
            }
            _ => unreachable!("a node is a struct or an enum"),
        };
        if let Some(n) = self.c.ids.get(&k) {
            return *n;
        }
        // One may lead to another one of its type.
        let n = self.c.prog.nodes.len();
        self.c.prog.nodes.push(Node { common: Ty::Unit, variants: vec![] });
        self.c.ids.insert(k, n);
        let common = product(self.fields(commons));
        let variants = variants.into_iter().map(|v| product(self.fields(v))).collect();
        self.c.prog.nodes[n] = Node { common, variants };
        n
    }
    /// The number of a signature. What is given back may look where the closure and the parameters do.
    fn sig(&mut self, from: &FnTy) -> usize {
        // One may be given a struct in which there is one of its type.
        if let Some(at) = self.c.sigs.iter().position(|o| o.0 == *from) {
            let all = &mut self.c.prog.sigs;
            return *self.c.sigs[at].1.get_or_insert_with(|| {
                all.push(Sig { params: vec![], ret: Ty::Unit, src: vec![] });
                all.len() - 1
            });
        }
        self.c.sigs.push((from.clone(), None));
        let params = self.fields(from.params.iter().cloned());
        let ret = self.ty(&from.ret);
        let views = |t: &Ty| !matches!(t, Ty::Fn(false, _)) && !plain(t);
        let src = if plain(&ret) { vec![] } else { [0].into_iter().chain((0..params.len()).filter(|i| views(&params[*i])).map(|i| i + 1)).collect() };
        let s = Sig { params, ret, src };
        let all = &mut self.c.prog.sigs;
        let at = self.c.sigs.iter().position(|o| o.0 == *from).unwrap();
        if let Some(n) = self.c.sigs[at].1 {
            all[n] = s;
            return n;
        }
        self.c.sigs.remove(at);
        all.iter().position(|x| *x == s).unwrap_or_else(|| {
            all.push(s);
            all.len() - 1
        })
    }
    fn new_fn(&mut self, s: Sig) -> usize {
        self.c.prog.fns.push(s);
        self.c.prog.fns.len() - 1
    }
    fn function(&mut self, n: usize) -> usize {
        self.id(Key::Fn(n), |u| {
            let s = u.f.cx.sigs[n].clone();
            let params = u.fields(s.params.iter().cloned());
            let ret = u.ty(&s.ret);
            let src = match &u.f.cx.froms[n] {
                Some(l) => l.clone(),
                None if plain(&ret) => vec![],
                None => (0..params.len()).filter(|i| !plain(&params[*i])).collect(),
            };
            u.new_fn(Sig { params, ret, src })
        })
    }
    fn global(&mut self, n: usize) -> Place {
        Place::Glob(self.id(Key::Global(n), |u| {
            let g = &u.f.cx.globals[n];
            let (t, m) = (g.1.clone(), g.2);
            let t = u.ty(&t);
            u.c.prog.globs.push((t, m));
            u.c.prog.globs.len() - 1
        }))
    }

    /// `fn(&Held) -> &mut T from` it, and where that leads.
    fn atomic(&mut self, n: usize) -> Place {
        let h = self.held.expect("an atomic var is used in atomic { } only");
        let to = Ty::Ref(false, Rc::new(self.vars[h].ty.clone()));
        let g = self.global(n);
        let ret = Ty::Ref(true, Rc::new(self.pty(&g)));
        let f = self.id(Key::Atomic(n, to.clone()), |u| {
            let sig = Sig { params: vec![to.clone()], ret: ret.clone(), src: vec![0] };
            let var = |ty: &Ty| Var { ty: ty.clone(), name: None, stands: false, line: 0 };
            let body = vec![(0, Stmt::Decl(1)), (0, Stmt::Set(Place::Var(1), Exp::Lend(true, g))), (0, Stmt::Ret(1))];
            let id = u.new_fn(sig);
            u.made.push((id, Fn { params: vec![0], ret: ret.clone(), src: vec![0], body, vars: vec![var(&to), var(&ret)], around: 0 }));
            id
        });
        let h = self.tmp(to, Exp::Lend(false, Place::Var(h)));
        let p = self.tmp(ret, Exp::Call(f, vec![h]));
        Place::Deref(Box::new(Place::Var(p)))
    }

    // ---- Variables ----

    fn var(&mut self, ty: Ty, v: Option<V>) -> X {
        let name = v.map(|v| &self.f.vars[v]).filter(|x| matches!(x.kind, Kind::Named | Kind::Walks)).map(|x| x.name.trim_end_matches("$p").to_string());
        let line = v.map_or(self.line, |v| self.f.vars[v].line);
        self.vars.push(Var { ty, name, stands: false, line });
        self.vars.len() - 1
    }
    fn push(&mut self, s: Stmt) {
        self.out.push((self.line, s))
    }
    fn tmp(&mut self, t: Ty, e: Exp) -> X {
        let x = self.var(t, None);
        self.push(Stmt::Decl(x));
        self.push(Stmt::Set(Place::Var(x), e));
        x
    }
    fn lit(&mut self, t: Ty, n: i64) -> X {
        self.tmp(t.clone(), Exp::Lit(t.clone(), t.wrap(n)))
    }
    fn unit(&mut self) -> X {
        self.tmp(Ty::Unit, Exp::Unit)
    }
    /// A value from a place that nobody knows.
    fn unknown(&mut self, t: Ty) -> X {
        let f = self.id(Key::Unknown(t.clone()), |u| u.new_fn(Sig { params: vec![], ret: t.clone(), src: vec![] }));
        self.tmp(t, Exp::Call(f, vec![]))
    }
    fn vty(&mut self, v: V) -> Ty {
        let x = &self.f.vars[v];
        let t = self.ty(&x.ty);
        // What the compiler has made is for writing only if that is done.
        match t {
            Ty::Slice(_, t) if x.kind == Kind::Made => Ty::Slice(self.uses.leads.contains(&v), t),
            Ty::Ref(_, t) if x.kind == Kind::Made => Ty::Ref(self.uses.leads.contains(&v), t),
            t => t,
        }
    }
    fn decl(&mut self, v: V, t: Ty) -> X {
        let x = self.var(t, Some(v));
        self.named.insert(x);
        self.push(Stmt::Decl(x));
        self.at.insert(v, Place::Var(x));
        if self.f.vars[v].name == HELD {
            self.held = Some(x)
        }
        x
    }
    /// What `f` unfolds, as a block of its own.
    fn block(&mut self, f: impl FnOnce(&mut Self)) -> Block {
        let (out, halves) = (std::mem::take(&mut self.out), self.halves.clone());
        f(self);
        // One that got a value as a whole in there is whole.
        self.halves = halves.into_iter().filter(|(x, h)| self.halves.get(x) == Some(h)).collect();
        std::mem::replace(&mut self.out, out)
    }
    /// What was unfolded since there is a block, and its variables end: but those that `keep` says are declared before it.
    fn wrap(&mut self, from: usize, ends: bool, keep: impl std::ops::Fn(&Self, X) -> bool) {
        let all = self.out.split_off(from);
        let (before, rest): (Block, Block) = all.into_iter().partition(|s| matches!(s.1, Stmt::Decl(x) if keep(self, x)));
        self.out.extend(before);
        let apart = |s: &Stmt| matches!(s, Stmt::Split(x, ..) if self.halves.contains_key(x));
        if rest.iter().any(|s| apart(&s.1)) && !ends {
            // Its parts are still wanted.
            self.out.extend(rest)
        } else if rest.iter().any(|s| matches!(s.1, Stmt::Decl(_) | Stmt::Split(..))) {
            self.push(Stmt::Block(rest))
        } else {
            self.out.extend(rest)
        }
    }

    // ---- Places ----

    /// The type of a place.
    fn pty(&self, p: &Place) -> Ty {
        let of = |t: &Ty| match t {
            Ty::Ref(_, t) | Ty::Slice(_, t) | Ty::Arr(_, t) | Ty::List(_, t) => self.c.prog.open(t).clone(),
            t => unreachable!("nothing is in a {t:?}: {p:?}"),
        };
        match p {
            Place::Var(x) => self.vars[*x].ty.clone(),
            Place::Glob(g) => self.c.prog.globs[*g].0.clone(),
            Place::Fld(p, b) => match self.pty(p) {
                Ty::Pair(a, c) => (*if *b { c } else { a }).clone(),
                Ty::Own(_, t) => (*t).clone(),
                t => unreachable!("no field is in a {t:?}"),
            },
            Place::Idx(p, ..) | Place::Ent(p, _) | Place::Deref(p) | Place::At(p, _) => of(&self.pty(p)),
            Place::Com(p) => match self.pty(p) {
                Ty::Node(n) => self.c.prog.nodes[n].common.clone(),
                t => unreachable!("a {t:?} is no node"),
            },
        }
    }
    fn is_node(&self, t: &T) -> bool {
        self.f.cx.node(t)
    }
    /// A place; a value that has none yet gets a variable. `w`: to write there.
    fn place(&mut self, e: &'a TE, w: bool) -> Place {
        self.line = if e.line > 0 { e.line } else { self.line };
        match &e.k {
            TEK::Local(v) => match self.at.get(v) {
                Some(p) => p.clone(),
                None => {
                    // Nobody gives it a value here.
                    let t = self.vty(*v);
                    let x = self.decl(*v, t);
                    Place::Var(x)
                }
            },
            TEK::Global(n) if self.f.cx.atomic.contains(n) => self.atomic(*n),
            TEK::Global(n) => self.global(*n),
            TEK::Field(a, n) => {
                let t = self.f.res(&a.ty);
                if let T::List(..) = t {
                    // How many are in it is no place: who wants that asks `count`.
                    return self.place(a, w);
                }
                let (p, of) = if self.is_node(&t) { (self.node_at(a), self.commons(&t)) } else {
                    let T::Struct(i, _) = &t else { unreachable!("a field of {t:?}") };
                    let p = self.place(a, w);
                    let p = if let Ty::Own(..) = self.pty(&p) { Place::Fld(Box::new(p), true) } else { p };
                    (p, self.f.cx.structs[*i].fields.len())
                };
                fld(p, *n, of)
            }
            TEK::Index(b, i, true) => {
                let T::Arr(n, _) = self.f.res(&b.ty) else { unreachable!("an element of {:?}", b.ty) };
                let (b, list) = self.elements(b);
                let p = self.place(b, w);
                let x = self.val(i, None, false);
                if list { Place::Ent(Box::new(p), x) } else { Place::Idx(Box::new(p), n, x) }
            }
            TEK::Index(b, i, false) => {
                let base = self.base(b, w);
                let x = self.val(i, None, false);
                let t = self.ty(&e.ty);
                self.element(base, Some(x), t)
            }
            TEK::Deref(a) => match self.f.res(&a.ty) {
                T::Ptr(_) => {
                    let base = self.base(a, w);
                    let t = self.ty(&e.ty);
                    self.element(base, None, t)
                }
                T::Ref(_) => self.node_at(e),
                T::Lent(t, _) if matches!(&a.k, TEK::Local(v) if self.off.contains_key(v)) => {
                    let base = self.base(a, w);
                    let t = self.ty(&t);
                    self.element(base, None, t)
                }
                _ => {
                    let p = self.place(a, w);
                    Place::Deref(Box::new(self.read_by(p)))
                }
            },
            TEK::Do(b, x) if quiet(e) && x.place() => {
                self.still(b, x);
                self.place(x, w)
            }
            _ => {
                let m = w.then(|| match self.ty(&e.ty) {
                    Ty::Slice(_, t) if matches!(e.k, TEK::Slice(..) | TEK::Do(..)) => Some(Ty::Slice(true, t)),
                    _ => None,
                }).flatten();
                Place::Var(self.val(e, m.as_ref(), true))
            }
        }
    }
    fn commons(&self, t: &T) -> usize {
        match t {
            T::Struct(i, _) => self.f.cx.structs[*i].fields.len(),
            T::Enum(i, _) => self.f.cx.enums[*i].common.len(),
            _ => unreachable!(),
        }
    }
    /// What this node has in all its variants.
    fn node_at(&mut self, e: &'a TE) -> Place {
        Place::Com(Box::new(self.shared(e)))
    }
    /// The place of the `Shared` whose node this is.
    fn shared(&mut self, e: &'a TE) -> Place {
        let TEK::Deref(r) = &e.k else { unreachable!("a node is reached by a Shared") };
        self.place(r, false)
    }
    /// The list whose room this is.
    fn room(&self, e: &'a TE) -> Option<&'a TE> {
        if let TEK::Field(l, 1) = &e.k && let T::List(..) = self.f.res(&l.ty) { Some(l) } else { None }
    }
    /// The array, or the list if the bool says so, whose elements these are.
    fn elements(&mut self, mut e: &'a TE) -> (&'a TE, bool) {
        loop {
            if let Some(l) = self.room(e) {
                return (l, true);
            }
            e = match &e.k {
                TEK::Do(b, x) if x.place() => {
                    self.still(b, x);
                    x
                }
                TEK::Deref(a) if let TEK::Addr(p, _) = &a.k => p,
                TEK::Deref(a) if let TEK::Do(b, x) = &a.k && let TEK::Addr(p, _) = &x.k => {
                    self.still(b, p);
                    p
                }
                _ => return (e, false),
            }
        }
    }
    /// The statements before a value. If all that happens until that is there is that places are found, the names for
    /// these are the places themselves; otherwise references.
    fn still(&mut self, b: &'a [TS], x: &'a TE) {
        let still = std::mem::replace(&mut self.quiet, b.iter().all(still) && quiet(x));
        b.iter().for_each(|s| self.stmt(s, None));
        self.quiet = still
    }
    /// The list whose length this is.
    fn count(&self, e: &'a TE) -> Option<&'a TE> {
        if let TEK::Field(l, 0) = &e.k && let T::List(..) = self.f.res(&l.ty) { Some(l) } else { None }
    }
    /// Where a pointer leads, and how many elements behind that.
    fn base(&mut self, e: &'a TE, w: bool) -> (Base, Option<X>) {
        match &e.k {
            TEK::Half(a, true) => {
                let p = self.place(a, w);
                (Base::Slice(p), None)
            }
            TEK::Addr(a, _) => {
                if let Some(l) = self.room(a) {
                    return (Base::List(self.place(l, w)), None);
                }
                let (T::Ptr(to), t) = (self.f.res(&e.ty), self.f.res(&a.ty)) else { return self.raw(e) };
                let p = self.place(a, w);
                match t {
                    T::Arr(n, t) if *t == *to => (Base::Arr(p, n), None),
                    t if t == *to => (Base::One(p), None),
                    // As something else: nobody follows that.
                    _ => {
                        self.tmp(SIZE, Exp::Ask(SIZE));
                        (Base::Raw, None)
                    }
                }
            }
            TEK::Str(n) => {
                let n = self.f.cx.texts()[*n] as u32;
                let g = self.id(Key::Text(n), |u| {
                    u.c.prog.globs.push((Ty::Arr(n, Rc::new(Ty::Int(false, 8))), n == 0));
                    u.c.prog.globs.len() - 1
                });
                (Base::Arr(Place::Glob(g), n), None)
            }
            TEK::Bin(o @ (BinOp::Add | BinOp::Sub), a, n) => {
                let (b, off) = self.base(a, w);
                let x = self.val(n, None, false);
                let o = if *o == BinOp::Add { Op::Add } else { Op::Sub };
                let x = match off {
                    None if o == Op::Add => x,
                    off => {
                        let (at, x) = (off.unwrap_or_else(|| self.lit(SIZE, 0)), self.int(x, false, BITS));
                        self.tmp(SIZE, Exp::Op(false, BITS, o, at, x))
                    }
                };
                (b, Some(x))
            }
            TEK::Local(v) if let Some(p) = self.alias.get(v) => (Base::One(p.clone()), None),
            TEK::Local(v) if let Some(p) = self.at.get(v).cloned() => match self.pty(&p) {
                Ty::Slice(..) => (Base::Slice(p), self.off.get(v).copied()),
                Ty::Ref(_, t) if let (Ty::Arr(n, _), Some(o)) = ((*t).clone(), self.off.get(v).copied()) => (Base::Arr(Place::Deref(Box::new(p)), n), Some(o)),
                Ty::Ref(..) => (Base::One(Place::Deref(Box::new(p))), None),
                _ => self.raw(e),
            },
            TEK::Do(b, x) => {
                self.list(b);
                self.base(x, w)
            }
            TEK::Plain(a) => self.base(a, w),
            TEK::Cast(a) if self.f.res(&a.ty) == self.f.res(&e.ty) => self.base(a, w),
            _ => self.raw(e),
        }
    }
    fn raw(&mut self, e: &'a TE) -> (Base, Option<X>) {
        self.val(e, None, false);
        (Base::Raw, None)
    }
    /// `p`: on the way to something. What an `&` leads to is not there where the `&` is: that is copied first.
    fn read_by(&mut self, p: Place) -> Place {
        match self.pty(&p) {
            t @ (Ty::Ref(false, _) | Ty::Slice(false, _)) if !matches!(p, Place::Var(_) | Place::Glob(_)) => Place::Var(self.tmp(t, Exp::Get(p))),
            _ => p,
        }
    }
    /// An element from there on; `t`: its type.
    fn element(&mut self, (b, off): (Base, Option<X>), i: Option<X>, t: Ty) -> Place {
        let x = |u: &mut Self| match (off, i) {
            (Some(o), Some(i)) => {
                let (o, i) = (u.int(o, false, BITS), u.int(i, false, BITS));
                u.tmp(SIZE, Exp::Op(false, BITS, Op::Add, o, i))
            }
            (Some(x), None) | (None, Some(x)) => x,
            (None, None) => u.lit(SIZE, 0),
        };
        match b {
            // All of them.
            Base::Arr(p, _) | Base::One(p) if self.pty(&p) == t => p,
            Base::Arr(p, n) => Place::Idx(Box::new(p), n, x(self)),
            Base::List(p) => Place::Ent(Box::new(p), x(self)),
            Base::Slice(p) => {
                let p = self.read_by(p);
                Place::At(Box::new(p), x(self))
            }
            Base::One(_) | Base::Raw => {
                let r = self.unknown(Ty::Ref(true, Rc::new(t)));
                Place::Deref(Box::new(Place::Var(r)))
            }
        }
    }
    /// So many elements from there on, or all; `t`: their type.
    fn cut(&mut self, (b, off): (Base, Option<X>), many: Option<X>, m: bool, t: Ty) -> X {
        let ty = Ty::Slice(m, Rc::new(t));
        let b = if let Base::Slice(p) = b { Base::Slice(self.read_by(p)) } else { b };
        let lo = off.unwrap_or_else(|| self.lit(SIZE, 0));
        let hi = match (many, &b) {
            (Some(n), _) if off.is_some() => {
                let (lo, n) = (self.int(lo, false, BITS), self.int(n, false, BITS));
                self.tmp(SIZE, Exp::Op(false, BITS, Op::Add, lo, n))
            }
            (Some(n), _) => n,
            (None, Base::Arr(_, n)) => self.lit(SIZE, *n as i64),
            (None, Base::List(p)) => self.tmp(SIZE, Exp::Count(p.clone())),
            (None, Base::Slice(p)) => self.tmp(SIZE, Exp::Len(p.clone())),
            (None, _) => lo,
        };
        match b {
            Base::Arr(p, n) => self.tmp(ty, Exp::CutA(m, p, n, lo, hi)),
            Base::List(p) => self.tmp(ty, Exp::CutL(m, p, lo, hi)),
            Base::Slice(p) => self.tmp(ty, Exp::CutS(m, p, lo, hi)),
            // One that stands alone is no array: what comes behind it nobody knows.
            Base::One(_) | Base::Raw => self.unknown(ty),
        }
    }

    /// A field of a variable with an owner that is given away: the variable is taken apart, so that each field has one of
    /// its own.
    fn open(&mut self, p: Place) -> Place {
        let Place::Fld(q, b) = &p else { return p };
        let Place::Var(x) = self.open((**q).clone()) else { return p };
        let Ty::Pair(s, t) = self.vars[x].ty.clone() else { return p };
        let (a, c) = match self.halves.get(&x) {
            Some(h) => *h,
            None => {
                let h = (self.var((*s).clone(), None), self.var((*t).clone(), None));
                self.push(Stmt::Split(x, h.0, h.1));
                self.halves.insert(x, h);
                h
            }
        };
        Place::Var(if *b { c } else { a })
    }

    // ---- Values ----

    /// Lends on what leads from there.
    fn reborrow(&mut self, p: Place, m: bool) -> X {
        match self.pty(&p) {
            Ty::Ref(_, t) => self.tmp(Ty::Ref(m, t), Exp::Lend(m, Place::Deref(Box::new(p)))),
            Ty::Slice(_, t) => self.cut((Base::Slice(p), None), None, m, (*t).clone()),
            t => unreachable!("a {t:?} leads nowhere"),
        }
    }
    /// The same for who only reads, if one who writes is there.
    fn fit(&mut self, x: X, want: Option<&Ty>) -> X {
        match (&self.vars[x].ty, want) {
            (Ty::Ref(true, _), Some(Ty::Ref(false, _))) | (Ty::Slice(true, _), Some(Ty::Slice(false, _))) => self.reborrow(Place::Var(x), false),
            _ => x,
        }
    }
    /// The value of an expression, in a variable. `want`: the type of the place it goes to; `lend`: that is a parameter, or
    /// a name of the compiler.
    fn val(&mut self, e: &'a TE, want: Option<&Ty>, lend: bool) -> X {
        self.line = if e.line > 0 { e.line } else { self.line };
        let t = self.f.res(&e.ty);
        if let Some(l) = self.count(e) {
            let p = self.place(l, false);
            let n = self.tmp(SIZE, if self.counts { Exp::Ask(SIZE) } else { Exp::Count(p) });
            let t = self.ty(&t);
            return if t == SIZE { n } else { self.tmp(t.clone(), Exp::Conv(t, n)) };
        }
        if e.place() {
            let p = self.place(e, false);
            let have = self.pty(&p);
            return match &have {
                // A pointer as a number.
                Ty::Ref(..) | Ty::Slice(..) if matches!(t, T::Ptr(_)) => match &e.k {
                    TEK::Local(v) if let Some(o) = self.off.get(v) => self.tmp(SIZE, Exp::Get(Place::Var(*o))),
                    _ => self.tmp(SIZE, Exp::Ask(SIZE)),
                },
                _ if let (T::Lent(to, m), TEK::Local(v)) = (&t, &e.k) && self.off.contains_key(v) => {
                    // A name that walks over elements.
                    let b = self.base(e, *m);
                    let to = self.ty(to);
                    let q = self.element(b, None, to);
                    let m = if let Some(Ty::Ref(m, _)) = want { *m } else { matches!(have, Ty::Ref(true, _) | Ty::Slice(true, _)) };
                    self.tmp(Ty::Ref(m, Rc::new(self.pty(&q))), Exp::Lend(m, q))
                }
                Ty::Ref(true, _) | Ty::Slice(true, _) => {
                    let less = matches!(want, Some(Ty::Ref(false, _) | Ty::Slice(false, _)));
                    if lend || less { self.reborrow(p, !less) } else { self.tmp(have, Exp::Get(p)) }
                }
                _ if have.owns() => {
                    let p = self.open(p);
                    self.tmp(have, Exp::Get(p))
                }
                _ => self.tmp(have, Exp::Get(p)),
            };
        }
        match &e.k {
            TEK::Local(_) | TEK::Global(_) | TEK::Deref(_) | TEK::Index(..) | TEK::Field(..) => unreachable!("a place"),
            TEK::At(_) | TEK::Is(..) => unreachable!("only while lowering"),
            TEK::Int(n) => match self.ty(&t) {
                t @ (Ty::Int(..) | Ty::Bool) => self.lit(t, *n),
                t => self.unknown(t),
            },
            TEK::Str(_) => self.tmp(SIZE, Exp::Ask(SIZE)),
            TEK::Bin(BinOp::LAnd | BinOp::LOr, a, b) => {
                let and = matches!(e.k, TEK::Bin(BinOp::LAnd, ..));
                let r = self.var(Ty::Bool, None);
                self.push(Stmt::Decl(r));
                let x = self.val(a, None, false);
                let first = self.block(|u| u.push(Stmt::Set(Place::Var(r), Exp::Get(Place::Var(x)))));
                let other = self.block(|u| {
                    let y = u.val(b, None, false);
                    u.push(Stmt::Set(Place::Var(r), Exp::Get(Place::Var(y))))
                });
                let (yes, no) = if and { (other, first) } else { (first, other) };
                self.push(Stmt::Ite(x, yes, no));
                r
            }
            TEK::Bin(o, a, b) => self.bin(*o, a, b, &t),
            TEK::Un(o, a) => {
                let x = self.val(a, None, false);
                let t = self.vars[x].ty.clone();
                let Ty::Int(s, n) = t else {
                    let z = self.lit(Ty::Bool, 0);
                    return self.tmp(Ty::Bool, Exp::Op(false, 1, Op::Eq, x, z));
                };
                match o {
                    UnOp::LNot => {
                        let z = self.lit(t, 0);
                        self.tmp(Ty::Bool, Exp::Op(s, n, Op::Eq, x, z))
                    }
                    UnOp::Neg => {
                        let z = self.lit(t.clone(), 0);
                        self.tmp(t, Exp::Op(s, n, Op::Sub, z, x))
                    }
                    _ => {
                        let z = self.lit(t.clone(), if s { -1 } else { (1i64 << n) - 1 });
                        self.tmp(t, Exp::Op(s, n, Op::Xor, z, x))
                    }
                }
            }
            TEK::Cast(a) => self.cast(a, &t),
            TEK::Plain(a) => {
                let x = self.val(a, want, lend);
                match (self.vars[x].ty.clone(), self.ty(&t)) {
                    (Ty::Fn(false, _), to @ Ty::Fn(true, n)) => self.as_closure(x, n, to),
                    _ => x,
                }
            }
            TEK::Call(f, args) => {
                let f = self.function(*f);
                let params = if self.c.prog.main == Some(f) { vec![] } else { self.c.prog.fns[f].params.clone() };
                let xs = self.args(args, &params, true);
                let r = self.tmp(self.c.prog.fns[f].ret.clone(), Exp::Call(f, xs));
                self.line = if e.line > 0 { e.line } else { self.line };
                // The tree has the type that is wanted already.
                let t = self.ty(&t);
                self.fit(r, want.or(Some(&t)))
            }
            TEK::CallP(f, args) => {
                let f = self.val(f, None, true);
                let Ty::Fn(_, n) = self.vars[f].ty else { unreachable!("nobody can call this") };
                let s = self.c.prog.sigs[n].clone();
                let xs = self.args(args, &s.params, true);
                let r = self.tmp(s.ret, Exp::Via(f, xs));
                let t = self.ty(&t);
                self.fit(r, want.or(Some(&t)))
            }
            TEK::Addr(a, m) => {
                let m = if let Some(Ty::Ref(m, _)) = want { *m } else { *m };
                let p = self.place(a, m);
                let r = self.tmp(Ty::Ref(m, Rc::new(self.pty(&p))), Exp::Lend(m, p));
                if let T::Ptr(_) = t { self.tmp(SIZE, Exp::Ask(SIZE)) } else { r }
            }
            TEK::Make(j, args) => {
                let t = self.ty(&t);
                let holds = match (&t, j) {
                    (t, Some(j)) => t.variant(*j).cloned().unwrap_or(Ty::Unit),
                    (Ty::Own(_, t), None) => (**t).clone(),
                    (t, None) => t.clone(),
                };
                let x = self.pack(args, &holds);
                match (&t, j) {
                    (_, Some(j)) => self.tmp(t.clone(), Exp::Inj(t, *j, x)),
                    (Ty::Own(n, _), None) => self.tmp(t.clone(), Exp::Own(*n, x)),
                    _ => x,
                }
            }
            TEK::Replace(to, v) => {
                let p = if let TEK::Addr(p, _) = &to.k { p } else { to };
                let t = self.ety(p);
                let (x, mut q) = self.value_for(v, &t, p);
                if let (Ty::Ref(_, u), false) = (self.pty(&q), self.pty(&q) == self.vars[x].ty) && *u == self.vars[x].ty {
                    q = Place::Deref(Box::new(q))
                }
                self.tmp(self.pty(&q), Exp::Swap(q, x))
            }
            TEK::Func(f) => {
                let f = self.function(*f);
                let t = self.ty(&t);
                let Ty::Fn(k, n) = t else { unreachable!() };
                let x = self.unit();
                self.tmp(t, Exp::Fn(k, n, f, Ty::Unit, x))
            }
            TEK::Closure(n) => self.closure(*n, &t),
            TEK::Do(b, x) => {
                if let Some(x) = self.list_op(b, x, want) {
                    return x;
                }
                if quiet(e) {
                    self.still(b, x);
                    return self.val(x, want, lend);
                }
                let left = self.list_to(b, Some(x));
                let y = self.val(x, want, lend);
                self.ends(&left, Some(y));
                y
            }
            TEK::Slice(p, n) => {
                let Ty::Slice(m, el) = self.ty(&t) else { unreachable!() };
                let m = if let Some(Ty::Slice(m, _)) = want { *m } else { m };
                let b = self.base(p, m);
                // All of a list: how many that are is read to lend it.
                let many = if let (Base::List(_), None) = (&b.0, b.1) && self.length(n).is_some() {
                    None
                } else {
                    Some(self.val(n, None, false))
                };
                self.line = if e.line > 0 { e.line } else { self.line };
                let el = match &b.0 {
                    Base::Arr(p, _) | Base::List(p) | Base::Slice(p) => self.inner(p),
                    Base::One(_) | Base::Raw => (*el).clone(),
                };
                self.cut(b, many, m, el)
            }
            TEK::Half(a, ptr) => {
                let p = self.place(a, false);
                let n = self.tmp(SIZE, Exp::Len(p));
                if *ptr { self.tmp(SIZE, Exp::Ask(SIZE)) } else { n }
            }
            TEK::Empty => {
                let t = match want {
                    Some(t) => t.clone(),
                    None => self.ty(&t),
                };
                self.tmp(t.clone(), Exp::Start(t))
            }
            TEK::Panic(a) => {
                self.val(a, None, true);
                self.push(Stmt::Stop);
                let t = self.ty(&t);
                self.unknown(t)
            }
            TEK::Check(a, b, _) => {
                let x = self.val(a, None, false);
                // How many there are is looked at by the machine itself, where the element or the part is wanted.
                if !quiet(b) {
                    self.val(b, None, false);
                }
                x
            }
            TEK::Show(a, _, more) => {
                self.val(a, None, true);
                more.iter().for_each(|a| _ = self.val(a, None, true));
                let t = self.ty(&t);
                if t == Ty::Unit { self.unit() } else { self.unknown(t) }
            }
        }
    }
    /// What is in it, or where it leads.
    fn inside(&self, t: &Ty) -> Option<Ty> {
        if let Ty::Ref(_, t) | Ty::Slice(_, t) | Ty::Arr(_, t) | Ty::List(_, t) = t { Some(self.c.prog.open(t).clone()) } else { None }
    }
    fn inner(&self, p: &Place) -> Ty {
        let (Ty::Arr(_, t) | Ty::List(_, t) | Ty::Slice(_, t)) = self.pty(p) else { unreachable!("no elements") };
        self.c.prog.open(&t).clone()
    }
    /// The list whose length this is, as a word.
    fn length(&self, e: &'a TE) -> Option<&'a TE> {
        if let TEK::Cast(a) = &e.k { self.length(a) } else { self.count(e) }
    }
    /// The type of a place, as it is declared: behind an `&` the tree says `[]T` of a `[]mut T`.
    fn ety(&mut self, e: &'a TE) -> Ty {
        let t = match &e.k {
            TEK::Local(v) => self.at.get(v).cloned().map(|p| self.pty(&p)),
            TEK::Deref(a) if let T::Lent(to, _) = self.f.res(&a.ty) => {
                // A name that walks over elements leads to all of them.
                if matches!(a.k, TEK::Local(v) if self.off.contains_key(&v)) {
                    Some(self.ty(&to))
                } else {
                    let t = self.ety(a);
                    self.inside(&t)
                }
            }
            TEK::Field(a, n) if let T::Struct(i, _) = self.f.res(&a.ty) && !self.is_node(&T::Struct(i, Rc::new(vec![]))) => {
                let (t, of) = (self.ety(a), self.f.cx.structs[i].fields.len());
                let mut t = if let Ty::Own(_, t) = t { (*t).clone() } else { t };
                for _ in 0..*n {
                    let Ty::Pair(_, r) = t else { unreachable!() };
                    t = (*r).clone()
                }
                if *n + 1 < of {
                    let Ty::Pair(a, _) = t else { unreachable!() };
                    t = (*a).clone()
                }
                Some(t)
            }
            TEK::Index(a, _, true) if self.room(a).is_none() => {
                let t = self.ety(a);
                self.inside(&t)
            }
            _ => None,
        };
        t.unwrap_or_else(|| self.ty(&e.ty))
    }
    /// An integer as one of this type.
    fn int(&mut self, x: X, s: bool, n: u8) -> X {
        let t = Ty::Int(s, n);
        if self.vars[x].ty == t { x } else { self.tmp(t.clone(), Exp::Conv(t, x)) }
    }
    fn bin(&mut self, o: BinOp, a: &'a TE, b: &'a TE, t: &T) -> X {
        let o = match o {
            BinOp::Add => Op::Add, BinOp::Sub => Op::Sub, BinOp::Mul => Op::Mul, BinOp::Div => Op::Div, BinOp::Rem => Op::Mod,
            BinOp::And => Op::And, BinOp::Or => Op::Or, BinOp::Xor => Op::Xor, BinOp::Shl => Op::Shl, BinOp::Shr => Op::Shr,
            BinOp::Eq => Op::Eq, BinOp::Ne => Op::Ne, BinOp::Lt => Op::Lt, BinOp::Le => Op::Le, BinOp::Gt => Op::Gt, BinOp::Ge => Op::Ge,
            BinOp::LAnd | BinOp::LOr => unreachable!(),
        };
        // `x == None`
        if let (T::Enum(..), TEK::Make(Some(j), l)) = (self.f.res(&a.ty), &b.k) && l.is_empty() {
            let p = self.place(a, false);
            let x = self.tmp(Ty::Bool, Exp::Is(p, *j));
            if o == Op::Eq {
                return x;
            }
            let z = self.lit(Ty::Bool, 0);
            return self.tmp(Ty::Bool, Exp::Op(false, 1, Op::Eq, x, z));
        }
        let (x, y) = (self.val(a, None, true), self.val(b, None, true));
        let t = self.ty(t);
        match (&self.vars[x].ty, &self.vars[y].ty) {
            (Ty::Int(s, n), Ty::Int(r, m)) => {
                // The smaller one fits into the other: that is how numbers of two types get here. A shift goes as far as
                // a byte says.
                let (s, n) = if m > n && !matches!(o, Op::Shl | Op::Shr) { (*r, *m) } else { (*s, *n) };
                let (x, y) = (self.int(x, s, n), if matches!(o, Op::Shl | Op::Shr) { self.int(y, false, 8) } else { self.int(y, s, n) });
                let b = if t == Ty::Bool { t.clone() } else { Ty::Int(s, n) };
                let r = self.tmp(b.clone(), Exp::Op(s, n, o, x, y));
                match t {
                    Ty::Int(s, n) if t != b => self.int(r, s, n),
                    _ => r,
                }
            }
            (Ty::Bool, Ty::Bool) => self.tmp(t, Exp::Op(false, 1, o, x, y)),
            (Ty::Node(n), Ty::Node(m)) if n == m => {
                let r = self.tmp(Ty::Bool, Exp::Same(x, y));
                if o == Op::Eq {
                    return r;
                }
                let z = self.lit(Ty::Bool, 0);
                self.tmp(Ty::Bool, Exp::Op(false, 1, Op::Eq, r, z))
            }
            _ => self.tmp(t.clone(), Exp::Start(t)),
        }
    }
    fn cast(&mut self, a: &'a TE, to: &T) -> X {
        let (from, t) = (self.f.res(&a.ty), self.ty(to));
        // What an enum holds that has only one thing to hold: whether it is there is asked behind that.
        if let T::Enum(..) = from && let Some(j) = self.f.cx.niche(&from) && t != SIZE {
            let p = self.place(a, false);
            let holds = self.pty(&p).variant(j).cloned().unwrap();
            let (r, y) = (self.var(t.clone(), None), self.var(holds, None));
            self.push(Stmt::Decl(r));
            let yes = self.block(|u| {
                let y = u.fit(y, Some(&t));
                u.push(Stmt::Set(Place::Var(r), Exp::Get(Place::Var(y))))
            });
            let no = self.block(|u| {
                let y = u.unknown(t.clone());
                u.push(Stmt::Set(Place::Var(r), Exp::Get(Place::Var(y))))
            });
            self.push(Stmt::Case(p, j, None, y, yes, no));
            return r;
        }
        if let T::Enum(..) = from && self.f.cx.niche(&from).is_some() && a.place() {
            // Whether it has something: it is looked at, and stays where it is.
            let p = self.place(a, false);
            self.tmp(Ty::Bool, Exp::Is(p, 0));
            return self.tmp(t.clone(), Exp::Ask(t));
        }
        if let (T::Ptr(_), Ty::Int(..)) = (&from, &t) {
            // Who only counts where something is does not look there.
            let counts = std::mem::replace(&mut self.counts, true);
            let (b, off) = self.base(a, false);
            self.counts = counts;
            return match (b, off) {
                (Base::Raw | Base::One(_), _) => self.tmp(t.clone(), Exp::Ask(t)),
                (_, Some(x)) => self.tmp(t.clone(), Exp::Conv(t, x)),
                (_, None) => self.lit(t, 0),
            };
        }
        let x = self.val(a, None, true);
        match (self.vars[x].ty.clone(), &t) {
            (Ty::Int(..) | Ty::Bool, Ty::Int(..)) => self.tmp(t.clone(), Exp::Conv(t, x)),
            (have, t) if have == *t => x,
            (_, Ty::Int(..)) => self.tmp(t.clone(), Exp::Ask(t)),
            _ => self.unknown(t),
        }
    }
    /// Values from the left to the right. What a variable with an owner gives stays there until all are worked out if one
    /// behind it may leave the function: then it is cleaned up there.
    fn args(&mut self, args: &'a [TE], types: &[Ty], lend: bool) -> Vec<X> {
        let (mut xs, mut late) = (vec![], vec![]);
        for (n, (a, t)) in args.iter().zip(types).enumerate() {
            let mut a = a;
            if t.owns() && args[n + 1..].iter().any(early) {
                while let TEK::Do(b, x) = &a.k && let TEK::Local(_) | TEK::Do(..) = x.k {
                    self.list(b);
                    a = x
                }
                if a.place() {
                    late.push((n, a));
                    xs.push(X::MAX);
                    continue;
                }
            }
            xs.push(self.val(a, Some(t), lend))
        }
        for (n, a) in late {
            xs[n] = self.val(a, Some(&types[n]), lend)
        }
        xs
    }
    /// The values of a struct, a variant or a node as one.
    fn pack(&mut self, args: &'a [TE], holds: &Ty) -> X {
        let (mut ts, mut t) = (vec![], holds);
        for _ in 1..args.len() {
            let Ty::Pair(a, b) = t else { unreachable!("{} values in a {holds:?}", args.len()) };
            ts.push((**a).clone());
            t = b
        }
        ts.push(t.clone());
        let xs = self.args(args, &ts, false);
        self.together(xs)
    }
    fn together(&mut self, mut xs: Vec<X>) -> X {
        let Some(last) = xs.pop() else { return self.unit() };
        xs.into_iter().rev().fold(last, |r, x| {
            let t = Ty::Pair(Rc::new(self.vars[x].ty.clone()), Rc::new(self.vars[r].ty.clone()));
            self.tmp(t, Exp::Mk(x, r))
        })
    }
    /// `push`, `pop` and `clear`, as the library writes them out.
    fn list_op(&mut self, b: &'a [TS], x: &'a TE, want: Option<&Ty>) -> Option<X> {
        let n = b.len();
        if let Some(TS::Set(l, e)) = b.last() && let TEK::Int(0) = e.k && let Some(list) = self.count(l) {
            let before = &b[..n - 1];
            if before.iter().all(still) { self.still(before, e) } else { self.list(before) }
            let p = self.place(list, true);
            let t = self.pty(&p);
            self.push(Stmt::Set(p, Exp::Start(t)));
            return Some(self.val(x, want, false));
        }
        let [before @ .., TS::Init(r, _), TS::If(c, yes, _)] = b else { return None };
        let (TEK::Bin(BinOp::Ne, l, _), [first, ..]) = (&c.k, &yes[..]) else { return None };
        let list = self.count(l)?;
        let (TEK::Local(r), TS::Set(l, v)) = (&r.k, first) else { return None };
        if !matches!(x.k, TEK::Local(v) if v == *r) {
            return None;
        }
        if let TEK::Index(a, ..) = &l.k && self.room(a).is_some() {
            // The list is where it was found, if nothing happens until the value is there.
            if before.iter().all(still) { self.still(before, v) } else { self.list(before) }
            let el = if let Ty::List(_, t) = self.ety(list) { (*t).clone() } else { unreachable!() };
            let y = self.val(v, Some(&el), false);
            let p = self.place(list, true);
            return Some(self.tmp(Ty::Bool, Exp::Push(p, y)));
        }
        self.count(l)?;
        if before.iter().all(still) { self.still(before, v) } else { self.list(before) }
        let t = match want {
            Some(t) => t.clone(),
            None => self.ty(&x.ty),
        };
        let r = self.var(t.clone(), None);
        self.push(Stmt::Decl(r));
        let p = self.place(list, true);
        let (some, none) = if t.variant(0) == Some(&Ty::Unit) { (1, 0) } else { (0, 1) };
        let (n, z) = (self.tmp(SIZE, Exp::Count(p.clone())), self.lit(SIZE, 0));
        let c = self.tmp(Ty::Bool, Exp::Op(false, BITS, Op::Ne, n, z));
        let el = self.inner(&p);
        let yes = self.block(|u| {
            let y = u.tmp(el, Exp::Last(p));
            u.push(Stmt::Set(Place::Var(r), Exp::Inj(t.clone(), some, y)))
        });
        let no = self.block(|u| {
            let y = u.unit();
            u.push(Stmt::Set(Place::Var(r), Exp::Inj(t.clone(), none, y)))
        });
        self.push(Stmt::Ite(c, yes, no));
        Some(r)
    }

    // ---- Closures ----

    /// A function where a closure is wanted: one that has it as its only variable from outside.
    fn as_closure(&mut self, x: X, n: usize, to: Ty) -> X {
        let has = self.vars[x].ty.clone();
        let s = self.c.prog.sigs[n].clone();
        let f = self.id(Key::Plain(n), |u| {
            let params: Vec<Ty> = [has.clone()].into_iter().chain(s.params.iter().cloned()).collect();
            let src = within(&s.src, 1);
            let id = u.new_fn(Sig { params: params.clone(), ret: s.ret.clone(), src: src.clone() });
            let m = params.len();
            let vars = params.into_iter().chain([s.ret.clone()]).map(|ty| Var { ty, name: None, stands: false, line: 0 }).collect();
            let body = vec![(0, Stmt::Decl(m)), (0, Stmt::Set(Place::Var(m), Exp::Via(0, (1..m).collect()))), (0, Stmt::Ret(m))];
            u.made.push((id, Fn { params: (0..m).collect(), ret: s.ret.clone(), src, body, vars, around: 1 }));
            id
        });
        let (t, y) = self.around(vec![x]);
        self.tmp(to, Exp::Fn(true, n, f, t, y))
    }
    /// All that a closure has: pairs, with `Unit` behind.
    fn around(&mut self, xs: Vec<X>) -> (Ty, X) {
        let last = self.unit();
        let x = self.together(xs.into_iter().chain([last]).collect());
        (self.vars[x].ty.clone(), x)
    }
    /// Each variable from outside is lent: to be changed, if the closure does that. What is lent already is lent on.
    fn closure(&mut self, n: usize, t: &T) -> X {
        let Ty::Fn(k, sig) = self.ty(t) else { unreachable!() };
        let c = &self.f.clos[n];
        let mut vs: Vec<V> = vec![];
        c.caught.iter().for_each(|v| if !vs.contains(&v.0) { vs.push(v.0) });
        let uses = self.who.of(&c.body);
        let (mut xs, mut inner, mut at) = (vec![], vec![], HashMap::new());
        for v in vs {
            let Some(p) = self.at.get(&v).cloned() else { continue };
            let u = self.pty(&p);
            let changed = uses.changed.contains(&v);
            let (x, stands) = match &u {
                Ty::Ref(m, _) | Ty::Slice(m, _) if let Some(o) = self.off.get(&v).copied() => {
                    // A name that walks over elements: the one where it is now.
                    let m = changed && *m;
                    let b = if let Ty::Ref(_, t) = &u && let Ty::Arr(n, _) = **t { Base::Arr(Place::Deref(Box::new(p)), n) } else { Base::Slice(p) };
                    let (Base::Arr(q, _) | Base::Slice(q)) = &b else { unreachable!() };
                    let t = self.inner(q);
                    let q = self.element((b, Some(o)), None, t);
                    (self.tmp(Ty::Ref(m, Rc::new(self.pty(&q))), Exp::Lend(m, q)), false)
                }
                Ty::Fn(..) if !uses.set.contains(&v) => (self.tmp(u.clone(), Exp::Get(p)), false),
                Ty::Ref(m, _) | Ty::Slice(m, _) if !uses.set.contains(&v) && !(*m && (uses.given.contains(&v) || uses.lent.contains(&v))) => (self.reborrow(p, changed && *m), false),
                _ => (self.tmp(Ty::Ref(changed, Rc::new(u.clone())), Exp::Lend(changed, p)), true),
            };
            let name = self.f.vars[v].name.trim_end_matches("$p").to_string();
            at.insert(v, if stands { Place::Deref(Box::new(Place::Var(inner.len()))) } else { Place::Var(inner.len()) });
            inner.push(Var { ty: self.vars[x].ty.clone(), name: Some(name), stands, line: self.f.vars[v].line });
            xs.push(x)
        }
        let m = inner.len();
        let s = self.c.prog.sigs[sig].clone();
        let src = within(&s.src, m);
        let params = inner.iter().map(|x| x.ty.clone()).chain(s.params.iter().cloned()).collect();
        let f = self.id(Key::Closure(self.me, n), |u| {
            let id = u.new_fn(Sig { params, ret: s.ret.clone(), src: src.clone() });
            let mut v = Unfold { vars: inner, at, off: HashMap::new(), held: None, counts: false, quiet: false, alias: HashMap::new(), halves: HashMap::new(), uses, ret: s.ret.clone(), out: vec![], after: vec![], made: vec![], named: HashSet::new(), f: u.f, c: &mut *u.c, me: u.me, who: u.who, later: u.later, idle: u.idle, flags: u.flags, line: u.line, brk: u.brk };
            let mut ps: Vec<X> = (0..m).collect();
            for (p, t) in u.f.clos[n].params.iter().zip(&s.params) {
                let x = v.var(t.clone(), Some(*p));
                v.named.insert(x);
                v.at.insert(*p, Place::Var(x));
                ps.push(x)
            }
            v.body(&u.f.clos[n].body, n + 1);
            let f = Fn { params: ps, ret: s.ret.clone(), src, body: v.out, vars: v.vars, around: m };
            let more = v.made;
            u.made.push((id, f));
            u.made.extend(more);
            id
        });
        let (t, x) = self.around(xs);
        self.tmp(Ty::Fn(k, sig), Exp::Fn(k, sig, f, t, x))
    }

    // ---- Statements ----

    /// The body of the function, or of a closure in it. Names of a pattern that are used behind their block are there from
    /// the beginning: nobody uses one before it gets a value, as another variable says whether it has.
    fn body(&mut self, l: &'a [TS], level: usize) {
        let mut vs: Vec<V> = self.later.iter().copied().filter(|v| self.f.vars[*v].level == level).collect();
        vs.sort();
        for v in vs {
            let t = self.vty(v);
            let x = self.decl(v, t.clone());
            if !t.owns() {
                let y = self.unknown(t);
                self.push(Stmt::Set(Place::Var(x), Exp::Get(Place::Var(y))));
                self.wrap(self.out.len() - 3, false, |u, x| u.named.contains(&x))
            }
        }
        self.list(l)
    }
    fn list(&mut self, l: &'a [TS]) {
        let left = self.list_to(l, None);
        self.ends(&left, None)
    }
    /// The same when `value` is worked out behind it: gives the variables that end after that.
    fn list_to(&mut self, l: &'a [TS], value: Option<&'a TE>) -> Vec<V> {
        let (mut n, mut ended) = (0, vec![]);
        while n < l.len() {
            let from = self.out.len();
            let s = &l[n];
            n += 1;
            if let TS::While(..) | TS::Loop(..) | TS::Steps(..) | TS::For(..) | TS::Each(..) = s {
                // What is cleaned up only if it ends by itself.
                let mut exit = vec![];
                while let Some(TS::If(TE { k: TEK::Local(f), .. }, _, d)) = l.get(n) && self.flags.contains(f) {
                    exit.push(&d[..]);
                    n += 1
                }
                self.turns(s, &exit)
            } else {
                self.stmt(s, None)
            }
            if let TS::End(vs) = s {
                ended.extend(vs.iter().copied())
            } else {
                self.wrap(from, false, |u, x| u.named.contains(&x))
            }
            // The tree may still name one behind its end: it ends behind that.
            if !ended.is_empty() {
                let mut found = Look { f: self.f, all: HashMap::new(), here: HashMap::new() };
                found.list(&l[n..]);
                value.into_iter().for_each(|e| found.ex(e));
                let (later, now): (Vec<V>, Vec<V>) = ended.into_iter().partition(|v| found.all.contains_key(v));
                self.ends(&now, None);
                ended = later
            }
        }
        ended
    }
    /// These variables of the tree end, but what was worked out with them (`but`) stays.
    fn ends(&mut self, vs: &[V], but: Option<X>) {
        let xs: Vec<X> = vs.iter().filter_map(|v| if let Some(Place::Var(x)) = self.at.get(v) { Some(*x) } else { None }).collect();
        if let Some(from) = self.out.iter().position(|s| matches!(s.1, Stmt::Decl(x) if xs.contains(&x))) {
            self.wrap(from, true, |u, x| Some(x) == but || u.named.contains(&x) && !xs.contains(&x))
        }
    }
    /// With a goal, this is the last of the statements that find it out.
    fn stmt(&mut self, s: &'a TS, g: Option<&Goal<'a>>) {
        match s {
            // `list_to` has the ends.
            TS::Point(_) | TS::Fail | TS::End(_) => (),
            TS::Never => self.push(Stmt::Stop),
            TS::Decl(v) => {
                self.line = self.f.vars[*v].line;
                let t = self.vty(*v);
                let x = self.decl(*v, t.clone());
                if (arrays(&t) || self.f.vars[*v].name == HELD) && t.starts() {
                    self.push(Stmt::Set(Place::Var(x), Exp::Start(t)))
                }
            }
            TS::Init(l, e) => self.init(l, e),
            TS::Set(l, e) => self.set(l, e),
            TS::Update(l, e) => {
                let (TEK::Bin(_, _, r), None) = (&e.k, self.count(l)) else { return self.set(l, e) };
                // The place is found once.
                let p = self.place(l, true);
                let (Ty::Int(s, n), T::Ptr(_) | T::U8 | T::I8 | T::U16 | T::I16 | T::U32 | T::I32 | T::Usize) = (self.pty(&p), self.f.res(&l.ty)) else { return self.set(l, e) };
                let x = self.tmp(Ty::Int(s, n), Exp::Get(p.clone()));
                let y = self.val(r, None, false);
                let y = self.int(y, s, n);
                let z = self.tmp(Ty::Int(s, n), Exp::Op(s, n, Op::Add, x, y));
                self.push(Stmt::Set(p, Exp::Get(Place::Var(z))))
            }
            TS::Expr(e) if e.line == 0 => {
                // What cleans up a variable where that ends.
                let (from, line) = (self.out.len(), self.line);
                self.val(e, None, false);
                self.out[from..].iter_mut().for_each(|s| s.0 = 0);
                self.line = line
            }
            TS::Expr(e) => _ = self.val(e, None, false),
            TS::Return(e) => {
                let t = self.ret.clone();
                let x = match e {
                    Some(e) => self.val(e, Some(&t), false),
                    None => self.unit(),
                };
                self.push(Stmt::Ret(x))
            }
            TS::If(c, a, b) => self.cond(c, a, b, g),
            TS::Match(e, arms, o, full) => {
                let x = self.val(e, None, false);
                let w = self.keys(x, arms, o, *full, g);
                self.out.extend(w)
            }
            TS::MatchE(e, arms, o, full) => self.match_e(e, arms, o, *full, g),
            TS::Take(e, names) => self.take(e, names),
            TS::Break => self.push(Stmt::Brk),
            TS::Continue => {
                self.behind_turn();
                self.push(Stmt::Cont)
            }
            TS::While(..) | TS::Loop(..) | TS::Steps(..) | TS::For(..) | TS::Each(..) => self.turns(s, &[]),
        }
    }
    fn init(&mut self, l: &'a TE, e: &'a TE) {
        match &l.k {
            TEK::Local(v) => {
                let (x, t) = (&self.f.vars[*v], self.f.res(&l.ty));
                // The place of a new node, before there is something in it.
                if let (T::Ref(_), TEK::Cast(a)) = (&t, &e.k) && let T::Ptr(_) = self.f.res(&a.ty) {
                    self.val(a, None, false);
                    let t = self.ty(&t);
                    self.decl(*v, t);
                    return;
                }
                if let T::Ptr(_) = t && (x.kind != Kind::Named || !matches!(self.f.res(&x.ty), T::Ptr(_))) {
                    let m = self.uses.leads.contains(v);
                    let (b, off) = self.base(e, m);
                    if let (Base::One(p), true) = (&b, self.quiet) {
                        self.alias.insert(*v, p.clone());
                        return;
                    }
                    if let Base::Arr(..) | Base::List(_) | Base::Slice(_) = b {
                        let n = match off {
                            Some(n) => n,
                            None => self.lit(SIZE, 0),
                        };
                        let o = self.var(SIZE, None);
                        self.named.insert(o);
                        self.push(Stmt::Decl(o));
                        self.push(Stmt::Set(Place::Var(o), Exp::Get(Place::Var(n))));
                        self.off.insert(*v, o);
                    }
                    let y = self.pointer(b, m);
                    let x = self.decl(*v, self.vars[y].ty.clone());
                    return self.push(Stmt::Set(Place::Var(x), Exp::Get(Place::Var(y))));
                }
                let made = x.kind != Kind::Named;
                if let (T::Slice(..), true, true) = (&t, made && self.quiet, e.place()) {
                    // The compiler's own name for a slice whose length it needs, too.
                    let p = self.place(e, false);
                    self.at.insert(*v, p);
                    return;
                }
                let t = self.vty(*v);
                let y = self.val(e, Some(&t), made);
                // It may be there already, for who uses it later.
                let x = self.decl(*v, t);
                self.push(Stmt::Set(Place::Var(x), Exp::Get(Place::Var(y))))
            }
            TEK::Deref(r) if let T::Ref(t) = self.f.res(&r.ty) => {
                let TEK::Make(j, args) = &e.k else { unreachable!("a node is made on the spot") };
                let n = self.node(&t);
                let (common, holds) = (self.c.prog.nodes[n].common.clone(), self.c.prog.nodes[n].variants.get(j.unwrap_or(0)).cloned().unwrap_or(Ty::Unit));
                let (a, b) = args.split_at(self.commons(&t));
                let x = self.pack(a, &common);
                let y = self.pack(b, &holds);
                let z = self.together(vec![x, y]);
                let p = self.place(r, true);
                self.line = if l.line > 0 { l.line } else { self.line };
                self.push(Stmt::Set(p, Exp::New(n, j.unwrap_or(0), z)))
            }
            _ => self.set(l, e),
        }
    }
    /// What a pointer of the compiler is that leads there.
    fn pointer(&mut self, b: Base, m: bool) -> X {
        match b {
            Base::One(p) | Base::Arr(p, _) => self.tmp(Ty::Ref(m, Rc::new(self.pty(&p))), Exp::Lend(m, p)),
            Base::List(ref p) | Base::Slice(ref p) => {
                let t = self.inner(p);
                self.cut((b, None), None, m, t)
            }
            Base::Raw => self.tmp(SIZE, Exp::Ask(SIZE)),
        }
    }
    fn set(&mut self, l: &'a TE, e: &'a TE) {
        if let Some(list) = self.count(l) {
            self.val(e, None, false);
            let p = self.place(list, true);
            let t = self.inner(&p);
            self.tmp(t, Exp::Last(p));
            return;
        }
        let t = self.ety(l);
        if let (TEK::Local(v), T::Ptr(_), Ty::Slice(..) | Ty::Ref(..)) = (&l.k, self.f.res(&l.ty), &t) {
            // A name of the compiler for another place now.
            let (Ty::Slice(m, _) | Ty::Ref(m, _)) = t else { unreachable!() };
            let (b, off) = self.base(e, m);
            let p = self.at[v].clone();
            if let (Some(o), Some(n)) = (self.off.get(v).copied(), off) {
                self.push(Stmt::Set(Place::Var(o), Exp::Get(Place::Var(n))))
            }
            // Another one of the same: it still has to be there.
            if matches!(&b, Base::Slice(q) if *q == p) || matches!(&b, Base::Arr(Place::Deref(q), _) if **q == p) {
                let t = self.pty(&p);
                if t.copy() {
                    self.tmp(t, Exp::Get(p));
                } else if !lends(&self.out, &p) {
                    // Nobody may have looked at an element in this turn. Who lent one does so again in the next turn.
                    self.reborrow(p, true);
                }
                return;
            }
            let y = self.pointer(b, m);
            return self.push(Stmt::Set(p, Exp::Get(Place::Var(y))));
        }
        let (x, p) = self.value_for(e, &t, l);
        self.line = if l.line > 0 { l.line } else { self.line };
        if let Place::Var(v) = p {
            self.halves.remove(&v);
        }
        self.push(Stmt::Set(p, Exp::Get(Place::Var(x))))
    }
    /// A value and the place where it goes. What has an owner, or waits in a variable of the compiler, stays there until
    /// the place is found: it is dropped from there if a `?` leaves before.
    fn value_for(&mut self, e: &'a TE, t: &Ty, l: &'a TE) -> (X, Place) {
        if matches!(e.k, TEK::Local(v) if self.f.vars[v].kind != Kind::Named || self.f.vars[v].name.starts_with('.') || t.owns()) {
            let p = self.place(l, true);
            return (self.val(e, Some(t), false), p);
        }
        let x = self.val(e, Some(t), false);
        (x, self.place(l, true))
    }
    fn cond(&mut self, c: &'a TE, yes: &'a [TS], no: &'a [TS], g: Option<&Goal<'a>>) {
        if let (Some(more), None) = (conditions(c), g) {
            return self.named_cond(more, yes, no, vec![]);
        }
        let x = self.val(c, None, false);
        let a = self.block(|u| u.way(yes, g));
        let b = self.block(|u| u.way(no, g));
        self.push(Stmt::Ite(x, a, b))
    }
    /// A condition that gives names: each part of it is found out inside of the one before.
    fn named_cond(&mut self, more: Vec<&'a TE>, yes: &'a [TS], no: &'a [TS], exit: Vec<&'a [TS]>) {
        let small = no.iter().all(|s| matches!(s, TS::Break | TS::Continue | TS::Return(None) | TS::Point(_) | TS::End(_)));
        let each = small || !leaves(yes) && (jumps(yes) || jumps(no));
        let mut g = Goal { t: V::MAX, more, yes, no, exit, each, turn: false };
        if each || leaves(yes) {
            self.holds(&g);
            if !each {
                self.list(no)
            }
            return;
        }
        g.turn = true;
        let b = self.block(|u| {
            u.holds(&g);
            u.list(no);
            u.push(Stmt::Brk)
        });
        self.push(Stmt::Loop(b))
    }
    fn holds(&mut self, g: &Goal<'a>) {
        let Some((c, rest)) = g.more.split_first() else {
            self.list(g.yes);
            if g.turn {
                self.push(Stmt::Brk)
            }
            return;
        };
        if let Some((t, l)) = goal(c) {
            return self.nest(l, &Goal { t, more: rest.to_vec(), exit: g.exit.clone(), ..*g });
        }
        if let Some((v, e)) = there(c) {
            let p = self.place(e, false);
            let j = self.f.cx.niche(&self.f.res(&e.ty)).expect("one that is never 0");
            let y = self.var(self.pty(&p).variant(j).cloned().unwrap(), None);
            let yes = self.block(|u| {
                let t = u.vty(v);
                let z = u.fit(y, Some(&t));
                let x = u.decl(v, t);
                u.push(Stmt::Set(Place::Var(x), Exp::Get(Place::Var(z))));
                u.holds(&Goal { more: rest.to_vec(), exit: g.exit.clone(), ..*g })
            });
            let no = self.block(|u| u.fails(g));
            return self.push(Stmt::Case(p, j, None, y, yes, no));
        }
        let x = self.val(c, None, false);
        let yes = self.block(|u| u.holds(&Goal { more: rest.to_vec(), exit: g.exit.clone(), ..*g }));
        let no = self.block(|u| u.fails(g));
        self.push(Stmt::Ite(x, yes, no))
    }
    fn fails(&mut self, g: &Goal<'a>) {
        if g.each {
            g.exit.iter().for_each(|b| self.list(b));
            self.list(g.no)
        }
    }
    fn way(&mut self, b: &'a [TS], g: Option<&Goal<'a>>) {
        match g {
            Some(g) => self.nest(b, g),
            None => self.list(b),
        }
    }
    /// The statements that find out whether a condition holds.
    fn nest(&mut self, l: &'a [TS], g: &Goal<'a>) {
        for (n, s) in l.iter().enumerate() {
            match s {
                TS::Set(l, e) if matches!((&l.k, &e.k), (TEK::Local(v), TEK::Int(1)) if *v == g.t) => {
                    return self.holds(g);
                }
                TS::Fail => break,
                TS::If(..) | TS::MatchE(..) if l[n + 1..].iter().all(|s| matches!(s, TS::Point(_) | TS::End(_) | TS::Fail)) => {
                    let from = self.out.len();
                    self.stmt(s, Some(g));
                    return self.wrap(from, false, |u, x| u.named.contains(&x));
                }
                s => self.list(std::slice::from_ref(s)),
            }
        }
        self.fails(g)
    }
    /// The ways of a `match` of numbers.
    fn keys(&mut self, x: X, arms: &'a [(Vec<i64>, Vec<TS>)], o: &'a [TS], full: bool, g: Option<&Goal<'a>>) -> Block {
        let Some(((keys, b), rest)) = arms.split_first() else {
            return self.block(|u| if full { u.push(Stmt::Stop) } else { u.way(o, g) });
        };
        self.block(|u| {
            let t = u.vars[x].ty.clone();
            let is = |u: &mut Self, k: i64| {
                let y = u.lit(t.clone(), k);
                let (s, n) = if let Ty::Int(s, n) = t { (s, n) } else { (false, 1) };
                u.tmp(Ty::Bool, Exp::Op(s, n, Op::Eq, x, y))
            };
            let c = u.any(keys, is);
            let yes = u.block(|u| u.way(b, g));
            let no = u.keys(x, rest, o, full, g);
            u.push(Stmt::Ite(c, yes, no))
        })
    }
    /// Whether one of these holds.
    fn any(&mut self, keys: &[i64], is: impl std::ops::Fn(&mut Self, i64) -> X) -> X {
        let c = is(self, keys[0]);
        for k in &keys[1..] {
            let yes = vec![];
            let no = self.block(|u| {
                let d = is(u, *k);
                u.push(Stmt::Set(Place::Var(c), Exp::Get(Place::Var(d))))
            });
            self.push(Stmt::Ite(c, yes, no))
        }
        c
    }
    fn match_e(&mut self, e: &'a TE, arms: &'a [Arm], o: &'a [TS], full: bool, g: Option<&Goal<'a>>) {
        let t = self.f.res(&e.ty);
        let node = self.is_node(&t);
        let w = arms.iter().flat_map(|a| &a.1).any(|n| self.f.vars[n.0].lent == Lend::Write);
        let mut p = if node { self.shared(e) } else { self.place(e, w) };
        if !node && self.pty(&p).owns() && arms.iter().flat_map(|a| &a.1).any(|n| self.f.vars[n.0].lent == Lend::No && self.vty(n.0).owns()) {
            p = self.open(p)
        }
        let T::Enum(id, _) = &t else { unreachable!("the variants of {t:?}") };
        // Where each variant has each of its values: a way of more than one has its names by that.
        let at: Vec<Vec<u32>> = (0..self.f.cx.enums[*id].variants.len()).map(|j| self.f.cx.layout(&t, Some(j), e.line).map_or(vec![], |l| l.0)).collect();
        // Who takes what one variant holds has all of it: then there is nothing in the others, and that is the end of them
        // too. In a variable of the source that is said where it ends on each way, in a `match` of its own for that; if
        // nobody comes back who took it, it goes on.
        let takers: Vec<&Arm> = arms.iter().filter(|a| a.1.iter().any(|n| self.f.vars[n.0].lent == Lend::No && self.vty(n.0).owns())).collect();
        let ends = !full && o.iter().all(|s| matches!(s, TS::Point(_))) && !takers.iter().all(|a| leaves(&a.2));
        let over = !node && !takers.is_empty() && matches!(&p, Place::Var(x) if !self.named.contains(x) || ends);
        self.line = if e.line > 0 { e.line } else { self.line };
        let b = self.arms(&p, node, &at, arms, o, full, g, over);
        self.out.extend(b)
    }
    #[allow(clippy::too_many_arguments)]
    fn arms(&mut self, p: &Place, node: bool, at: &[Vec<u32>], arms: &'a [Arm], o: &'a [TS], full: bool, g: Option<&Goal<'a>>, over: bool) -> Block {
        let holds = |u: &Self, j: usize| {
            let t = u.pty(p);
            if let (Ty::Node(n), true) = (&t, node) { u.c.prog.nodes[*n].variants[j].clone() } else { t.variant(j).cloned().unwrap_or(Ty::Unit) }
        };
        let line = self.line;
        let Some(((tags, names, b), rest)) = arms.split_first() else {
            return self.block(|u| if full { u.push(Stmt::Stop) } else { u.way(o, g) });
        };
        // The core has no copy of a part of what has an owner in it, but for that no number matters.
        let numbers = || !at_home(p) && tags.iter().any(|t| !holds(self, *t as usize).copy()) && names.iter().all(|n| {
            let x = &self.f.vars[n.0];
            x.lent == Lend::No && (self.f.res(&x.ty).int() || self.f.res(&x.ty) == T::Bool)
        });
        if !node && !over && (names.is_empty() || numbers()) {
            return self.block(|u| {
                let c = u.any(&tags.iter().map(|t| *t as usize as i64).collect::<Vec<_>>(), |u, j| u.tmp(Ty::Bool, Exp::Is(p.clone(), j as usize)));
                let yes = u.block(|u| {
                    for (v, _) in names {
                        let t = u.vty(*v);
                        if !(u.later.contains(v) && u.at.contains_key(v)) {
                            u.decl(*v, t.clone());
                        }
                        let (x, y) = (u.at[v].clone(), u.unknown(t));
                        u.push(Stmt::Set(x, Exp::Get(Place::Var(y))))
                    }
                    u.way(b, g)
                });
                let no = u.arms(p, node, at, rest, o, full, g, over);
                u.push(Stmt::Ite(c, yes, no))
            });
        }
        let mut no = if over && rest.is_empty() && !full {
            // Nobody has to clean up the others.
            self.block(|u| {
                let others: Vec<usize> = (0..at.len()).filter(|j| !holds(u, *j).owns()).collect();
                let b = others.into_iter().rev().fold(vec![(u.line, Stmt::Stop)], |no, j| {
                    let y = u.var(holds(u, j), None);
                    vec![(u.line, Stmt::Case(p.clone(), j, None, y, vec![], no))]
                });
                u.out.extend(b);
                u.way(o, g)
            })
        } else {
            self.arms(p, node, at, rest, o, full, g, over)
        };
        for j in tags.iter().rev().map(|t| *t as usize) {
            let t = holds(self, j);
            let first = tags[0] as usize;
            let names = names.iter().map(|(v, n)| (*v, if j == first { *n } else { at[j].iter().position(|x| *x == at[first][*n]).unwrap_or(*n) })).collect::<Vec<_>>();
            self.line = line;
            no = self.block(|u| u.arm(p, node, j, t, at[j].len(), &names, b, no, g, over))
        }
        no
    }
    #[allow(clippy::too_many_arguments)]
    fn arm(&mut self, p: &Place, node: bool, j: usize, t: Ty, all: usize, names: &[(V, usize)], b: &'a [TS], no: Block, g: Option<&Goal<'a>>, over: bool) {
        let line = self.line;
        // A node has the fields of all its variants first.
        let common = if let (Ty::Node(n), true) = (self.pty(p), node) { self.common_of(n) } else { 0 };
        let of = all - common;
        let lent = names.iter().any(|n| self.f.vars[n.0].lent != Lend::No);
        let moves = names.iter().any(|n| self.f.vars[n.0].lent == Lend::No && !self.vty(n.0).copy());
        // Without a reference, what it holds would be taken out.
        let how = (lent || !t.copy() && !moves || !moves && !over && self.pty(p).owns() && matches!(p, Place::Var(_))).then(|| names.iter().any(|n| self.f.vars[n.0].lent == Lend::Write));
        let y = self.var(if let Some(m) = how { Ty::Ref(m, Rc::new(t.clone())) } else { t.clone() }, None);
        let yes = self.block(|u| {
            let from = if how.is_some() { Place::Deref(Box::new(Place::Var(y))) } else { Place::Var(y) };
            u.names(from, how.is_none() && moves, of, names, common);
            u.way(b, g)
        });
        self.line = line;
        self.push(if node { Stmt::Look(p.clone(), j, how, y, yes, no) } else { Stmt::Case(p.clone(), j, how, y, yes, no) })
    }
    fn common_of(&self, n: usize) -> usize {
        self.c.ids.iter().find_map(|(k, i)| if let (Key::Node(true, e), true) = (k, *i == n) { Some(self.f.cx.enums[*e].common.len()) } else { None }).unwrap_or(0)
    }
    /// The names for parts of what is there: `of` values. `apart`: it is given away, each part to a variable.
    fn names(&mut self, from: Place, apart: bool, of: usize, names: &[(V, usize)], common: usize) {
        let mut xs = vec![];
        if let (Place::Var(y), true) = (&from, apart) {
            let mut y = *y;
            for _ in 1..of {
                let Ty::Pair(a, b) = self.vars[y].ty.clone() else { unreachable!() };
                let (a, b) = (self.var((*a).clone(), None), self.var((*b).clone(), None));
                self.push(Stmt::Split(y, a, b));
                xs.push(a);
                y = b
            }
            xs.push(y)
        }
        for (v, i) in names {
            let t = self.vty(*v);
            // What nobody uses may be gone already. It is read, though.
            if self.idle.contains(v) && !t.owns() && (apart || self.f.vars[*v].lent == Lend::No) {
                if !apart {
                    let (t, p) = (Ty::Ref(false, Rc::new(t)), fld(from.clone(), *i - common, of));
                    self.tmp(t, Exp::Lend(false, p));
                }
                continue;
            }
            let e = if apart {
                Exp::Get(Place::Var(xs[*i - common]))
            } else {
                let p = fld(from.clone(), *i - common, of);
                match (self.f.vars[*v].lent, &t) {
                    (Lend::No, _) => Exp::Get(p),
                    (_, Ty::Ref(m, _)) => Exp::Lend(*m, p),
                    (l, _) => Exp::Lend(l == Lend::Write, p),
                }
            };
            if !(self.later.contains(v) && self.at.contains_key(v)) {
                self.decl(*v, t);
            }
            let x = self.at[v].clone();
            self.push(Stmt::Set(x, e))
        }
    }
    fn take(&mut self, e: &'a TE, names: &'a [(V, usize)]) {
        self.line = if e.line > 0 { e.line } else { self.line };
        let T::Struct(i, _) = self.f.res(&e.ty) else { unreachable!() };
        let of = self.f.cx.structs[i].fields.len();
        let moves = names.iter().any(|n| self.f.vars[n.0].lent == Lend::No && !self.vty(n.0).copy());
        let own = matches!(self.ty(&e.ty), Ty::Own(..));
        if let (TEK::Local(v), false) = (&e.k, own || names.iter().any(|n| self.f.vars[n.0].lent != Lend::No)) && let Some(Place::Var(x)) = self.at.get(v).cloned() {
            return self.names(Place::Var(x), true, of, names, 0);
        }
        if !moves && e.place() && !own {
            let w = names.iter().any(|n| self.f.vars[n.0].lent == Lend::Write);
            let p = self.place(e, w);
            return self.names(p, false, of, names, 0);
        }
        let mut x = self.val(e, None, false);
        if let Ty::Own(n, t) = self.vars[x].ty.clone() {
            x = self.tmp((*t).clone(), Exp::Apart(n, x))
        }
        self.names(Place::Var(x), moves, of, names, 0)
    }

    // ---- Loops ----

    /// What stands between a turn and the next one.
    fn behind_turn(&mut self) {
        let Some(Some((step, c))) = self.after.last().copied() else { return };
        self.after.push(None);
        self.list(step);
        self.after.pop();
        if let Some(c) = c {
            let x = self.val(c, None, false);
            self.push(Stmt::Ite(x, vec![], vec![(0, Stmt::Brk)]))
        }
    }
    /// The loop ends by itself.
    fn exit(&mut self, exit: &[&'a [TS]]) -> Block {
        self.block(|u| {
            exit.iter().for_each(|b| u.list(b));
            u.push(Stmt::Brk)
        })
    }
    fn turns(&mut self, s: &'a TS, exit: &[&'a [TS]]) {
        if let TS::Each(v, _, over, _, b) = s && self.f.vars[*v].name == ".d" {
            // The elements of an array that ends: it goes as a whole, as nobody can take them out one by one.
            let (from, line) = (self.out.len(), self.line);
            let t = self.ety(over);
            let x = self.val(over, None, false);
            let f = self.id(Key::Ends(t.clone()), |u| u.new_fn(Sig { params: vec![t], ret: Ty::Unit, src: vec![] }));
            self.tmp(Ty::Unit, Exp::Call(f, vec![x]));
            if matches!(b.first(), Some(TS::Expr(e)) if e.line == 0) {
                self.out[from..].iter_mut().for_each(|s| s.0 = 0);
                self.line = line
            }
            return;
        }
        match s {
            TS::While(c, b) => {
                self.after.push(None);
                let b = self.block(|u| {
                    if let Some(more) = conditions(c) {
                        return u.named_cond(more, b, u.brk, exit.to_vec());
                    }
                    let x = u.val(c, None, false);
                    let yes = u.block(|u| u.list(b));
                    let no = u.exit(exit);
                    u.push(Stmt::Ite(x, yes, no))
                });
                self.after.pop();
                self.push(Stmt::Loop(b))
            }
            TS::Loop(b, _) => {
                self.after.push(None);
                let b = self.block(|u| u.list(b));
                self.after.pop();
                self.push(Stmt::Loop(b))
            }
            // No turn at all.
            TS::Steps(Some(TE { k: TEK::Int(0), .. }), true, ..) => exit.iter().for_each(|b| self.list(b)),
            TS::Steps(c, first, b, step) => {
                // With a condition that is not asked before the first turn it stands behind each turn.
                self.after.push(Some((step, c.as_ref().filter(|_| !first))));
                let b = self.block(|u| {
                    let body = |u: &mut Self| {
                        u.list(b);
                        if !leaves(b) {
                            u.behind_turn()
                        }
                    };
                    match c {
                        Some(c) if *first => {
                            let x = u.val(c, None, false);
                            let yes = u.block(body);
                            let no = u.exit(exit);
                            u.push(Stmt::Ite(x, yes, no))
                        }
                        _ => body(u),
                    }
                });
                self.after.pop();
                self.push(Stmt::Loop(b))
            }
            TS::For(v, lo, hi, b) => {
                let (lo, hi) = (self.val(lo, None, false), self.val(hi, None, false));
                let (i, h) = (self.tmp(WIDE, Exp::Conv(WIDE, lo)), self.tmp(WIDE, Exp::Conv(WIDE, hi)));
                self.after.push(None);
                let b = self.block(|u| {
                    let c = u.tmp(Ty::Bool, Exp::Op(true, 32, Op::Lt, i, h));
                    let yes = u.block(|u| {
                        let t = u.vty(*v);
                        let x = u.decl(*v, t.clone());
                        u.push(Stmt::Set(Place::Var(x), Exp::Conv(t, i)));
                        let one = u.lit(WIDE, 1);
                        u.push(Stmt::Set(Place::Var(i), Exp::Op(true, 32, Op::Add, i, one)));
                        u.list(b)
                    });
                    let no = u.exit(exit);
                    u.push(Stmt::Ite(c, yes, no))
                });
                self.after.pop();
                self.push(Stmt::Loop(b))
            }
            TS::Each(v, x, over, _, b) => {
                let m = matches!(self.f.res(&self.f.vars[*v].ty), T::Lent(_, true)) || self.uses.leads.contains(v);
                // What it goes over is lent for all of the turns.
                let base = match self.f.res(&over.ty) {
                    T::Arr(n, _) => Base::Arr(self.place(over, m), n),
                    T::List(..) => Base::List(self.place(over, m)),
                    _ => Base::Slice(self.place(over, m)),
                };
                let (Base::Arr(p, _) | Base::List(p) | Base::Slice(p)) = &base else { unreachable!() };
                let el = self.inner(p);
                let all = self.cut((base, None), None, m, el.clone());
                let i = self.lit(SIZE, 0);
                self.after.push(None);
                let line = over.line;
                let b = self.block(|u| {
                    let n = u.tmp(SIZE, Exp::Len(Place::Var(all)));
                    let c = u.tmp(Ty::Bool, Exp::Op(false, BITS, Op::Lt, i, n));
                    let yes = u.block(|u| {
                        u.line = if line > 0 { line } else { u.line };
                        let p = u.decl(*v, Ty::Ref(m, Rc::new(el)));
                        u.push(Stmt::Set(Place::Var(p), Exp::Lend(m, Place::At(Box::new(Place::Var(all)), i))));
                        let one = u.lit(SIZE, 1);
                        u.push(Stmt::Set(Place::Var(i), Exp::Op(false, BITS, Op::Add, i, one)));
                        if let Some(x) = x {
                            let t = u.vty(*x);
                            let x = u.decl(*x, t);
                            u.push(Stmt::Set(Place::Var(x), Exp::Get(Place::Deref(Box::new(Place::Var(p))))))
                        }
                        u.list(b)
                    });
                    let no = u.exit(exit);
                    u.push(Stmt::Ite(c, yes, no))
                });
                self.after.pop();
                self.push(Stmt::Loop(b))
            }
            _ => unreachable!("no loop"),
        }
    }
}
type Arm = (Vec<i64>, Vec<(V, usize)>, Vec<TS>);

fn plain(t: &Ty) -> bool {
    match t {
        Ty::Int(..) | Ty::Bool | Ty::Unit | Ty::Node(_) | Ty::Fn(false, _) => true,
        Ty::Pair(a, b) | Ty::Alt(a, b) => plain(a) && plain(b),
        Ty::Arr(_, t) | Ty::List(_, t) | Ty::Own(_, t) => plain(t),
        Ty::Ref(..) | Ty::Slice(..) | Ty::Fn(true, _) | Ty::Rec(_) => false,
    }
}
fn arrays(t: &Ty) -> bool {
    match t {
        Ty::Arr(..) | Ty::List(..) => true,
        Ty::Own(_, t) => arrays(t),
        Ty::Pair(a, b) => arrays(a) || arrays(b),
        _ => false,
    }
}
/// Where a result may look, by the parameters of the function that a closure of `m` variables is.
fn within(src: &[usize], m: usize) -> Vec<usize> {
    src.iter().flat_map(|p| if *p == 0 { 0..m } else { p - 1 + m..p + m }).collect()
}
