//! The small core of ku: types, places, expressions and statements, as the proof has them. This file says what
//! `verify/core/KuCore/Lang.lean` says, in the same order and with the same names; `unfold` makes them from the typed
//! tree, and `judge` has the rules for them.
//!
//! Every value that is on its way has a variable: `f(a + 1, &b)` is three variables and a call.
//!
//! What is different from the proof: a variable is a number of its own instead of how many there were before it, and
//! statements that follow each other are a list (`Block`) instead of `seq`; a variable that is declared in it is there
//! until its end. `dump` writes them as the proof has them.
use std::fmt::Write;
use std::rc::Rc;

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Ty {
    /// Whether it has a sign, and its bits.
    Int(bool, u8),
    Bool,
    /// Nothing: what a function without a result gives.
    Unit,
    /// A struct is pairs of pairs: the first field and the rest.
    Pair(Rc<Ty>, Rc<Ty>),
    Arr(u32, Rc<Ty>),
    List(u32, Rc<Ty>),
    /// An enum: what the first variant holds, or a variant of the rest. Behind the last one is `Unit`.
    Alt(Rc<Ty>, Rc<Ty>),
    /// `&T`, and `&mut T` if the bool is set.
    Ref(bool, Rc<Ty>),
    Slice(bool, Rc<Ty>),
    /// `Shared<T>`, where `T` is this node type.
    Node(usize),
    /// `own struct` of this number, with this in it.
    Own(usize, Rc<Ty>),
    /// What can be called, with this signature: `&fn(..)` if the bool is set, a closure, in which there may be references.
    Fn(bool, usize),
    /// Where a reference or a slice leads if what lies there has such references in it again: `Prog::recs` has the type.
    /// The proof has no such types.
    Rec(usize),
}
/// How wide a `usize` is.
pub(crate) const BITS: u8 = 16;
pub(crate) const SIZE: Ty = Ty::Int(false, BITS);
/// A variable.
pub(crate) type X = usize;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Op { Add, Sub, Mul, Div, Mod, And, Or, Xor, Shl, Shr, Eq, Ne, Lt, Le, Gt, Ge }

#[derive(Clone, PartialEq, Debug)]
pub(crate) enum Place {
    Var(X),
    Glob(usize),
    /// The first of a pair, or the rest.
    Fld(Box<Place>, bool),
    /// Element `x` of an array of so many.
    Idx(Box<Place>, u32, X),
    /// Element `x` of a list.
    Ent(Box<Place>, X),
    /// What the reference in this place leads to.
    Deref(Box<Place>),
    /// Element `x` of the slice in this place.
    At(Box<Place>, X),
    /// Of the node that the `Shared` in this place leads to: the fields that all its variants have.
    Com(Box<Place>),
}
/// What gives a value.
#[derive(Clone, PartialEq, Debug)]
pub(crate) enum Exp {
    Lit(Ty, i64),
    Unit,
    /// A number from outside: nobody knows which.
    Ask(Ty),
    /// What a variable without a first value starts with.
    Start(Ty),
    Op(bool, u8, Op, X, X),
    Conv(Ty, X),
    /// Copies, or moves what cannot be copied.
    Get(Place),
    /// `replace(&mut p, x)`.
    Swap(Place, X),
    Lend(bool, Place),
    /// A part of an array of so many, from a variable to another one.
    CutA(bool, Place, u32, X, X),
    /// A part of the slice in this place.
    CutS(bool, Place, X, X),
    /// A part of the list in this place.
    CutL(bool, Place, X, X),
    /// Of a slice.
    Len(Place),
    /// Of a list.
    Count(Place),
    Push(Place, X),
    /// Takes the last element of a list out.
    Last(Place),
    Mk(X, X),
    /// This variant of the enum, which holds `x`.
    Inj(Ty, usize, X),
    Call(usize, Vec<X>),
    /// A node: type, variant, and what it holds.
    New(usize, usize, X),
    /// Do two `Shared` lead to the same node?
    Same(X, X),
    Is(Place, usize),
    Own(usize, X),
    /// Takes an `own struct` apart: gives what it held.
    Apart(usize, X),
    /// This function, which gets the parts of what is in `x` first each time; the type is that of `x`.
    Fn(bool, usize, usize, Ty, X),
    /// Calls what is in the variable.
    Via(X, Vec<X>),
}
#[derive(Clone, PartialEq, Debug)]
pub(crate) enum Stmt {
    /// A new variable, without a value yet, until the end of the block.
    Decl(X),
    Set(Place, Exp),
    Ite(X, Block, Block),
    /// Is the enum in this place variant `j`? Then a new variable has what it holds for the first block: the value, or
    /// `&` or `&mut` to where it is.
    Case(Place, usize, Option<bool>, X, Block, Block),
    /// The same for a node, and the fields of its variant.
    Look(Place, usize, Option<bool>, X, Block, Block),
    /// The pair in the first variable is taken apart into two new ones, until the end of the block.
    Split(X, X, X),
    Block(Block),
    Loop(Block),
    Brk,
    Cont,
    Ret(X),
    /// `panic`
    Stop,
}
/// A statement and its line in the source; 0 for the call that cleans up a variable where that ends.
pub(crate) type Block = Vec<(u32, Stmt)>;

/// What is written of a variable in the source.
#[derive(Clone, Debug)]
pub(crate) struct Var {
    pub ty: Ty,
    /// Nothing for a value on its way.
    pub name: Option<String>,
    /// The name stands for what the reference in it leads to: a variable from outside of a closure.
    pub stands: bool,
    /// Where it was declared.
    pub line: u32,
}
#[derive(Clone, Debug)]
pub(crate) struct Fn {
    pub params: Vec<X>,
    pub ret: Ty,
    /// `from`: the parameters that the result may look at.
    pub src: Vec<usize>,
    pub body: Block,
    pub vars: Vec<Var>,
    /// Of a closure: how many of its parameters are variables from outside of it.
    pub around: usize,
}
/// What is known of a function by who calls it, or calls it by a value. Then `0` in `src` is what it has from the one
/// who made it, and `i + 1` parameter `i`.
#[derive(Clone, PartialEq, Debug)]
pub(crate) struct Sig {
    pub params: Vec<Ty>,
    pub ret: Ty,
    pub src: Vec<usize>,
}
/// A type made of nodes: the fields that all of them have, and those of each variant.
#[derive(Clone, Debug)]
pub(crate) struct Node {
    pub common: Ty,
    pub variants: Vec<Ty>,
}
#[derive(Default, Debug)]
pub(crate) struct Prog {
    /// The type, and whether it may change.
    pub globs: Vec<(Ty, bool)>,
    pub fns: Vec<Sig>,
    pub nodes: Vec<Node>,
    pub sigs: Vec<Sig>,
    /// What `Ty::Rec` stands for.
    pub recs: Vec<Ty>,
    /// What the functions do, as far as that is known.
    pub bodies: Vec<Option<Fn>>,
    pub main: Option<usize>,
}

impl Prog {
    pub fn keep(&mut self, n: usize, f: Fn) {
        let l = self.fns.len().max(n + 1);
        self.bodies.resize_with(l, || None);
        self.bodies[n] = Some(f)
    }
    /// What lies where a reference to this leads.
    pub fn open<'a>(&'a self, t: &'a Ty) -> &'a Ty {
        if let Ty::Rec(n) = t { &self.recs[*n] } else { t }
    }
    pub fn same(&self, a: &Ty, b: &Ty) -> bool {
        a == b || !self.recs.is_empty() && self.same_if(a, b, &mut vec![])
    }
    /// If these are the same, so are those.
    fn same_if(&self, a: &Ty, b: &Ty, seen: &mut Vec<(usize, usize)>) -> bool {
        match (a, b) {
            (Ty::Rec(n), Ty::Rec(m)) => {
                n == m || seen.contains(&(*n, *m)) || {
                    seen.push((*n, *m));
                    self.same_if(&self.recs[*n], &self.recs[*m], seen)
                }
            }
            (Ty::Rec(_), _) | (_, Ty::Rec(_)) => self.same_if(self.open(a), self.open(b), seen),
            (Ty::Pair(a, b), Ty::Pair(c, d)) | (Ty::Alt(a, b), Ty::Alt(c, d)) => self.same_if(a, c, seen) && self.same_if(b, d, seen),
            (Ty::Arr(n, a), Ty::Arr(m, b)) | (Ty::List(n, a), Ty::List(m, b)) => n == m && self.same_if(a, b, seen),
            (Ty::Ref(n, a), Ty::Ref(m, b)) | (Ty::Slice(n, a), Ty::Slice(m, b)) => n == m && self.same_if(a, b, seen),
            (Ty::Own(n, a), Ty::Own(m, b)) => n == m && self.same_if(a, b, seen),
            _ => a == b,
        }
    }
}
impl Ty {
    /// What variant `j` holds.
    pub fn variant(&self, j: usize) -> Option<&Ty> {
        match self {
            Ty::Alt(a, _) if j == 0 => Some(a),
            Ty::Alt(_, b) => b.variant(j - 1),
            _ => None,
        }
    }
    /// The number that is left of `n` in a value of this type.
    pub fn wrap(&self, n: i64) -> i64 {
        match *self {
            Ty::Int(true, b) => n << (64 - b) >> (64 - b),
            Ty::Int(false, b) => n & ((1 << b) - 1),
            _ => n,
        }
    }
    /// There may be a value in it that somebody has to clean up.
    pub fn owns(&self) -> bool {
        match self {
            Ty::Own(..) => true,
            Ty::Pair(a, b) | Ty::Alt(a, b) => a.owns() || b.owns(),
            Ty::Arr(_, t) | Ty::List(_, t) => t.owns(),
            _ => false,
        }
    }
    /// Nothing but integers: whatever bits lie there, they are a value of it. What has an owner is none.
    pub fn nums(&self) -> bool {
        match self {
            Ty::Int(..) | Ty::Unit => true,
            Ty::Pair(a, b) => a.nums() && b.nums(),
            Ty::Arr(_, t) => t.nums(),
            _ => false,
        }
    }
    /// An enum with nothing but integers in all its variants.
    pub fn loose(&self) -> bool {
        match self {
            Ty::Alt(a, b) => a.nums() && b.loose(),
            Ty::Unit => true,
            _ => false,
        }
    }
    /// The parts of a pair of pairs that ends with `Unit`.
    pub fn parts(&self) -> Vec<&Ty> {
        let (mut t, mut out) = (self, vec![]);
        while let Ty::Pair(a, b) = t {
            out.push(&**a);
            t = b
        }
        out
    }
}

/// Writes a program as `verify/core/KuCore/Read.lean` reads it. What a global variable begins with is not in it, as the
/// rules do not ask for that.
pub(crate) fn dump(p: &Prog) -> Result<String, String> {
    let mut o = String::from("( prog [");
    for (t, m) in &p.globs {
        write!(o, " ( glob {} {} ( unit ) )", ty(t), *m as u8).unwrap()
    }
    o += " ] [";
    for (n, f) in p.fns.iter().enumerate() {
        let src = nats(&f.src);
        let ps = f.params.iter().map(ty).collect::<Vec<_>>().join(" ");
        // Of one without a body only its type is known.
        let b = p.bodies.get(n).and_then(|b| b.as_ref()).map_or("( stop )".to_string(), |f| {
            let mut d = Dump { f, at: f.params.clone() };
            d.block(&f.body)
        });
        write!(o, " ( fn [ {ps} ] {} {src} {b} )", ty(&f.ret)).unwrap()
    }
    write!(o, " ] {} [", p.main.ok_or("no main")?).unwrap();
    for n in &p.nodes {
        write!(o, " ( type {} [ {} ] )", ty(&n.common), n.variants.iter().map(ty).collect::<Vec<_>>().join(" ")).unwrap()
    }
    o += " ] [";
    for s in &p.sigs {
        write!(o, " ( sig [ {} ] {} {} )", s.params.iter().map(ty).collect::<Vec<_>>().join(" "), ty(&s.ret), nats(&s.src)).unwrap()
    }
    Ok(o + " ] )")
}
fn nats(l: &[usize]) -> String {
    format!("[ {} ]", l.iter().map(|n| n.to_string()).collect::<Vec<_>>().join(" "))
}
fn ty(t: &Ty) -> String {
    match t {
        Ty::Int(s, b) => format!("( int {} {b} )", *s as u8),
        Ty::Bool => "( bool )".into(),
        Ty::Unit => "( unit )".into(),
        Ty::Pair(a, b) => format!("( pair {} {} )", ty(a), ty(b)),
        Ty::Arr(n, t) => format!("( arr {n} {} )", ty(t)),
        Ty::List(n, t) => format!("( list {n} {} )", ty(t)),
        Ty::Alt(a, b) => format!("( alt {} {} )", ty(a), ty(b)),
        Ty::Ref(m, t) => format!("( ref {} {} )", *m as u8, ty(t)),
        Ty::Slice(m, t) => format!("( slice {} {} )", *m as u8, ty(t)),
        Ty::Node(n) => format!("( node {n} )"),
        Ty::Own(n, t) => format!("( own {n} {} )", ty(t)),
        Ty::Fn(k, n) => format!("( fun {} {n} )", *k as u8),
        Ty::Rec(n) => format!("( again {n} )"),
    }
}
struct Dump<'a> {
    f: &'a Fn,
    /// The variables that are there, from the outside in.
    at: Vec<X>,
}
impl Dump<'_> {
    fn x(&self, x: X) -> usize {
        self.at.iter().rposition(|y| *y == x).unwrap_or_else(|| panic!("variable {x} is not there"))
    }
    fn xs(&self, l: &[X]) -> String {
        nats(&l.iter().map(|x| self.x(*x)).collect::<Vec<_>>())
    }
    fn place(&self, p: &Place) -> String {
        match p {
            Place::Var(x) => format!("( var {} )", self.x(*x)),
            Place::Glob(g) => format!("( glob {g} )"),
            Place::Fld(p, b) => format!("( fld {} {} )", self.place(p), *b as u8),
            Place::Idx(p, n, x) => format!("( idx {} {n} {} )", self.place(p), self.x(*x)),
            Place::Ent(p, x) => format!("( ent {} {} )", self.place(p), self.x(*x)),
            Place::Deref(p) => format!("( deref {} )", self.place(p)),
            Place::At(p, x) => format!("( at {} {} )", self.place(p), self.x(*x)),
            Place::Com(p) => format!("( com {} )", self.place(p)),
        }
    }
    fn exp(&self, e: &Exp) -> String {
        let (p, x) = (|p: &Place| self.place(p), |v: &X| self.x(*v));
        match e {
            Exp::Lit(t, n) => format!("( lit {} {n} )", ty(t)),
            Exp::Unit => "( unit )".into(),
            Exp::Ask(t) => format!("( ask {} )", ty(t)),
            Exp::Start(t) => format!("( start {} )", ty(t)),
            Exp::Op(s, b, o, l, r) => format!("( op {} {b} {} {} {} )", *s as u8, format!("{o:?}").to_lowercase(), x(l), x(r)),
            Exp::Conv(t, v) => format!("( conv {} {} )", ty(t), x(v)),
            Exp::Get(q) => format!("( get {} )", p(q)),
            Exp::Swap(q, v) => format!("( swap {} {} )", p(q), x(v)),
            Exp::Lend(m, q) => format!("( lend {} {} )", *m as u8, p(q)),
            Exp::CutA(m, q, n, l, h) => format!("( cutA {} {} {n} {} {} )", *m as u8, p(q), x(l), x(h)),
            Exp::CutS(m, q, l, h) => format!("( cutS {} {} {} {} )", *m as u8, p(q), x(l), x(h)),
            Exp::CutL(m, q, l, h) => format!("( cutL {} {} {} {} )", *m as u8, p(q), x(l), x(h)),
            Exp::Len(q) => format!("( len {} )", p(q)),
            Exp::Count(q) => format!("( count {} )", p(q)),
            Exp::Push(q, v) => format!("( push {} {} )", p(q), x(v)),
            Exp::Last(q) => format!("( last {} )", p(q)),
            Exp::Mk(a, b) => format!("( mk {} {} )", x(a), x(b)),
            Exp::Inj(t, j, v) => format!("( inj {} {j} {} )", ty(t), x(v)),
            Exp::Call(f, l) => format!("( call {f} {} )", self.xs(l)),
            Exp::New(n, j, v) => format!("( new {n} {j} {} )", x(v)),
            Exp::Same(a, b) => format!("( same {} {} )", x(a), x(b)),
            Exp::Is(q, j) => format!("( is {} {j} )", p(q)),
            Exp::Own(n, v) => format!("( own {n} {} )", x(v)),
            Exp::Apart(n, v) => format!("( apart {n} {} )", x(v)),
            Exp::Fn(k, n, f, t, v) => format!("( fun {} {n} {f} {} {} )", *k as u8, ty(t), x(v)),
            Exp::Via(f, l) => format!("( via {} {} )", x(f), self.xs(l)),
        }
    }
    fn block(&mut self, b: &[(u32, Stmt)]) -> String {
        let (n, mut close) = (self.at.len(), 1);
        let mut o = String::new();
        for (_, s) in b {
            match s {
                Stmt::Decl(x) => {
                    write!(o, "( decl {} ", ty(&self.f.vars[*x].ty)).unwrap();
                    self.at.push(*x)
                }
                Stmt::Split(x, a, b) => {
                    write!(o, "( split {} ", self.x(*x)).unwrap();
                    self.at.extend([*a, *b])
                }
                s => write!(o, "( seq {} ", self.stmt(s)).unwrap(),
            }
            close += 1
        }
        self.at.truncate(n);
        o += "( skip";
        o + &" )".repeat(close)
    }
    fn stmt(&mut self, s: &Stmt) -> String {
        let how = |h: &Option<bool>| h.map_or("none".to_string(), |m| (m as u8).to_string());
        match s {
            Stmt::Decl(_) | Stmt::Split(..) => unreachable!("a variable stands in a block"),
            Stmt::Set(p, e) => format!("( set {} {} )", self.place(p), self.exp(e)),
            Stmt::Ite(x, a, b) => format!("( ite {} {} {} )", self.x(*x), self.block(a), self.block(b)),
            Stmt::Case(p, j, h, y, a, b) | Stmt::Look(p, j, h, y, a, b) => {
                let k = if let Stmt::Case(..) = s { "case" } else { "look" };
                let p = self.place(p);
                self.at.push(*y);
                let a = self.block(a);
                self.at.pop();
                format!("( {k} {p} {j} {} {a} {} )", how(h), self.block(b))
            }
            Stmt::Block(b) => self.block(b),
            Stmt::Loop(b) => format!("( loop {} )", self.block(b)),
            Stmt::Brk => "( brk )".into(),
            Stmt::Cont => "( cont )".into(),
            Stmt::Ret(x) => format!("( ret {} )", self.x(*x)),
            Stmt::Stop => "( stop )".into(),
        }
    }
}
