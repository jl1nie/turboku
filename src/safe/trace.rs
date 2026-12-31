//! What a function does, as a row of events in the order things happen, with ways between them.
//!
//! This is the only place that knows the tree of a function: the rules see events and places. It decides
//! nothing. A place is written as it stands in the source, a value as what it is made from, and a value
//! that has no name in the source gets a number behind those of the variables.
use crate::ast::{BinOp, Lend};
use crate::ir::V;
use crate::sema::{FnCx, TE, TEK, TS, Ty, subst};

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Root {
    /// A variable, or a value on its way.
    Var(V),
    Global(usize),
}
/// One step from a place to another one.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Step {
    Field(usize),
    /// An element; nobody knows which one.
    Elem,
    /// Where the reference, slice, pointer or ref leads that is there.
    To,
    /// In an enum: the variant, and the number of the value in it.
    In(usize, usize),
}
#[derive(Clone, PartialEq, Debug)]
pub(crate) struct Place {
    pub root: Root,
    /// Each step, and the type of what it starts from.
    pub way: Vec<(Step, Ty)>,
    pub ty: Ty,
}
impl Place {
    pub fn then(mut self, s: Step, ty: &Ty) -> Place {
        self.way.push((s, std::mem::replace(&mut self.ty, ty.clone())));
        self
    }
    /// The variable, if this is the whole of it.
    pub fn all_of(&self) -> Option<V> {
        if let (Root::Var(v), []) = (self.root, &self.way[..]) { Some(v) } else { None }
    }
}
/// What a value is made from.
#[derive(Clone, Debug)]
pub(crate) enum Part {
    /// What is in a place: a copy, or the thing itself if values of its type move.
    Take(Place),
    /// `&place`, `&mut place`, `place[..]`, and a name with `ref`.
    Lend(Place, bool),
    /// A closure: what is around it that it uses, and whether it changes that.
    Uses(Place, bool),
    /// Memory that a function gave for a node.
    New,
    /// A function that is a value, or what a closure does.
    Code(Code),
}
#[derive(Clone, Copy, PartialEq, Debug)]
pub(crate) enum Code {
    Fn(usize),
    /// The n-th closure of the function.
    Closure(usize),
}
/// Who is called.
#[derive(Clone, Copy, PartialEq, Debug)]
pub(crate) enum Who {
    Fn(usize),
    /// A function or closure that is a value.
    Value(V),
}
#[derive(Clone, Debug)]
pub(crate) enum Do {
    /// Where ways meet.
    Join,
    /// The same behind `&&` or `||`: one of the ways has left out the right side.
    Either,
    /// Where a turn of a loop begins; here come those that go round again too.
    Head,
    /// Behind a loop that began behind this point: who has left it by `break`, and who by its condition.
    Out(usize),
    /// From here on there is this variable; without a value if nothing follows.
    Begin(V),
    /// This variable gets this value, and what was in it is gone.
    Def(V, Vec<Part>),
    /// The value goes to this place.
    Put(Place, V),
    /// The place gets the last value, and the first one gets what was there.
    Swap(V, Place, V),
    /// A new node gets its value.
    Fill(Place, V),
    /// Something there is read, and the value goes nowhere from here; whether also what lies behind it.
    Look(Place, bool),
    /// Its address becomes a value of its own: a pointer, or where a slice begins.
    Aim(Place),
    /// Which variant is there.
    Tag(Place),
    /// `place += value`, for numbers.
    Change(Place),
    /// Names for parts of what is there; whether it is a struct that is taken apart.
    Open(Place, Vec<(V, Part)>, bool),
    /// The result, who is called, what that gets and how: by value or lent for the call.
    Call(V, Who, Vec<(V, Lend)>),
    /// Nobody takes this value.
    Drop(V),
    /// These end, the last one first.
    End(Vec<V>),
    /// A turn is over; these began in it.
    Turn(Vec<V>),
    /// Out of a condition that does not hold: what it has named so far ends.
    Fail(Vec<V>),
    Return(Option<V>),
    /// Where values may be dropped; see `moves`.
    Point(usize),
}
#[derive(Clone, Debug)]
pub(crate) struct Ev {
    pub what: Do,
    pub line: u32,
    /// The expression it belongs to: one statement, without the statements in it.
    pub group: usize,
    /// The last `Point` before it.
    pub point: usize,
    /// The events that may come next.
    pub to: Vec<usize>,
}
pub(crate) struct Trace {
    pub evs: Vec<Ev>,
    /// The types of the variables and, behind them, of the values on their way.
    pub types: Vec<Ty>,
}
impl Trace {
    /// Whether this variable, or what it leads to, is changed somewhere in here.
    pub fn changes(&self, v: V) -> bool {
        // Not what lies in a node, or behind a pointer.
        let by = |p: &Place| p.root == Root::Var(v) && !p.way.iter().any(|w| w.0 == Step::To && matches!(w.1, Ty::Ref(_) | Ty::Ptr(_)));
        let part = |p: &Part| match p {
            Part::Lend(p, change) | Part::Uses(p, change) => *change && by(p),
            Part::Take(_) | Part::New | Part::Code(_) => false,
        };
        self.evs.iter().any(|e| match &e.what {
            Do::Def(_, parts) => parts.iter().any(part),
            Do::Open(_, names, _) => names.iter().any(|n| part(&n.1)),
            Do::Put(p, _) | Do::Swap(_, p, _) | Do::Change(p) => by(p),
            Do::Join | Do::Either | Do::Head | Do::Out(_) | Do::Begin(_) | Do::Fill(..) | Do::Look(..) | Do::Aim(_) | Do::Tag(_) | Do::Call(..)
            | Do::Drop(_) | Do::End(_) | Do::Turn(_) | Do::Fail(_) | Do::Return(_) | Do::Point(_) => false,
        })
    }
}
struct Turn {
    head: usize,
    /// Who leaves the loop.
    out: Vec<usize>,
    /// How many variables had begun before it.
    begun: usize,
}
struct Tracer<'a, 'b> {
    f: &'a FnCx<'b>,
    t: Trace,
    /// What the next event comes after; nothing if nobody gets here.
    cur: Vec<usize>,
    turns: Vec<Turn>,
    begun: Vec<V>,
    /// Of the conditions at hand: how many had begun before it, and where it does not hold.
    tests: Vec<(usize, Vec<usize>)>,
    group: usize,
    groups: usize,
    point: usize,
}
/// The events of a function or of a closure in it.
pub(crate) fn trace(f: &FnCx, body: &[TS]) -> Trace {
    let types = f.vars.iter().map(|v| f.res(&v.ty)).collect();
    let mut t = Tracer { f, t: Trace { evs: vec![], types }, cur: vec![], turns: vec![], begun: vec![], tests: vec![], group: 0, groups: 0, point: 0 };
    t.ev(Do::Join, 0);
    t.block(body);
    t.ev(Do::Return(None), 0);
    t.t
}
impl Tracer<'_, '_> {
    fn ev(&mut self, what: Do, line: u32) -> usize {
        let n = self.t.evs.len();
        let there = n == 0 || !self.cur.is_empty();
        for c in std::mem::take(&mut self.cur) {
            self.t.evs[c].to.push(n)
        }
        self.t.evs.push(Ev { what, line, group: self.group, point: self.point, to: vec![] });
        // Behind a return nobody gets to anything, nor to where ways meet there.
        if there {
            self.cur = vec![n]
        }
        n
    }
    fn ty(&self, e: &TE) -> Ty {
        self.f.res(&e.ty)
    }
    fn var(&self, v: V) -> Place {
        Place { root: Root::Var(v), way: vec![], ty: self.t.types[v].clone() }
    }
    /// The value gets a number while the rest of the expression is worked out.
    fn named(&mut self, ty: Ty, v: Vec<Part>, line: u32) -> V {
        self.t.types.push(ty);
        let n = self.t.types.len() - 1;
        self.ev(Do::Def(n, v), line);
        n
    }
    fn whole(&mut self, e: &TE) -> V {
        let v = self.val(e);
        self.named(self.ty(e), v, e.line)
    }
    fn took(&self, v: V) -> Vec<Part> {
        vec![Part::Take(self.var(v))]
    }
    /// Only looked at: what the value is made from does not matter.
    fn seen(&mut self, e: &TE) {
        for p in self.val(e) {
            if let Part::Take(p) | Part::Lend(p, _) = p {
                self.ev(Do::Look(p, true), e.line);
            }
        }
    }
    /// The type of what lies there, whatever it is taken for.
    fn there(&self, of: &Ty, s: Step, ty: &Ty) -> Ty {
        match (s, of) {
            (Step::Field(n), Ty::Struct(i, a)) => self.f.res(&subst(&self.f.cx.structs[*i].fields[n].1, a)),
            (Step::Elem, Ty::Arr(_, t) | Ty::List(_, t)) | (Step::To, Ty::Ptr(t) | Ty::Lent(t, _) | Ty::Ref(t) | Ty::Slice(t, _)) => (**t).clone(),
            _ => ty.clone(),
        }
    }
    /// The place itself, or that of the value that this gives.
    fn place(&mut self, e: &TE) -> Place {
        let ty = self.ty(e);
        match &e.k {
            TEK::Local(v) => self.var(*v),
            TEK::Global(g) => Place { root: Root::Global(*g), way: vec![], ty },
            TEK::Field(b, n) => {
                let p = self.place(b);
                let ty = self.there(&p.ty, Step::Field(*n), &ty);
                p.then(Step::Field(*n), &ty)
            }
            TEK::Index(b, i, _) => {
                let of = self.ty(b);
                let b = self.led(b);
                self.seen(i);
                // Behind a slice the type is that of an element already.
                let ty = if matches!(of, Ty::Arr(..) | Ty::List(..)) || b.ty != ty && matches!(b.ty, Ty::Arr(..) | Ty::List(..)) { self.there(&b.ty, Step::Elem, &ty) } else { b.ty.clone() };
                b.then(Step::Elem, &ty)
            }
            TEK::Deref(b) => {
                self.led(b)
            }
            TEK::Int(_) | TEK::Str(_) | TEK::Bin(..) | TEK::Un(..) | TEK::Cast(_) | TEK::Call(..) | TEK::Addr(..) | TEK::Make(..)
            | TEK::Replace(..) | TEK::Func(_) | TEK::CallP(..) | TEK::Closure(_) | TEK::Plain(_) | TEK::At(_) | TEK::Is(..) | TEK::Do(..)
            | TEK::Slice(..) | TEK::Half(..) | TEK::Empty | TEK::Panic(_) | TEK::Check(..) | TEK::Show(..) => {
                let v = self.whole(e);
                self.var(v)
            }
        }
    }
    /// Where this leads if it is a reference, a slice, a pointer or a ref; an array or a list is there itself.
    fn led(&mut self, b: &TE) -> Place {
        // Where a slice begins is where it leads, and a part of one leads into the same.
        match &b.k {
            TEK::Half(a, true) => return self.led(a),
            TEK::Slice(p, n) => {
                let p = self.begins(p);
                self.seen(n);
                return p;
            }
            TEK::Do(b, x) if matches!(x.k, TEK::Slice(..)) => {
                self.first(b);
                return self.led(x);
            }
            TEK::Int(_) | TEK::Local(_) | TEK::Global(_) | TEK::Str(_) | TEK::Deref(_) | TEK::Index(..) | TEK::Field(..) | TEK::Un(..) | TEK::Call(..)
            | TEK::Make(..) | TEK::Replace(..) | TEK::Func(_) | TEK::CallP(..) | TEK::Closure(_) | TEK::At(_) | TEK::Is(..) | TEK::Do(..) | TEK::Half(..) | TEK::Empty
            | TEK::Panic(_) | TEK::Check(..) | TEK::Show(..) | TEK::Bin(..) | TEK::Cast(_) | TEK::Plain(_) | TEK::Addr(..) => (),
        }
        let p = self.place(b);
        match self.ty(b) {
            Ty::Ptr(t) | Ty::Lent(t, _) | Ty::Ref(t) | Ty::Slice(t, _) => p.then(Step::To, &t),
            Ty::Arr(..) | Ty::List(..) | Ty::Struct(..) | Ty::Enum(..) => p,
            Ty::U8 | Ty::I8 | Ty::U16 | Ty::I16 | Ty::U32 | Ty::I32 | Ty::Usize | Ty::Bool | Ty::Void | Ty::Fn(_) | Ty::Clo(_) | Ty::Param(_) | Ty::Var(_) => {
                unreachable!("nothing leads out of {:?}", b.ty)
            }
        }
    }
    /// A value is worked out; what it is made from comes back.
    fn val(&mut self, e: &TE) -> Vec<Part> {
        let line = e.line;
        match &e.k {
            TEK::Int(_) | TEK::Str(_) | TEK::Empty | TEK::At(_) | TEK::Is(..) => vec![],
            TEK::Func(n) => vec![Part::Code(Code::Fn(*n))],
            TEK::Local(_) | TEK::Global(_) | TEK::Field(..) | TEK::Index(..) | TEK::Deref(_) => {
                let p = self.place(e);
                // A slice to write through may be taken for one that only reads: that looks at the same.
                match (&p.ty, self.ty(e)) {
                    (Ty::Slice(t, true) | Ty::Lent(t, true), Ty::Slice(_, false) | Ty::Lent(_, false)) => {
                        let t = t.clone();
                        vec![Part::Lend(p.then(Step::To, &t), false)]
                    }
                    (_, ty) => vec![Part::Take(Place { ty, ..p })],
                }
            }
            TEK::Addr(p, change) => {
                let p = self.place(p);
                if !matches!(self.ty(e), Ty::Lent(..)) {
                    self.ev(Do::Aim(p.clone()), line);
                }
                vec![Part::Lend(p, *change)]
            }
            // Where a slice leads: another view of the same.
            TEK::Half(a, true) => {
                let p = self.led(a);
                vec![Part::Lend(p, matches!(self.ty(a), Ty::Slice(_, true) | Ty::List(..)))]
            }
            // How long it is stands beside where it leads.
            TEK::Half(a, false) => {
                let p = self.place(a);
                self.ev(Do::Look(p, false), line);
                vec![]
            }
            TEK::Slice(p, n) => {
                let v = self.val(p);
                let change = matches!(self.ty(e), Ty::Slice(_, true));
                let v = v.into_iter().map(|p| if let Part::Lend(p, _) = p { Part::Lend(p, change) } else { p }).collect();
                let t = self.named(self.ty(p), v, line);
                self.seen(n);
                self.took(t)
            }
            TEK::Closure(n) => {
                let inside = trace(self.f, &self.f.clos[*n].body);
                let uses = self.f.clos[*n].caught.iter().map(|(v, _)| Part::Uses(self.var(*v), inside.changes(*v)));
                uses.chain([Part::Code(Code::Closure(*n))]).collect()
            }
            TEK::Cast(a) if matches!(self.ty(e), Ty::Ref(_)) && matches!(a.k, TEK::Call(..)) => {
                self.seen(a);
                vec![Part::New]
            }
            TEK::Cast(a) | TEK::Plain(a) => self.val(a),
            TEK::Un(_, a) => {
                self.seen(a);
                vec![]
            }
            TEK::Panic(a) => {
                self.seen(a);
                vec![]
            }
            TEK::Check(a, b, _) => {
                self.seen(a);
                self.seen(b);
                vec![]
            }
            TEK::Bin(BinOp::LAnd | BinOp::LOr, a, b) => {
                self.seen(a);
                let skip = self.cur.clone();
                self.seen(b);
                self.cur.extend(skip);
                self.ev(Do::Either, line);
                vec![]
            }
            // A number, or a pointer and how far to go from there.
            TEK::Bin(_, a, b) => {
                if !matches!(self.ty(e), Ty::Ptr(_)) {
                    self.seen(a);
                    self.seen(b);
                    return vec![];
                }
                let v = self.val(a);
                self.seen(b);
                v
            }
            TEK::Make(_, a) => {
                let all: Vec<V> = a.iter().map(|a| self.whole(a)).collect();
                all.into_iter().map(|v| Part::Take(self.var(v))).collect()
            }
            TEK::Replace(p, v) => {
                let v = self.whole(v);
                let p = self.place(p);
                self.t.types.push(p.ty.clone());
                let old = self.t.types.len() - 1;
                self.ev(Do::Swap(old, p, v), line);
                self.took(old)
            }
            TEK::Do(b, x) => {
                self.first(b);
                self.val(x)
            }
            TEK::Show(x, _, to) => {
                // It is read while the text is written there.
                let x = self.whole(x);
                for t in to {
                    if let Ty::Slice(..) = self.ty(t) {
                        let p = self.led(t);
                        let t = self.named(Ty::Slice(std::rc::Rc::new(p.ty.clone()), true), vec![Part::Lend(p, true)], line);
                        self.ev(Do::Look(self.var(t), true), line);
                    } else {
                        self.seen(t)
                    }
                }
                self.ev(Do::Look(self.var(x), true), line);
                vec![]
            }
            TEK::Call(f, a) => self.call(Who::Fn(*f), self.f.cx.sigs[*f].lent().collect(), a, e),
            TEK::CallP(f, a) => {
                let (Ty::Fn(t) | Ty::Clo(t)) = self.ty(f) else { unreachable!("{:?} is not called", f.ty) };
                let lent = t.lent().collect();
                let f = self.whole(f);
                self.call(Who::Value(f), lent, a, e)
            }
        }
    }
    /// What is done before a value is there.
    fn first(&mut self, b: &[TS]) {
        // Those of an if or a match that is a value were written by somebody: whole statements.
        let point = self.point;
        let written = b.iter().any(|s| matches!(s, TS::Decl(_)));
        for s in b {
            if written || !matches!(s, TS::Init(..) | TS::Set(..) | TS::Expr(_)) { self.stmt(s) } else { self.does(s) }
        }
        self.point = point
    }
    /// The place that this address is of.
    fn begins(&mut self, p: &TE) -> Place {
        match &p.k {
            TEK::Addr(a, _) => {
                let place = self.place(a);
                self.ev(Do::Aim(place.clone()), p.line);
                place
            }
            TEK::Half(a, true) => self.led(a),
            TEK::Cast(a) | TEK::Plain(a) if matches!(self.ty(a), Ty::Ptr(_)) => self.begins(a),
            TEK::Bin(BinOp::Add, a, n) => {
                let p = self.begins(a);
                self.seen(n);
                p
            }
            TEK::Int(_) | TEK::Local(_) | TEK::Global(_) | TEK::Str(_) | TEK::Deref(_) | TEK::Index(..) | TEK::Field(..) | TEK::Un(..) | TEK::Call(..)
            | TEK::Make(..) | TEK::Replace(..) | TEK::Func(_) | TEK::CallP(..) | TEK::Closure(_) | TEK::At(_) | TEK::Is(..) | TEK::Do(..) | TEK::Half(..) | TEK::Empty
            | TEK::Panic(_) | TEK::Check(..) | TEK::Show(..) | TEK::Bin(..) | TEK::Cast(_) | TEK::Plain(_) | TEK::Slice(..) => self.led(p),
        }
    }
    fn call(&mut self, who: Who, lent: Vec<Lend>, args: &[TE], e: &TE) -> Vec<Part> {
        // Of what is lent only the place is found; it counts from the call on. So does a slice to write
        // through that lies somewhere: it is only lent.
        let mut got = vec![];
        for (a, how) in args.iter().zip(lent) {
            let v = if a.place() && let Ty::Slice(t, true) | Ty::Lent(t, true) = self.ty(a) { vec![Part::Lend(self.place(a).then(Step::To, &t), true)] } else { self.val(a) };
            let late = matches!(v[..], [Part::Lend(..)]) && (how != Lend::No || a.place());
            got.push(if late { Err((v, a, how)) } else { Ok((self.named(self.ty(a), v, a.line), how)) })
        }
        let got = got.into_iter().map(|g| g.unwrap_or_else(|(v, a, how)| (self.named(self.ty(a), v, a.line), how))).collect();
        self.t.types.push(self.ty(e));
        let r = self.t.types.len() - 1;
        self.ev(Do::Call(r, who, got), e.line);
        self.took(r)
    }
    fn begin(&mut self, v: V, line: u32) {
        self.begun.push(v);
        self.ev(Do::Begin(v), line);
    }
    fn def(&mut self, v: V, x: Vec<Part>, line: u32) {
        self.begin(v, line);
        self.ev(Do::Def(v, x), line);
    }
    fn began(&self, from: usize) -> Vec<V> {
        self.begun[from..].to_vec()
    }
    fn block(&mut self, b: &[TS]) {
        b.iter().for_each(|s| self.stmt(s))
    }
    /// Those that began in the turn at hand.
    fn turn_ends(&mut self) {
        let v = self.began(self.turns.last().map_or(0, |t| t.begun));
        self.ev(Do::Turn(v), 0);
    }
    fn turn(&mut self, line: u32, f: impl FnOnce(&mut Self)) {
        let before = self.point;
        let head = self.ev(Do::Head, line);
        let begun = self.begun.len();
        self.turns.push(Turn { head, out: vec![], begun });
        f(self);
        self.turn_ends();
        for c in std::mem::take(&mut self.cur) {
            self.t.evs[c].to.push(head)
        }
        self.cur = self.turns.pop().unwrap().out;
        self.begun.truncate(begun);
        self.ev(Do::Out(before), line);
    }
    /// The condition of a loop, which may end it.
    fn may_leave(&mut self) {
        let out = self.cur.clone();
        self.turns.last_mut().unwrap().out.extend(out)
    }
    /// Several ways from here, and where they meet.
    fn ways<'a>(&mut self, line: u32, ways: impl Iterator<Item = Box<dyn FnOnce(&mut Self) + 'a>>) {
        let (from, mut ends) = (self.cur.clone(), vec![]);
        for w in ways {
            self.cur = from.clone();
            w(self);
            ends.append(&mut self.cur)
        }
        self.cur = ends;
        self.ev(Do::Join, line);
    }
    /// Names for parts of a value.
    fn names(&mut self, from: &Place, binds: &[(V, usize)], step: impl Fn(usize) -> Step, types: &[Ty], apart: bool, line: u32) {
        let mut all = vec![];
        for (v, n) in binds {
            self.begin(*v, line);
            let p = from.clone().then(step(*n), &types[*n]);
            all.push((*v, match self.f.vars[*v].lent {
                Lend::No => Part::Take(p),
                Lend::Read => Part::Lend(p, false),
                Lend::Write => Part::Lend(p, true),
            }))
        }
        self.ev(Do::Open(from.clone(), all, apart), line);
    }
    fn stmt(&mut self, s: &TS) {
        self.groups += 1;
        let around = std::mem::replace(&mut self.group, self.groups);
        let point = self.point;
        self.does(s);
        if !matches!(s, TS::Point(_)) {
            self.point = point
        }
        self.group = around
    }
    fn does(&mut self, s: &TS) {
        match s {
            TS::Init(l, e) => {
                if let TEK::Local(v) = l.k {
                    let x = self.val(e);
                    self.def(v, x, e.line)
                } else if let TEK::Deref(b) = &l.k && let Ty::Ref(_) = self.ty(b) {
                    let x = self.whole(e);
                    let p = self.place(l);
                    self.ev(Do::Fill(p, x), l.line);
                } else {
                    self.set(l, e)
                }
            }
            TS::Set(l, e) => self.set(l, e),
            TS::Update(l, e) => {
                self.seen(e);
                let l = self.count(l).unwrap_or(l);
                let p = self.place(l);
                self.ev(Do::Change(p), l.line);
            }
            TS::Expr(e) => {
                let v = self.whole(e);
                self.ev(Do::Drop(v), e.line);
                if let TEK::Panic(_) = e.k {
                    self.cur.clear()
                }
            }
            TS::If(c, a, b) => {
                self.tests.push((self.begun.len(), vec![]));
                self.seen(c);
                let (_, fails) = self.tests.pop().unwrap();
                // Where a condition that names something does not hold, nobody comes from its end.
                let other = if fails.is_empty() { self.cur.clone() } else { fails };
                self.block(a);
                let end = std::mem::replace(&mut self.cur, other);
                self.block(b);
                self.cur.extend(end);
                self.ev(Do::Join, c.line);
            }
            TS::While(c, b) => self.turn(c.line, |s| {
                s.seen(c);
                s.may_leave();
                s.block(b)
            }),
            TS::Loop(b, _) => self.turn(0, |s| s.block(b)),
            TS::Steps(c, _, b, step) => self.turn(0, |s| {
                if let Some(c) = c {
                    s.seen(c);
                    s.may_leave()
                }
                s.block(b);
                s.block(step)
            }),
            TS::For(v, a, b, body) => {
                self.seen(a);
                self.seen(b);
                self.turn(0, |s| {
                    s.may_leave();
                    s.def(*v, vec![], a.line);
                    s.block(body)
                })
            }
            TS::Each(p, x, a, _, body) => {
                let line = a.line;
                let (Ty::Arr(_, t) | Ty::Slice(t, _) | Ty::List(_, t)) = self.ty(a) else { unreachable!("nothing goes over {:?}", a.ty) };
                let there = self.led(a);
                let change = matches!(self.t.types[*p], Ty::Lent(_, true));
                // What it goes over is lent for all of the turns.
                let whole = Ty::Slice(std::rc::Rc::new((*t).clone()), change);
                let all = self.named(whole, vec![Part::Lend(there, change)], line);
                let there = self.var(all).then(Step::To, &t).then(Step::Elem, &t);
                self.turn(line, |s| {
                    s.may_leave();
                    s.def(*p, vec![Part::Lend(there.clone(), change)], line);
                    if let Some(x) = x {
                        let from = s.var(*p).then(Step::To, &there.ty);
                        s.def(*x, vec![Part::Take(from)], line)
                    }
                    s.block(body)
                })
            }
            TS::Match(e, arms, o, full) => {
                self.seen(e);
                let all = arms.iter().map(|a| &a.1).chain((!full).then_some(o));
                self.ways(e.line, all.map(|b| Box::new(move |s: &mut Self| s.block(b)) as Box<dyn FnOnce(&mut Self)>))
            }
            TS::MatchE(e, arms, o, full) => {
                let p = self.place(e);
                self.ev(Do::Tag(p.clone()), e.line);
                let Ty::Enum(id, a) = self.ty(e) else { unreachable!() };
                let types: Vec<Vec<Ty>> = self.f.cx.enums[id].variants.iter().map(|v| v.1.iter().map(|t| self.f.res(&subst(t, &a))).collect()).collect();
                let (p, types) = (&p, &types);
                let named = arms.iter().map(|(tags, binds, b)| {
                    Box::new(move |s: &mut Self| {
                        let k = tags[0] as usize;
                        if !binds.is_empty() {
                            s.names(p, binds, |n| Step::In(k, n), &types[k], false, e.line)
                        }
                        s.block(b)
                    }) as Box<dyn FnOnce(&mut Self)>
                });
                let rest = (!full).then(|| Box::new(move |s: &mut Self| s.block(o)) as Box<dyn FnOnce(&mut Self)>);
                self.ways(e.line, named.chain(rest))
            }
            TS::Take(e, binds) => {
                let p = self.place(e);
                let Ty::Struct(id, a) = self.ty(e) else { unreachable!() };
                let types: Vec<Ty> = self.f.cx.structs[id].fields.iter().map(|f| self.f.res(&subst(&f.1, &a))).collect();
                self.names(&p, binds, Step::Field, &types, true, e.line)
            }
            TS::Break => {
                self.turn_ends();
                let c = std::mem::take(&mut self.cur);
                self.turns.last_mut().unwrap().out.extend(c)
            }
            TS::Continue => {
                self.turn_ends();
                let head = self.turns.last().unwrap().head;
                for c in std::mem::take(&mut self.cur) {
                    self.t.evs[c].to.push(head)
                }
            }
            TS::Return(e) => {
                let v = e.as_ref().map(|e| self.whole(e));
                self.ev(Do::Return(v), e.as_ref().map_or(0, |e| e.line));
                self.cur.clear()
            }
            TS::Never => self.cur.clear(),
            TS::Fail => {
                let v = self.began(self.tests.last().unwrap().0);
                self.ev(Do::Fail(v), 0);
                let c = std::mem::take(&mut self.cur);
                self.tests.last_mut().unwrap().1.extend(c)
            }
            TS::Decl(v) => self.begin(*v, self.f.vars[*v].line),
            TS::End(v) => _ = self.ev(Do::End(v.clone()), 0),
            TS::Point(n) => {
                self.point = *n;
                self.ev(Do::Point(*n), 0);
            }
        }
    }
    /// The value first, then its place.
    /// The list, if this is how many are in it: with that all of it changes.
    fn count<'e>(&self, l: &'e TE) -> Option<&'e TE> {
        if let TEK::Field(a, 0) = &l.k && let Ty::List(..) = self.ty(a) { Some(a) } else { None }
    }
    fn set(&mut self, l: &TE, e: &TE) {
        if let Some(list) = self.count(l) {
            self.seen(e);
            let p = self.place(list);
            self.ev(Do::Change(p), l.line);
            return;
        }
        let v = self.whole(e);
        let p = self.place(l);
        self.ev(Do::Put(p, v), l.line);
    }
}
