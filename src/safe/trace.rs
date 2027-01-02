//! What a function does, as a row of events in the order things happen, with ways between them.
//!
//! This is the only place that knows the tree of a function: the rules see events and places. It decides
//! nothing. A place is written as it stands in the source, a value as what it is made from, and a value
//! that has no name in the source gets a number behind those of the variables.
use crate::ast::{BinOp, Lend};
use crate::ir::V;
use crate::sema::{FnCx, Kind, TE, TEK, TS, Ty, subst};

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Root {
    /// A variable, or a value on its way.
    Var(V),
    Global(usize),
}
/// One step from a place to another one.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Step {
    /// These bytes of it, from the first one up to the second one. A field of a field is one step.
    Part(u32, u32),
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
    /// Each step, and the type of what it starts from; of a field of a field, that of the outer one.
    pub way: Vec<(Step, Ty)>,
    pub ty: Ty,
}
impl Place {
    pub fn then(mut self, s: Step, ty: &Ty) -> Place {
        if let (Step::Part(c, d), Some((Step::Part(a, b), _))) = (s, self.way.last_mut()) {
            (*a, *b) = (*a + c, *a + d);
            self.ty = ty.clone()
        } else {
            self.way.push((s, std::mem::replace(&mut self.ty, ty.clone())))
        }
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
    /// Behind the loop with this head: who has left it by `break`, and who by its condition.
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
    /// How many are in a list: with that all of it changes. `true`: one comes, and the others stay.
    Change(Place, bool),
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
            Do::Put(p, _) | Do::Swap(_, p, _) | Do::Change(p, _) => by(p),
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
/// Where some ways come from, and where they have ended so far.
struct Ways {
    from: Vec<usize>,
    ends: Vec<usize>,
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
    /// What is read only says how far a loop goes that has begun.
    counts: bool,
    point: usize,
}
/// The events of a function and of the closures in it. What a closure changes is only known with those of its own.
pub(crate) fn all(f: &FnCx, body: &[TS]) -> Vec<Trace> {
    let mut all: Vec<Trace> = std::iter::once(body).chain(f.clos.iter().map(|c| &c.body[..])).map(|b| trace(f, b)).collect();
    // One in another one is told first.
    let mut more = true;
    while more {
        more = false;
        for n in 0..f.clos.len() {
            let changes: Vec<bool> = f.clos[n].caught.iter().map(|c| all[n + 1].changes(c.0)).collect();
            for e in all.iter_mut().flat_map(|t| &mut t.evs) {
                let Do::Def(_, parts) = &mut e.what else { continue };
                if !matches!(parts.last(), Some(Part::Code(Code::Closure(k))) if *k == n) {
                    continue;
                }
                for (p, c) in parts.iter_mut().zip(&changes) {
                    let Part::Uses(_, change) = p else { unreachable!() };
                    more |= *c && !*change;
                    *change |= c
                }
            }
        }
    }
    all
}
/// The events of a function or of a closure in it.
pub(crate) fn trace(f: &FnCx, body: &[TS]) -> Trace {
    let types = f.vars.iter().map(|v| f.res(&v.ty)).collect();
    let mut t = Tracer { f, t: Trace { evs: vec![], types }, cur: vec![], turns: vec![], begun: vec![], tests: vec![], group: 0, groups: 0, counts: false, point: 0 };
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
        // Who only counts where something is does not look there.
        let number = self.ty(e).int();
        for p in self.val(e) {
            if let Part::Lend(_, false) = p && number {
                continue;
            }
            if let Part::Take(p) | Part::Lend(p, _) = p {
                self.ev(if self.counts { Do::Aim(p) } else { Do::Look(p, true) }, e.line);
            }
        }
    }
    /// The type of what lies there, whatever it is taken for.
    fn there(&self, of: &Ty, s: Step, ty: &Ty) -> Ty {
        match (s, of) {
            (Step::Elem, Ty::Arr(_, t) | Ty::List(_, t)) | (Step::To, Ty::Ptr(t) | Ty::Lent(t, _) | Ty::Ref(t) | Ty::Slice(t, _)) => (**t).clone(),
            _ => ty.clone(),
        }
    }
    /// Where the field lies. Before all types are known nobody asks.
    fn bytes(&self, of: &Ty, n: usize, ty: &Ty) -> Step {
        let (cx, all) = (&self.f.cx, Step::Part(0, u16::MAX as u32));
        let (Ok(o), Ok(size)) = (cx.layout(of, None, 0), cx.size(ty, 0)) else { return all };
        o.0.get(n).map_or(all, |at| Step::Part(*at, *at + size))
    }
    /// The place itself, or that of the value that this gives.
    fn place(&mut self, e: &TE) -> Place {
        let ty = self.ty(e);
        match &e.k {
            TEK::Local(v) => self.var(*v),
            TEK::Global(g) => Place { root: Root::Global(*g), way: vec![], ty },
            TEK::Field(b, n) => {
                let p = self.place(b);
                let ty = if let Ty::Struct(i, a) = &p.ty { self.f.res(&subst(&self.f.cx.structs[*i].fields[*n].1, a)) } else { ty };
                let at = self.bytes(&p.ty, *n, &ty);
                p.then(at, &ty)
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
                let t = self.named(self.ty(e), v, line);
                self.seen(n);
                self.took(t)
            }
            TEK::Closure(n) => {
                let uses = self.f.clos[*n].caught.iter().map(|(v, _)| Part::Uses(self.var(*v), false));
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
                // How far a loop of the compiler goes was known when it began.
                let own = matches!(a.k, TEK::Local(v) if matches!(self.f.vars[v].kind, Kind::Made | Kind::Walks) || matches!(self.f.res(&self.f.vars[v].ty), Ty::Lent(..)));
                let was = self.counts;
                self.counts |= own;
                self.seen(b);
                self.counts = was;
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
            TEK::Show(x, how, to) => {
                // Match sema::shown: these formatting operations write fmt.room.
                let ty = self.ty(x);
                let h = how.unwrap_or(0);
                let width = h & 255 != 0;
                let writes = if ty.int() {
                    if (h >> 8) & 8 != 0 { !to.is_empty() || width }
                    else { !to.is_empty() || h != 0 || ty.signed() || ty.wide() }
                } else { width };
                let x = self.whole(x);
                if writes {
                    if let Some(&g) = self.f.cx.global_ids.get("fmt.room") {
                        let t = self.f.cx.globals[g].1.clone();
                        let p = Place { root: Root::Global(g), way: vec![], ty: t }.then(Step::Elem, &Ty::U8);
                        let b = self.named(Ty::U8, vec![], line);
                        self.ev(Do::Put(p, b), line);
                    }
                }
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
        // From the left to the right, as in the source. A slice to write through that lies somewhere is only lent.
        let got = args.iter().zip(lent).map(|(a, how)| {
            let v = if a.place() && let Ty::Slice(t, true) | Ty::Lent(t, true) = self.ty(a) { vec![Part::Lend(self.place(a).then(Step::To, &t), true)] } else { self.val(a) };
            (self.named(self.ty(a), v, a.line), how)
        }).collect();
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
    fn turn_over(&mut self) {
        let v = self.began(self.turns.last().map_or(0, |t| t.begun));
        self.ev(Do::Turn(v), 0);
    }
    /// A loop: `turn_begins`, what is done in a turn, `turn_ends`.
    fn turn_begins(&mut self, line: u32) {
        let head = self.ev(Do::Head, line);
        self.turns.push(Turn { head, out: vec![], begun: self.begun.len() })
    }
    fn turn_ends(&mut self, line: u32) {
        self.again();
        let t = self.turns.pop().unwrap();
        self.cur = t.out;
        self.begun.truncate(t.begun);
        self.ev(Do::Out(t.head), line);
    }
    /// From here to the next turn.
    fn again(&mut self) {
        self.turn_over();
        let head = self.turns.last().unwrap().head;
        for c in std::mem::take(&mut self.cur) {
            self.t.evs[c].to.push(head)
        }
    }
    /// The condition of a loop, which may end it.
    fn may_leave(&mut self) {
        let out = self.cur.clone();
        self.turns.last_mut().unwrap().out.extend(out)
    }
    /// Several ways from here: for each one `way`, what is done on it, and `way_ends`; then `meet`.
    fn ways(&mut self) -> Ways {
        Ways { from: std::mem::take(&mut self.cur), ends: vec![] }
    }
    fn way(&mut self, w: &Ways) {
        self.cur = w.from.clone()
    }
    fn way_ends(&mut self, w: &mut Ways) {
        w.ends.append(&mut self.cur)
    }
    fn meet(&mut self, w: Ways, line: u32) {
        self.cur = w.ends;
        self.ev(Do::Join, line);
    }
    /// Names for parts of a value.
    fn names(&mut self, from: &Place, binds: &[(V, usize)], tag: Option<usize>, types: &[Ty], apart: bool, line: u32) {
        let mut all = vec![];
        for (v, n) in binds {
            self.begin(*v, line);
            let p = from.clone().then(tag.map_or_else(|| self.bytes(&from.ty, *n, &types[*n]), |k| Step::In(k, *n)), &types[*n]);
            all.push((*v, match self.f.vars[*v].lent {
                Lend::No => Part::Take(p),
                Lend::Read => Part::Lend(p, false),
                Lend::Write => Part::Lend(p, true),
            }))
        }
        // What another arm did is no part of this.
        self.groups += 1;
        let around = std::mem::replace(&mut self.group, self.groups);
        self.ev(Do::Open(from.clone(), all, apart), line);
        self.group = around;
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
                if self.count(l).is_some() {
                    return self.set(l, e);
                }
                // The same as `l = l + e`, but the place is found once.
                let p = self.place(l);
                self.ev(Do::Look(p.clone(), true), l.line);
                self.seen(e);
                let t = self.named(p.ty.clone(), vec![], l.line);
                self.ev(Do::Put(p, t), l.line);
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
            TS::While(c, b) => {
                self.turn_begins(c.line);
                self.seen(c);
                self.may_leave();
                self.block(b);
                self.turn_ends(c.line)
            }
            TS::Loop(b, _) => {
                self.turn_begins(0);
                self.block(b);
                self.turn_ends(0)
            }
            TS::Steps(c, _, b, step) => {
                self.turn_begins(0);
                if let Some(c) = c {
                    self.seen(c);
                    self.may_leave()
                }
                self.block(b);
                self.block(step);
                self.turn_ends(0)
            }
            TS::For(v, a, b, body) => {
                self.seen(a);
                self.seen(b);
                self.turn_begins(0);
                self.may_leave();
                self.def(*v, vec![], a.line);
                self.block(body);
                self.turn_ends(0)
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
                self.turn_begins(line);
                self.may_leave();
                let from = self.var(*p).then(Step::To, &there.ty);
                self.def(*p, vec![Part::Lend(there, change)], line);
                if let Some(x) = x {
                    self.def(*x, vec![Part::Take(from)], line)
                }
                self.block(body);
                self.turn_ends(line)
            }
            TS::Match(e, arms, o, full) => {
                self.seen(e);
                let mut w = self.ways();
                for b in arms.iter().map(|a| &a.1).chain((!full).then_some(o)) {
                    self.way(&w);
                    self.block(b);
                    self.way_ends(&mut w)
                }
                self.meet(w, e.line)
            }
            TS::MatchE(e, arms, o, full) => {
                let p = self.place(e);
                self.ev(Do::Tag(p.clone()), e.line);
                let Ty::Enum(id, a) = self.ty(e) else { unreachable!() };
                let mut w = self.ways();
                for (tags, binds, b) in arms {
                    self.way(&w);
                    let k = tags[0] as usize;
                    if !binds.is_empty() {
                        let types: Vec<Ty> = self.f.cx.enums[id].variants[k].1.iter().map(|t| self.f.res(&subst(t, &a))).collect();
                        self.names(&p, binds, Some(k), &types, false, e.line)
                    }
                    self.block(b);
                    self.way_ends(&mut w)
                }
                if !full {
                    self.way(&w);
                    self.block(o);
                    self.way_ends(&mut w)
                }
                self.meet(w, e.line)
            }
            TS::Take(e, binds) => {
                let p = self.place(e);
                let Ty::Struct(id, a) = self.ty(e) else { unreachable!() };
                let types: Vec<Ty> = self.f.cx.structs[id].fields.iter().map(|f| self.f.res(&subst(&f.1, &a))).collect();
                self.names(&p, binds, None, &types, true, e.line)
            }
            TS::Break => {
                self.turn_over();
                let c = std::mem::take(&mut self.cur);
                self.turns.last_mut().unwrap().out.extend(c)
            }
            TS::Continue => {
                self.again()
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
            self.ev(Do::Change(p, matches!(e.k, TEK::Bin(BinOp::Add, ..))), l.line);
            return;
        }
        let v = self.whole(e);
        let p = self.place(l);
        self.ev(Do::Put(p, v), l.line);
    }
}
