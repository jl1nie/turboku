//! Whether the machine reads what the rules think it reads, at the same moment: only for the tests (`ku::order`).
//!
//! The rules look at the events of `trace`, the machine does what `sema` has lowered. Both come from the same tree,
//! but each on its own way. So each statement is gone over on both ways. The calls of functions cut it into pieces,
//! and what the machine reads in a piece has to be read there by an event as well: an address or a check that comes
//! early, or a value that comes late, is told. Only what a call could change counts, not what is in a register.
use super::trace::{Do, Part, Place, Root, Step, Trace, Who, piece};
use crate::ir::{Base, Ex, K, Op, S, SIG, V};
use crate::sema::{FnCx, TEK, TS, Ty, subst};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};

// What was found: the function, the line and what does not fit.
thread_local! { static OUT: RefCell<Option<BTreeSet<(String, u32, String)>>> = const { RefCell::new(None) }; }
thread_local! { static NAME: RefCell<String> = const { RefCell::new(String::new()) }; }
pub(crate) fn show<T>(f: impl FnOnce() -> T) -> (T, Vec<String>) {
    OUT.set(Some(BTreeSet::new()));
    let r = f();
    (r, OUT.take().unwrap().into_iter().map(|(f, l, t)| format!("{l}: {f}: {t}")).collect())
}
/// Which function this is.
pub(crate) fn of(name: &str) {
    NAME.with_borrow_mut(|n| *n = name.into())
}
pub(crate) fn wanted() -> bool {
    OUT.with_borrow(|o| o.is_some())
}
/// Something in memory: a variable or a global, and whether it is behind a reference, slice or pointer in there.
type At = (Root, bool);
/// Who is called: a function, or a value.
type Calls = Vec<Option<usize>>;
/// What is read before the first call, between it and the second one, and so on.
#[derive(Default)]
struct Side {
    calls: Calls,
    reads: Vec<BTreeSet<At>>,
    /// Lists: where it is looked how many are in there, and where what is in there is used.
    counts: Vec<(usize, At)>,
    uses: Vec<(usize, At)>,
    /// For the events: a part of a list that has a name from here to there.
    held: Vec<(usize, usize, At)>,
}
impl Side {
    fn read(&mut self, a: At) {
        let n = self.calls.len();
        self.reads.resize_with(self.reads.len().max(n + 1), BTreeSet::new);
        self.reads[n].insert(a);
    }
    /// Without the calls that `leave` says are only on this side; it gets the call, and how many have been kept.
    fn without(self, leave: impl Fn(&Option<usize>, usize) -> bool) -> Side {
        let mut new = Side::default();
        let mut reads = self.reads.into_iter();
        // The piece that each piece is a part of now.
        let mut now = vec![];
        for c in self.calls.iter().map(Some).chain([None]) {
            now.push(new.calls.len());
            reads.next().into_iter().flatten().for_each(|a| new.read(a));
            if let Some(c) = c && !leave(c, new.calls.len()) {
                new.calls.push(*c)
            }
        }
        new.counts = self.counts.into_iter().map(|(n, a)| (now[n], a)).collect();
        new.uses = self.uses.into_iter().map(|(n, a)| (now[n], a)).collect();
        new.held = self.held.into_iter().map(|(n, m, a)| (now[n], now[m], a)).collect();
        new
    }
    fn at(&self, n: usize, a: &At) -> bool {
        self.reads.get(n).is_some_and(|r| r.contains(a))
    }
}
/// Something in memory, as the machine finds it.
#[derive(Clone, Debug)]
struct Spot {
    at: At,
    /// What the address is one of, and how far into it, if that is known.
    ty: Option<(Ty, u32)>,
}
/// What is at an address in a type.
enum Is {
    /// How many are in a list.
    Count,
    /// Something else, and whether it is an element of a list.
    Is(Ty, bool),
}
/// The machine.
struct Machine<'a, 'b> {
    f: &'a FnCx<'b>,
    /// Where the addresses in variables of the compiler lead.
    leads: HashMap<V, Option<Spot>>,
    side: Side,
}
impl Machine<'_, '_> {
    fn var(&self, v: V, off: u32) -> Spot {
        Spot { at: (Root::Var(v), false), ty: Some((self.f.res(&self.f.vars[v].ty), off)) }
    }
    /// What lies at this address.
    fn spot(&self, a: &Ex) -> Option<Spot> {
        if let Some((v, off)) = self.f.at_home(a) {
            return Some(self.var(v, off));
        }
        match &a.k {
            K::Addr(Base::Local(v), o) => (*v < self.f.vars.len()).then(|| self.var(*v, *o as u32)),
            K::Addr(Base::Global(g), o) => self.f.cx.globals[*g].2.then(|| Spot { at: (Root::Global(*g), false), ty: Some((self.f.cx.globals[*g].1.clone(), *o as u32)) }),
            K::Local(v) => match self.f.of_pair(*v) {
                Some(x) => Some(self.led(self.var(x, 0))),
                None if *v < self.f.vars.len() => Some(if self.f.by_address(*v) { self.var(*v, 0) } else { self.led(self.var(*v, 0)) }),
                None => self.leads.get(v).cloned().flatten(),
            },
            K::Load(a) => self.spot(a).map(|s| self.led(s)),
            K::Elem { base, .. } => self.spot(base),
            K::Bin(Op::Add, a, b) if let K::Int(o) = b.k => self.spot(a).map(|s| Spot { ty: s.ty.map(|(t, n)| (t, n.wrapping_add(o as u32))), ..s }),
            K::Bin(Op::Add | Op::Sub, a, b) => self.spot(a).or_else(|| self.spot(b)),
            K::Addr(..) | K::Int(_) | K::Bin(..) | K::Neg(_) | K::Com(_) | K::Zext(_) | K::Sext(_) | K::Lo(_) | K::Hi(_) | K::Call(..) | K::Cmp(..) | K::And(..) | K::Or(..) | K::Not(_) => None,
        }
    }
    /// Where the reference, slice or pointer leads that is there.
    fn led(&self, s: Spot) -> Spot {
        let ty = if let Some(Is::Is(Ty::Lent(t, _) | Ty::Slice(t, _) | Ty::Ptr(t) | Ty::Ref(t), _)) = self.is(&s) { Some((self.f.res(&t), 0)) } else { None };
        Spot { at: (s.at.0, true), ty }
    }
    fn is(&self, s: &Spot) -> Option<Is> {
        let (mut ty, mut off) = s.ty.clone()?;
        let cx = &self.f.cx;
        let mut inside = false;
        loop {
            ty = self.f.res(&ty);
            ty = match &ty {
                Ty::List(n, t) => {
                    let count = if *n < 256 { 1 } else { 2 };
                    if off < count {
                        return Some(Is::Count);
                    }
                    inside = true;
                    off = (off - count) % cx.size(t, 0).ok()?.max(1);
                    (**t).clone()
                }
                Ty::Arr(_, t) => {
                    off %= cx.size(t, 0).ok()?.max(1);
                    (**t).clone()
                }
                Ty::Struct(i, a) => {
                    let at = cx.layout(&ty, None, 0).ok()?.0;
                    let n = at.iter().rposition(|o| *o <= off)?;
                    off -= at[n];
                    subst(&cx.structs[*i].fields[n].1, a)
                }
                _ => return Some(Is::Is(ty, inside)),
            }
        }
    }
    /// An address that is worked out, or memory that is read or written there.
    fn used(&mut self, a: &Ex, read: bool) {
        let Some(s) = self.spot(a) else { return };
        let n = self.side.calls.len();
        match self.is(&s) {
            Some(Is::Count) if read => self.side.counts.push((n, s.at)),
            Some(Is::Is(_, true)) => self.side.uses.push((n, s.at)),
            _ => (),
        }
        // Where the variables around a closure are is nothing that the source knows.
        if read && !matches!(s.at.0, Root::Var(v) if self.f.vars[v].name == ".env") {
            self.side.read(s.at)
        }
    }
    /// Calls are made first, and memory is read then (`FnCx::hold`).
    fn value(&mut self, e: &Ex) {
        self.calls(e);
        self.reads(e)
    }
    fn calls(&mut self, e: &Ex) {
        match &e.k {
            K::Call(f, args) => self.call(*f, args),
            // One side after the other.
            K::And(a, b) | K::Or(a, b) => {
                self.value(a);
                self.value(b)
            }
            _ => e.kids().into_iter().for_each(|k| self.calls(k)),
        }
    }
    fn reads(&mut self, e: &Ex) {
        if let K::Call(..) | K::And(..) | K::Or(..) = e.k {
            return;
        }
        match &e.k {
            K::Load(a) => self.used(a, true),
            K::Addr(..) | K::Elem { .. } | K::Bin(Op::Add, ..) => self.used(e, false),
            _ => (),
        }
        e.kids().into_iter().for_each(|k| self.reads(k))
    }
    fn call(&mut self, f: usize, args: &[Ex]) {
        args.iter().for_each(|a| self.calls(a));
        args.iter().for_each(|a| self.reads(a));
        let to = if f < SIG { Some(f) } else { None };
        if to.is_none() && args.iter().any(|a| matches!(a.k, K::Addr(Base::Help(_), _))) {
            return;
        }
        self.side.calls.push(to)
    }
    fn all(&mut self, b: &[S]) {
        b.iter().for_each(|s| self.does(s))
    }
    fn does(&mut self, s: &S) {
        match s {
            S::Set(v, e) => {
                self.value(e);
                if *v >= self.f.vars.len() {
                    let at = self.spot(e);
                    self.leads.insert(*v, at);
                }
            }
            S::Store(a, e) => {
                self.calls(a);
                self.calls(e);
                self.reads(a);
                self.reads(e);
                self.used(a, false)
            }
            S::Expr(e) => self.value(e),
            S::If(c, a, b) => {
                self.value(c);
                self.all(a);
                self.all(b)
            }
            S::Loop(l) => {
                l.top.iter().for_each(|c| self.value(c));
                self.all(&l.body);
                self.all(&l.step);
                l.bot.iter().for_each(|c| self.value(c))
            }
            S::Switch(e, arms, o, _) => {
                self.value(e);
                arms.iter().for_each(|a| self.all(&a.1));
                self.all(o)
            }
            S::Ret(e) => e.iter().for_each(|e| self.value(e)),
            S::RetE(t, x) => std::iter::once(t).chain(x).for_each(|e| self.value(e)),
            S::CallE(f, args, ..) => self.call(*f, args),
            S::Wide(_, _, _, e) => e.iter().for_each(|e| self.value(e)),
            S::Break | S::Continue => (),
        }
    }
}
/// The events.
struct Events<'a> {
    t: &'a Trace,
    /// How many variables there are; behind them are values on their way.
    vars: usize,
    made: HashMap<V, Vec<Part>>,
    /// Where a value on its way was made, and where it is used last.
    from: HashMap<V, (usize, usize)>,
    side: Side,
}
impl Events<'_> {
    fn last(&mut self, v: V) {
        let n = self.side.calls.len();
        if let Some(x) = self.from.get_mut(&v) {
            x.1 = n
        }
    }
    fn part(&mut self, p: &Part, to: Option<V>) {
        match p {
            // The address of something whole is there without a look at it.
            Part::Lend(p, true) if !p.way.iter().any(|w| matches!(w.0, Step::To | Step::Elem)) => (),
            Part::Take(p) | Part::Lend(p, _) => self.place(p, false),
            // A closure gets where they are, and reads nothing yet.
            Part::Uses(..) | Part::New | Part::Code(_) => (),
        }
        if let Some(v) = to && v >= self.vars {
            self.made.entry(v).or_default().push(p.clone())
        }
    }
    fn place(&mut self, p: &Place, behind: bool) {
        if let Root::Var(v) = p.root {
            self.last(v)
        }
        let through = behind || p.way.iter().any(|w| w.0 == Step::To);
        match p.root {
            Root::Var(v) if v >= self.vars => {
                if through {
                    for m in self.made.get(&v).cloned().unwrap_or_default() {
                        match m {
                            Part::Lend(q, _) => self.place(&q, p.way.iter().filter(|w| w.0 == Step::To).count() > 1),
                            Part::Take(q) | Part::Uses(q, _) => self.place(&q, true),
                            Part::New | Part::Code(_) => (),
                        }
                    }
                }
            }
            r => {
                self.side.read((r, false));
                if through {
                    self.side.read((r, true))
                }
            }
        }
    }
    fn all(&mut self) {
        for e in &self.t.evs {
            match &e.what {
                Do::Def(v, parts) => {
                    parts.iter().for_each(|p| self.part(p, Some(*v)));
                    let n = self.side.calls.len();
                    self.from.insert(*v, (n, n));
                }
                Do::Open(p, names, _) => {
                    self.place(p, false);
                    names.iter().for_each(|n| self.part(&n.1, Some(n.0)))
                }
                Do::Look(p, behind) => self.place(p, *behind),
                Do::Put(p, _) | Do::Swap(_, p, _) | Do::Fill(p, _) | Do::Aim(p) | Do::Tag(p) | Do::Change(p) => self.place(p, false),
                Do::Call(_, w, args) => {
                    args.iter().for_each(|a| self.last(a.0));
                    self.side.calls.push(if let Who::Fn(f) = w { Some(*f) } else { None })
                }
                Do::Join | Do::Either | Do::Head | Do::Out(_) | Do::Begin(_) | Do::Drop(_) | Do::End(_) | Do::Turn(_) | Do::Fail(_) | Do::Return(_) | Do::Point(_) => (),
            }
        }
        for (v, (a, b)) in &self.from {
            for p in self.made.get(v).into_iter().flatten() {
                if let Part::Lend(p, _) = p && p.way.iter().any(|w| w.0 == Step::Elem) {
                    self.side.held.push((*a, *b, (p.root, p.way.iter().any(|w| w.0 == Step::To))))
                }
            }
        }
    }
}
/// Whether there is a `for` in it that has no turn: the machine leaves it out. What is around it is looked at piece by piece.
fn idle(s: &TS) -> bool {
    let all = |b: &[TS]| b.iter().any(idle);
    match s {
        TS::For(_, a, b, body) => matches!((&a.k, &b.k), (TEK::Int(a), TEK::Int(b)) if a >= b) || all(body),
        TS::If(_, a, b) => all(a) || all(b),
        TS::While(_, b) | TS::Loop(b, _) | TS::Each(_, _, _, _, b) => all(b),
        TS::Steps(_, _, a, b) => all(a) || all(b),
        TS::Match(_, arms, o, _) => arms.iter().any(|a| all(&a.1)) || all(o),
        TS::MatchE(_, arms, o, _) => arms.iter().any(|a| all(&a.2)) || all(o),
        TS::Update(..) | TS::Init(..) | TS::Set(..) | TS::Expr(_) | TS::Break | TS::Continue | TS::Return(_) | TS::Take(..) | TS::Never | TS::Fail | TS::Decl(_) | TS::End(_) | TS::Point(_) => false,
    }
}
/// `made`: what the statement has become.
pub(crate) fn compare(f: &FnCx, s: &TS, made: &[S]) {
    if idle(s) {
        return;
    }
    let mut m = Machine { f, leads: HashMap::new(), side: Side::default() };
    m.all(made);
    let t = piece(f, s);
    let mut e = Events { t: &t, vars: f.vars.len(), made: HashMap::new(), from: HashMap::new(), side: Side::default() };
    e.all();
    let line = t.evs.iter().map(|e| e.line).find(|l| *l > 0).unwrap_or(0);
    let tell = |text: String| OUT.with_borrow_mut(|o| _ = o.as_mut().unwrap().insert((NAME.with_borrow(|n| n.clone()), line, text)));
    let e = e.side;
    // The events have no calls for what a `print` does.
    let print = |c: &Option<usize>| c.is_some_and(|c| ["con.", "fmt.", "str."].iter().any(|m| f.cx.fn_name(c).starts_with(m)));
    let m = m.side.without(|c, n| print(c) && e.calls.get(n) != Some(c));
    // `place op= value` has its place once, but the events have it again in the value.
    let calls = m.calls.clone();
    let e = e.without(|c, n| calls.get(n) != Some(c) && calls[..n.min(calls.len())].contains(c));
    if m.calls != e.calls {
        // The machine may ask for the other side first; each side was looked at by itself.
        let sorted = |c: &Calls| {
            let mut c: Calls = c.iter().filter(|c| !print(c)).copied().collect();
            c.sort();
            c
        };
        if matches!(s, TS::If(..) | TS::Match(..) | TS::MatchE(..) | TS::For(..) | TS::Each(..) | TS::Loop(..) | TS::While(..) | TS::Steps(..)) && sorted(&m.calls) == sorted(&e.calls) {
            return;
        }
        let show = |c: &Calls| c.iter().map(|f_| f_.map_or("a value".into(), |g| f.cx.fn_name(g))).collect::<Vec<_>>().join(", ");
        return tell(format!("CALLS the machine calls {}; the events {}", show(&m.calls), show(&e.calls)));
    }
    let mut bad: BTreeMap<At, Vec<usize>> = BTreeMap::new();
    for (n, r) in m.reads.iter().enumerate() {
        for a in r.iter().filter(|a| !e.at(n, a)) {
            bad.entry(*a).or_default().push(n)
        }
    }
    let name = |a: &At| match a.0 {
        Root::Var(v) => f.vars[v].name.clone(),
        Root::Global(g) => f.cx.globals[g].0.clone(),
    };
    // It was looked whether the element is there, a call comes, and then it is used.
    for (to, a) in &m.uses {
        let Some(from) = m.counts.iter().filter(|c| c.1 == *a && c.0 <= *to).map(|c| c.0).max().filter(|c| c < to) else { continue };
        if !e.held.iter().any(|h| h.2 == *a && h.0 <= from && h.1 >= *to) {
            tell(format!("HELD an element of {}'{}' is found behind {from} calls and used behind {to}: no event holds it", if a.1 { "what is behind " } else { "" }, name(a)))
        }
    }
    for (a, at) in bad {
        let name = name(&a);
        let there: Vec<usize> = (0..=m.calls.len()).filter(|n| e.at(*n, &a)).collect();
        let how = if there.is_empty() { "NEVER" } else if there.iter().all(|t| at.iter().all(|n| t > n)) { "EARLY" } else { "LATE" };
        tell(format!("{how} {}'{name}' is read behind {at:?} calls, by the events behind {there:?} of {}", if a.1 { "what is behind " } else { "" }, m.calls.len()))
    }
}
