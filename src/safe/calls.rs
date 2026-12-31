//! What a call does, asked in one form for everything: for views, for global variables and for marks. It is known only
//! with the whole program, so a function leaves here what it does itself and where it calls whom with which closures:
//! that is all that has to be kept of it.
//!
//! - `who` may be called: a function; any function that is a value somewhere in the program; the closures that get to
//!   a parameter `&fn`, also when they are handed on.
//! - `does`: what a function does with all that it calls, but for the calls of its own parameters `&fn`.
//! - `site`: what a call does: what those do that it calls, and the closures that it hands to them.
//! - `gives`: where a result leads (`shows` here).
use super::lend;
use super::origin::{Of, Spot};
use super::trace::{Root, Step};
use crate::Error;
use crate::ir::V;
use crate::sema::Cx;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;

/// The number of the n-th closure in a function: behind all that functions have.
pub(crate) fn inner(me: usize, n: usize) -> usize {
    1 << 40 | me << 16 | n
}
/// The function that it is in, for a closure.
pub(crate) fn outer(f: usize) -> usize {
    if f >> 40 == 0 { f } else { f >> 16 & 0xff_ffff }
}
/// Whom a call may reach.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub(crate) enum Callee {
    /// This function or closure.
    Fn(usize),
    /// Any that is a value.
    Value,
    /// What this parameter of the function or closure gets.
    Param(usize, V),
}
/// By which way a function gives something.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum By {
    Result,
    /// It puts it behind what it was lent, or, as a closure, into what is around it.
    Lent,
}
/// One thing that a function does.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Does {
    /// It changes a global variable, or what that leads to.
    Sets(Of),
    /// The variable only gets another value: what a slice led to before that stays as it was.
    Turns(Of),
    Reads(Of),
    /// It changes an enum somewhere: this one has one of that type.
    Strays(Of),
    /// It is one of those that an arena is named by: what gives the memory of nodes, or takes it back.
    Is(usize),
    /// It calls a parameter that is not its own: that of the function around the closure.
    Calls(usize, V),
}
/// A call: who is called, and for each argument which closures that hands on.
#[derive(Clone, PartialEq, Debug)]
pub(crate) struct Site {
    pub by: usize,
    pub who: Vec<Callee>,
    pub args: Vec<Vec<Callee>>,
    /// One that does not come back changes nothing for those who call this function.
    pub back: bool,
}
/// Something may lead to a global variable that something else is done with.
struct Late {
    file: Rc<str>,
    line: u32,
    text: String,
    a: Of,
    b: Of,
}
/// Something is used again behind a call, or lent to it.
pub(crate) struct Over {
    pub file: Rc<str>,
    pub line: u32,
    /// Without a name it is lent to the call itself.
    pub name: Option<String>,
    pub of: Of,
    /// It is lent to be changed: then the call may not even read it.
    pub change: bool,
    pub call: usize,
    /// Which argument of the call it is.
    pub arg: Option<usize>,
}
/// A `Shared`, or what leads into its node, that is used again after a mark went that was held when it was got.
pub(crate) struct Past {
    pub file: Rc<str>,
    pub line: u32,
    pub text: String,
    /// The type of the mark, by which calls it may have been made, and the global variables lent to those.
    pub of: usize,
    pub made: Vec<usize>,
    pub lent: Vec<usize>,
    /// It was made outside of the function: by any of them, then.
    pub any: bool,
    /// Which call got it, if it did not go by itself.
    pub by: Option<usize>,
    /// Whether it is what that call gets, too, that is used again.
    pub lent_too: bool,
    /// What gave the memory of the node, and of all that its fields lead to by their types.
    pub givers: Vec<usize>,
    /// It was given by this one: that may be a view of something else.
    pub shown: Option<(Callee, By)>,
}
#[derive(Default)]
pub(crate) struct Flows {
    /// What functions do themselves, by the numbers in `kinds`.
    own: HashMap<usize, BTreeSet<usize>>,
    kinds: Vec<Does>,
    known: HashMap<Does, usize>,
    sites: Vec<Site>,
    /// Where that leads what functions give, but for what they got.
    gives: HashMap<(usize, By), HashSet<Of>>,
    /// The parameters of functions and closures.
    params: HashMap<usize, Vec<V>>,
    /// Functions and closures that are values: somebody who has one may call it.
    values: BTreeSet<usize>,
    /// At which calls something that a parameter leads to is handed on, and as which argument.
    hands: HashMap<(usize, V), Vec<(usize, usize)>>,
    late: Vec<Late>,
    over: Vec<Over>,
    past: Vec<Past>,
    /// Functions in assembly and those that follow a pointer: nobody knows where what they give leads.
    pub raw: HashSet<usize>,
}
/// The same with all functions.
struct Known<'a> {
    w: &'a Flows,
    gets: HashMap<(usize, V), BTreeSet<usize>>,
    does: HashMap<usize, BTreeSet<usize>>,
}
/// What a call does with global variables, and which of those that arenas are named by it reaches.
#[derive(Default)]
struct Sum {
    sets: BTreeSet<usize>,
    turns: BTreeSet<usize>,
    reads: BTreeSet<usize>,
    strays: BTreeSet<usize>,
    is: BTreeSet<usize>,
}
impl Sum {
    fn changes(&self) -> BTreeSet<usize> {
        &self.sets | &self.turns
    }
}
impl Flows {
    pub fn late(&mut self, file: Rc<str>, line: u32, text: String, a: Of, b: Of) {
        self.late.push(Late { file, line, text, a, b })
    }
    pub fn over(&mut self, o: Over) {
        self.over.push(o)
    }
    pub fn hands(&mut self, me: usize, param: V, call: usize, arg: usize) {
        self.hands.entry((me, param)).or_default().push((call, arg))
    }
    pub fn past(&mut self, p: Past) {
        self.past.push(p)
    }
    pub fn gives(&mut self, f: usize, by: By, of: &Of) {
        self.gives.entry((f, by)).or_default().insert(of.clone());
    }
    pub fn params(&mut self, of: usize, p: Vec<V>) {
        self.params.insert(of, p);
    }
    /// This one is a value.
    pub fn value(&mut self, f: usize) {
        self.values.insert(f);
    }
    /// A call; gives its number.
    pub fn site(&mut self, s: Site) -> usize {
        for c in s.who.iter().chain(s.args.iter().flatten()) {
            if let Callee::Param(f, v) = c {
                self.kind(Does::Calls(*f, *v));
            }
        }
        self.sites.push(s);
        self.sites.len() - 1
    }
    fn kind(&mut self, d: Does) -> usize {
        *self.known.entry(d.clone()).or_insert_with(|| {
            self.kinds.push(d);
            self.kinds.len() - 1
        })
    }
    pub fn own(&mut self, by: usize, d: Does) {
        let n = self.kind(d);
        self.own.entry(by).or_default().insert(n);
    }
    pub fn does(&mut self, by: usize, of: &Of, change: bool, deep: bool) {
        let far = matches!(of, Of::Place(p) if p.way.contains(&Step::To));
        let of = whole(of);
        self.own(by, if !change { Does::Reads(of) } else if deep || far { Does::Sets(of) } else { Does::Turns(of) })
    }
    pub fn stray(&mut self, by: usize, p: Spot) {
        self.own(by, Does::Strays(whole(&Of::Place(p))))
    }
}
/// The global variable, whatever part of it that is.
fn whole(of: &Of) -> Of {
    if let Of::Place(p) = of { Of::Place(Spot { way: vec![], far: 0, more: false, ..p.clone() }) } else { of.clone() }
}
impl<'a> Known<'a> {
    fn new(w: &'a Flows) -> Self {
        let mut k = Known { w, gets: HashMap::new(), does: w.own.clone() };
        let mut more = true;
        while more {
            more = false;
            for s in &w.sites {
                for f in k.who(&s.who) {
                    let Some(p) = w.params.get(&f) else { continue };
                    for (p, a) in p.iter().zip(&s.args).filter(|a| !a.1.is_empty()) {
                        let new = k.who(a);
                        let old = k.gets.entry((f, *p)).or_default();
                        let n = old.len();
                        old.extend(new);
                        more |= old.len() != n
                    }
                }
            }
        }
        more = true;
        while more {
            more = false;
            for s in w.sites.iter().filter(|s| s.back) {
                // Who calls this one adds what it hands to it.
                let new: Vec<usize> = k.site(s).into_iter().filter(|d| !matches!(w.kinds[*d], Does::Calls(f, _) if f == s.by)).collect();
                let old = k.does.entry(s.by).or_default();
                let n = old.len();
                old.extend(new);
                more |= old.len() != n
            }
        }
        k
    }
    /// All functions and closures that these are.
    fn who(&self, l: &[Callee]) -> BTreeSet<usize> {
        l.iter().flat_map(|c| match c {
            Callee::Fn(f) => BTreeSet::from([*f]),
            Callee::Value => self.w.values.clone(),
            Callee::Param(f, v) => self.gets.get(&(*f, *v)).cloned().unwrap_or_default(),
        }).collect()
    }
    /// What a call does, but for the parameters that are called.
    fn site(&self, s: &Site) -> BTreeSet<usize> {
        let mut out = BTreeSet::new();
        for c in s.who.iter().chain(s.args.iter().flatten()) {
            match c {
                Callee::Fn(f) => out.extend(self.does.get(f).into_iter().flatten()),
                Callee::Value => out.extend(self.w.values.iter().filter_map(|f| self.does.get(f)).flatten()),
                Callee::Param(f, v) => out.extend(self.w.known.get(&Does::Calls(*f, *v))),
            }
        }
        out
    }
    /// What a call may do as long as it uses this argument. What is done by somebody who does not come back only
    /// counts for those that he got, too.
    fn during(&self, call: usize, arg: Option<usize>) -> BTreeSet<usize> {
        let mut out = self.site(&self.w.sites[call]);
        let (mut todo, mut seen) = (Vec::from_iter(arg.map(|a| (call, a))), HashSet::new());
        while let Some((c, a)) = todo.pop() {
            if !seen.insert((c, a)) {
                continue;
            }
            let s = &self.w.sites[c];
            if !s.back {
                out.extend(self.site(s))
            }
            for f in self.who(&s.who) {
                if let Some(p) = self.w.params.get(&f).and_then(|p| p.get(a)) {
                    todo.extend(self.w.hands.get(&(outer(f), *p)).into_iter().flatten())
                }
            }
        }
        out
    }
    /// All that may be done from a call on, whether somebody comes back or not.
    fn ever(&self, call: usize) -> BTreeSet<usize> {
        let of = |s: &Site| [&self.who(&s.who), &self.who(&s.args.concat())].into_iter().flatten().copied().collect::<Vec<_>>();
        let (mut out, mut todo, mut seen) = (BTreeSet::new(), of(&self.w.sites[call]), HashSet::new());
        while let Some(f) = todo.pop() {
            if seen.insert(f) {
                out.extend(self.w.own.get(&f).into_iter().flatten());
                todo.extend(self.w.sites.iter().filter(|s| s.by == f).flat_map(of))
            }
        }
        out
    }
    /// The same with those.
    fn sum(&self, of: BTreeSet<usize>) -> Sum {
        let (mut out, mut seen, mut todo) = (Sum::default(), of.clone(), Vec::from_iter(of));
        while let Some(d) = todo.pop() {
            match &self.w.kinds[d] {
                Does::Sets(of) => out.sets.extend(self.shows([of]).0),
                Does::Turns(of) => out.turns.extend(self.shows([of]).0),
                Does::Reads(of) => out.reads.extend(self.shows([of]).0),
                Does::Strays(of) => out.strays.extend(self.shows([of]).0),
                Does::Is(f) => _ = out.is.insert(*f),
                Does::Calls(f, v) => {
                    let all = self.gets.get(&(*f, *v)).into_iter().flatten().filter_map(|k| self.does.get(k)).flatten();
                    all.for_each(|d| if seen.insert(*d) { todo.push(*d) })
                }
            }
        }
        out
    }
    /// The global variables that these lead to, whether nobody knows, and whether it is something that stays: in a
    /// node, or where a global variable leads.
    fn shows<'b>(&self, of: impl IntoIterator<Item = &'b Of>) -> (BTreeSet<usize>, bool, bool) {
        let (mut out, mut raw, mut stays, mut seen) = (BTreeSet::new(), false, false, HashSet::new());
        let mut todo: Vec<Of> = of.into_iter().cloned().collect();
        while let Some(o) = todo.pop() {
            match &o {
                Of::Place(p) => {
                    if let Root::Global(g) = p.root {
                        out.insert(g);
                    }
                }
                Of::Given(c, by) => {
                    for f in self.who(&[*c]) {
                        if seen.insert((f, *by)) {
                            raw |= self.w.raw.contains(&f);
                            todo.extend(self.w.gives.get(&(f, *by)).into_iter().flatten().cloned())
                        }
                    }
                }
                Of::Stays => stays = true,
                Of::Raw => raw = true,
                Of::Caller(..) | Of::Held(..) => (),
            }
        }
        (out, raw, stays)
    }
}
/// What is wrong with views of global variables, and with what goes when a mark does.
pub(crate) fn check(cx: &Cx) -> Vec<Error> {
    let w = cx.safe.borrow();
    let mut out: Vec<Error> = vec![];
    let mut tell = |file: &Rc<str>, line: u32, msg: String| {
        if !out.iter().any(|e| e.line == line && e.file.as_ref() == Some(file)) {
            out.push(Error { line, msg, file: Some(file.clone()), more: vec![] })
        }
    };
    let k = Known::new(&w);
    let by_fn = |f: usize| k.sum(k.site(&Site { by: f, who: vec![Callee::Fn(f)], args: vec![], back: true }));
    let mut sums: HashMap<(usize, Option<usize>), Sum> = HashMap::new();
    for p in &w.past {
        let s = &cx.structs[p.of];
        // Who got it may have let what was made stay.
        // What it gets itself it may also use before it stops; nobody follows marks from call to call.
        if p.by.is_some_and(|c| !k.sum(if p.lent_too { k.ever(c) } else { k.site(&w.sites[c]) }).is.contains(&s.drop.unwrap())) {
            continue;
        }
        let mut arenas = by_fn(s.drop.unwrap()).changes();
        arenas.extend(&p.lent);
        p.made.iter().for_each(|c| arenas.extend(k.sum(k.site(&w.sites[*c])).changes()));
        // Memory that a function shows by a pointer of its own is up to that function.
        if p.shown.is_some_and(|(c, by)| !k.shows([&Of::Given(c, by)]).2) {
            continue;
        }
        if p.givers.iter().any(|g| { let all = by_fn(*g); all.is.contains(&s.room.unwrap()) && (p.any || !arenas.is_disjoint(&all.changes())) }) {
            tell(&p.file, p.line, p.text.clone())
        }
    }
    for l in &w.late {
        let ((a, raw, _), (b, too, _)) = (k.shows([&l.a]), k.shows([&l.b]));
        if raw && too || !a.is_disjoint(&b) {
            tell(&l.file, l.line, l.text.clone())
        }
    }
    for o in &w.over {
        let Sum { sets, turns, reads, strays, .. } = sums.entry((o.call, o.arg)).or_insert_with(|| k.sum(k.during(o.call, o.arg)));
        let there = k.shows([&o.of]).0;
        let behind = matches!(&o.of, Of::Place(p) if p.way.contains(&Step::To));
        let named = matches!(&o.of, Of::Place(p) if lend::inner(p));
        let (x, does, how) = match (there.iter().find(|g| sets.contains(g) || !behind && turns.contains(g) || named && strays.contains(g)), there.iter().find(|g| o.change && reads.contains(g))) {
            (Some(g), _) => (*g, "changes", "looks at that"),
            (None, Some(g)) => (*g, "looks at", "may change that"),
            (None, None) => continue,
        };
        // Whether that is what the function does, or what is handed to it.
        let site = &w.sites[o.call];
        let alone = k.sum(k.site(&Site { args: vec![], ..site.clone() }));
        let given = k.sum(site.args.iter().flatten().flat_map(|c| k.site(&Site { who: vec![*c], args: vec![], ..site.clone() })).collect());
        let call = match site.who[..] {
            _ if ![&alone.sets, &alone.turns, &alone.reads, &alone.strays].iter().any(|s| s.contains(&x)) && [&given.sets, &given.turns, &given.reads, &given.strays].iter().any(|s| s.contains(&x)) => "the closure".to_string(),
            [Callee::Fn(g)] if g >> 40 == 0 => format!("'{}'", cx.fn_name(g)),
            [Callee::Fn(_)] | [Callee::Param(..)] => "the closure".to_string(),
            _ => "a function that is a value".to_string(),
        };
        let x = &cx.globals[x].0;
        tell(&o.file, o.line, match &o.name {
            Some(n) => format!("{call} {does} '{x}', but {n} {how} and is used later"),
            None => format!("{call} {does} '{x}', but that is used by what is lent to it here"),
        })
    }
    out
}

thread_local!(pub static HEARD: std::cell::RefCell<Option<Vec<String>>> = const { std::cell::RefCell::new(None) });
/// Calls that nobody knows whom they reach, and calls and functions as values in what was made that `Flows` has not.
pub(crate) fn watch(cx: &Cx, funcs: &[crate::ir::Func], whose: &[usize], globals: &[crate::ir::Global]) {
    use crate::ir::{Base, Datum, K, SIG, S, each_ex, each_s};
    let w = cx.safe.borrow();
    let k = Known::new(&w);
    let main = funcs.iter().position(|f| f.name == "main" || f.name.ends_with(".main"));
    // Only what runs, and only what that hands on.
    let mut k = k;
    k.gets.clear();
    let mut runs: BTreeSet<usize> = main.into_iter().collect();
    let mut more = true;
    while more {
        more = false;
        for s in &w.sites {
            if !runs.contains(&s.by) {
                continue;
            }
            for f in k.who(&s.who) {
                more |= runs.insert(f);
                for (p, a) in w.params.get(&f).into_iter().flatten().zip(&s.args).filter(|a| !a.1.is_empty()) {
                    let new = k.who(a);
                    let old = k.gets.entry((f, *p)).or_default();
                    let n = old.len();
                    old.extend(new);
                    more |= old.len() != n
                }
            }
        }
    }
    let name = |f: usize| if f >> 40 == 0 { funcs.get(f).map_or("?".into(), |f| f.name.clone()) } else { format!("{}#{}", funcs[outer(f)].name, f & 0xffff) };
    let mut out = BTreeSet::new();
    for s in w.sites.iter().filter(|s| runs.contains(&s.by)) {
        for c in s.who.iter().chain(s.args.iter().flatten()).filter(|c| k.who(&[**c]).is_empty()) {
            out.insert(format!("{} {:?} in {}", "UNKNOWN", c, name(s.by)));
        }
        if s.who.is_empty() {
            out.insert(format!("NOBODY in {}", name(s.by)));
        }
    }
    let edges: HashSet<(usize, usize)> = w.sites.iter().flat_map(|s| s.who.iter().filter_map(|c| if let Callee::Fn(f) = c { Some((outer(s.by), *f)) } else { None })).collect();
    let through: HashSet<usize> = w.sites.iter().filter(|s| s.who.iter().any(|c| !matches!(c, Callee::Fn(f) if f >> 40 == 0))).map(|s| outer(s.by)).collect();
    let known: HashSet<usize> = w.values.iter().copied().chain(w.sites.iter().flat_map(|s| s.who.iter().chain(s.args.iter().flatten())).filter_map(|c| if let Callee::Fn(f) = c { Some(*f) } else { None })).collect();
    let n = funcs.len();
    for (i, f) in funcs.iter().chain(&cx.closures).enumerate() {
        let me = if i < n { i } else { whose[i - n] };
        let (mut calls, mut vals) = (vec![], vec![]);
        each_ex(&f.body, &mut |e| _ = e.any(&mut |e| {
            match &e.k {
                // These do not come back.
                K::Call(_, a) if matches!(a.last().map(|e| &e.k), Some(K::Addr(Base::Help(_), _))) => (),
                K::Call(g, _) => calls.push(*g),
                K::Addr(Base::Func(g), _) => vals.push(*g),
                _ => (),
            }
            false
        }));
        each_s(&f.body, &mut |s| if let S::CallE(g, a, ..) = s && !matches!(a.last().map(|e| &e.k), Some(K::Addr(Base::Help(_), _))) { calls.push(*g) });
        for g in calls {
            if g >= SIG && !through.contains(&me) {
                out.insert(format!("THROUGH in {}", name(me)));
            } else if g < n && !edges.contains(&(me, g)) {
                out.insert(format!("NOEDGE {} to {}", name(me), name(g)));
            }
        }
        for g in vals.into_iter().filter(|g| *g < n && !known.contains(g)) {
            out.insert(format!("NOVALUE {} in {}", name(g), name(me)));
        }
    }
    for g in globals {
        for d in g.init.iter().flatten() {
            if let Datum::Func(f) = d && *f < n && !known.contains(f) {
                out.insert(format!("NOVALUE {} in {}", name(*f), g.name));
            }
        }
    }
    HEARD.with_borrow_mut(|h| h.iter_mut().for_each(|h| h.extend(out.clone())));
}
