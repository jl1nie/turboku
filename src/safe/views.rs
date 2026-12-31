//! The walk of the rules of docs/LANGUAGE.md 26 over the events of a function: backward to find who is used later,
//! forward to find what everybody looks at, and once more to ask the rules at each event.
use super::calls::{By, Callee, Does, Flows, Over, Site, inner};
use super::lend::Access;
use super::origin::{May, Of, Origin, Spot, State};
use super::marks;
use super::own::Plan;
use super::shown;
use super::trace::{Do, Ev, Part, Place, Root, Trace, Who};
use super::types::{drops, has_mark, puts, rooms, shares, views};
use super::who;
use crate::ir::V;
use crate::sema::{FnCx, Kind, Ty};
use std::cell::{RefCell, RefMut};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;

pub(crate) struct View<'a, 'b> {
    pub o: Origin<'a, 'b>,
    /// The function, and what stands for this body among all that are called: a closure is one of its own.
    pub me: usize,
    pub id: usize,
    said: RefCell<HashSet<(u32, String)>>,
    /// Who is called at each event that somebody gets to.
    pub runs: HashMap<usize, Vec<Run>>,
    /// The event at which each variable began.
    begun: Vec<usize>,
    pub made: HashMap<V, marks::Made>,
}
/// Somebody is called at an event: by a call, or because a variable is cleaned up. All that a call may do is asked for
/// both in one place.
#[derive(Clone)]
pub(crate) struct Run {
    pub site: usize,
    pub who: Who,
    pub args: Vec<V>,
    /// Where the result goes, or which variable is cleaned up.
    pub to: Goes,
}
#[derive(Clone, Copy)]
pub(crate) enum Goes {
    To(V),
    /// Which of those that are cleaned up at the event, counted from 0.
    Gone(usize),
}
impl View<'_, '_> {
    pub fn tell(&self, line: u32, text: String) {
        if self.said.borrow_mut().insert((line, text.clone())) {
            self.o.f.cx.view(line, text)
        }
    }
    pub fn flows(&self) -> RefMut<'_, Flows> {
        self.o.f.cx.safe.borrow_mut()
    }
    pub fn file(&self) -> Rc<str> {
        self.o.f.cx.file()
    }
    pub fn main(&self) -> bool {
        self.o.f.cx.roots.contains(&self.me)
    }
    /// Whether the rules look after what this leads to: who follows a pointer answers for it.
    pub fn leads(&self, v: V) -> bool {
        views(self.o.f.cx, &self.o.t.types[v])
    }
    pub fn name(&self, v: V) -> String {
        match self.o.f.vars.get(v) {
            Some(x) if matches!(x.kind, Kind::Named | Kind::Walks) => format!("'{}'", x.name.trim_end_matches("$p")),
            _ => "a value on its way".to_string(),
        }
    }
    pub fn spot(&self, p: &Spot) -> String {
        match p.root {
            Root::Global(g) => format!("'{}'", self.o.f.cx.globals[g].0),
            Root::Var(v) if p.far > 0 => format!("what {} leads to", self.name(v)),
            Root::Var(v) => self.name(v),
        }
    }
    pub fn what(&self, of: &Of) -> String {
        match of {
            Of::Place(p) => self.spot(p),
            Of::Caller(v, _) => format!("what {} leads to", self.name(*v)),
            Of::Given(Callee::Fn(f), By::Result) if f >> 40 == 0 => format!("what '{}' gave", self.o.f.cx.fn_name(*f)),
            Of::Given(Callee::Fn(f), By::Lent) if f >> 40 == 0 => format!("what '{}' put there", self.o.f.cx.fn_name(*f)),
            Of::Given(..) => "what a function gave".to_string(),
            Of::Stays | Of::Raw => "something global".to_string(),
            Of::Held(m, ..) => self.name(*m),
        }
    }
}
/// The variables whose values an event reads, and those that get a new one or none.
fn touched(o: &Origin, i: usize, gone: &[V]) -> (Vec<V>, Vec<V>) {
    let (mut used, mut new) = (vec![], vec![]);
    o.uses(&o.t.evs[i], &mut used, &mut new);
    // What cleans it up gets what is in it.
    used.extend(gone.iter().filter(|v| drops(o.f.cx, &o.t.types[**v], &mut vec![])));
    new.extend(gone);
    used.retain(|v| o.looks(*v));
    (used, new)
}
/// The variables by which a body gives something besides its result: parameters that lead to where a view or a `Shared`
/// can be put, and what is around a closure.
fn outs(f: &FnCx, level: usize, around: &[V]) -> Vec<V> {
    (0..f.vars.len()).filter(|v| {
        let t = f.res(&f.vars[*v].ty);
        let to = puts(f.cx, &t);
        f.vars[*v].param && f.vars[*v].level == level && to || around.contains(v) && (to || views(f.cx, &t) || shares(f.cx, &t))
    }).collect()
}
/// The events of one body, asked for all rules of chapter 26.
pub(crate) fn check(f: &FnCx, t: &Trace, codes: &[BTreeSet<Callee>], level: usize, me: usize, around: &[V], plan: &Plan) {
    let mut o = Origin::new(f, t, codes, level);
    let n = t.evs.len();
    let gone = |i: usize| plan.bodies.get(level).map_or(&[][..], |b| &b[i].0);
    let held = |i: usize| plan.bodies.get(level).map_or(&[][..], |b| &b[i].1);
    o.marks = marks::marks(f, level, around);
    o.marked = !o.marks.is_empty();
    o.outs = outs(f, level, around);
    // Those outside of the function are there all the time.
    let outside: Vec<V> = o.marks.iter().copied().filter(|v| f.vars[*v].level != level || matches!(t.types[*v], Ty::Lent(..))).collect();
    let mut from = vec![vec![]; n];
    for (i, e) in t.evs.iter().enumerate() {
        e.to.iter().for_each(|t| from[*t].push(i))
    }
    // Everything is only kept where ways meet or part: everywhere else it is what the event beside it left.
    let meets: Vec<bool> = (0..n).map(|i| i == 0 || from[i][..] != [i - 1] || t.evs[i - 1].to.len() > 1).collect();
    // Backward: who is used later, in as many walks as it takes.
    let mut live: HashMap<usize, HashSet<V>> = HashMap::new();
    let behind = |live: &HashMap<usize, HashSet<V>>, i: usize, next: &HashSet<V>| -> HashSet<V> {
        t.evs[i].to.iter().flat_map(|t| if meets[*t] { live.get(t) } else { Some(next) }).flatten().copied().collect()
    };
    let before = |o: &Origin, i: usize, mut l: HashSet<V>| -> HashSet<V> {
        let (used, new) = touched(o, i, gone(i));
        new.iter().for_each(|v| _ = l.remove(v));
        l.extend(used);
        l
    };
    let mut again = true;
    while again {
        again = false;
        let mut next = HashSet::new();
        for i in (0..n).rev() {
            next = before(&o, i, behind(&live, i, &next));
            if meets[i] && live.get(&i) != Some(&next) {
                live.insert(i, next.clone());
                again |= from[i].iter().any(|f| *f > i)
            }
        }
    }
    // Who is not used any more behind an event.
    let mut last: Vec<Vec<V>> = vec![vec![]; n];
    // Marks on their way while something else happens: those are held too.
    let mut flying: Vec<Vec<V>> = vec![vec![]; n];
    // Who may be given something by way of what is lent there, if it is used behind that.
    let mut to: Vec<Vec<V>> = vec![vec![]; n];
    let mut next = HashSet::new();
    for i in (0..n).rev() {
        let after = behind(&live, i, &next);
        next = before(&o, i, after.clone());
        if o.marked {
            flying[i] = next.iter().copied().filter(|v| *v >= f.vars.len() && after.contains(v) && has_mark(f.cx, &t.types[*v]).is_some()).collect()
        }
        if matches!(t.evs[i].what, Do::Call(..)) || !gone(i).is_empty() {
            to[i] = after.iter().copied().filter(|v| o.gets(*v)).collect()
        }
        let to = if let Do::Put(Place { root: Root::Var(v), .. }, _) | Do::Swap(_, Place { root: Root::Var(v), .. }, _) = &t.evs[i].what { Some(*v) } else { None };
        let mut l: Vec<V> = next.iter().copied().chain(touched(&o, i, gone(i)).1).chain(to).filter(|v| !after.contains(v)).collect();
        l.sort();
        l.dedup();
        last[i] = l
    }
    // Forward: what everybody looks at.
    let mut has: HashMap<usize, State> = HashMap::from([(0, o.start(around))]);
    let next = |o: &mut Origin, has: &mut HashMap<usize, State>, i: usize, s: &mut State| -> bool {
        o.after(&t.evs[i], s, &[held(i), &flying[i], &outside].concat(), gone(i), &to[i]);
        let mut again = false;
        for to in &t.evs[i].to {
            // Of who is not used any more nothing matters.
            if !meets[*to] {
                s.retain(|v, h| !h.is_empty() && !last[i].contains(v));
                break;
            }
            let new = s.iter().filter(|(v, h)| !h.is_empty() && live[to].contains(v));
            let mut more = !has.contains_key(to);
            let old = has.entry(*to).or_default();
            for (v, h) in new {
                let o = old.entry(*v).or_default();
                let k = o.len();
                o.extend(h.iter().copied());
                more |= o.len() != k
            }
            again |= more && *to <= i
        }
        again
    };
    let mut again = true;
    while again {
        again = false;
        let mut s = None;
        for i in 0..n {
            if meets[i] {
                s = has.get(&i).cloned()
            }
            if let Some(s) = &mut s {
                again |= next(&mut o, &mut has, i, s)
            }
        }
    }
    let mut begun = vec![0; f.vars.len()];
    for (i, e) in t.evs.iter().enumerate() {
        if let Do::Begin(v) = e.what {
            begun[v] = i
        }
    }
    let mut v = View { o, me, id: if level == 0 { me } else { inner(me, level - 1) }, said: RefCell::default(), runs: HashMap::new(), begun, made: HashMap::new() };
    v.calls(gone);
    v.makes();
    let mut names = shown::wanted().then(|| shown::body(&f.cx.fn_name(me), t, level, plan, |g| f.cx.fn_name(g).to_string()));
    let mut s = None;
    for (i, e) in t.evs.iter().enumerate() {
        if meets[i] {
            s = has.get(&i).cloned()
        }
        let Some(s) = &mut s else { continue };
        let new = touched(&v.o, i, gone(i)).1;
        let mut later: Vec<V> = s.keys().copied().filter(|v| !last[i].contains(v) && !new.contains(v)).collect();
        later.sort();
        if let Some(n) = &mut names {
            n.state(i, s, &v.o.loans, |g| f.cx.fn_name(g).to_string())
        }
        v.event(i, e, s, &later, &last[i], gone(i));
        next(&mut v.o, &mut has, i, s);
    }
}
impl View<'_, '_> {
    /// Who is called here.
    fn calls<'c>(&mut self, gone: impl Fn(usize) -> &'c [V]) {
        let (mut seen, mut todo) = (HashSet::from([0]), vec![0]);
        while let Some(i) = todo.pop() {
            todo.extend(self.o.t.evs[i].to.iter().filter(|t| seen.insert(**t)))
        }
        for (i, e) in self.o.t.evs.iter().enumerate().filter(|e| seen.contains(&e.0)) {
            let mut all: Vec<(Who, Vec<V>, Goes)> = if let Do::Call(r, who, args) = &e.what { vec![(*who, args.iter().map(|a| a.0).collect(), Goes::To(*r))] } else { vec![] };
            for (k, v) in gone(i).iter().enumerate() {
                let mut by = vec![];
                drops(self.o.f.cx, &self.o.t.types[*v], &mut by);
                all.extend(by.into_iter().map(|d| (Who::Fn(d), vec![*v], Goes::Gone(k))))
            }
            let runs = all.into_iter().map(|(who, args, to)| {
                let codes = args.iter().map(|a| self.o.codes[*a].iter().copied().collect()).collect();
                Run { site: self.site(self.o.who(who), codes), who, args, to }
            }).collect();
            self.runs.insert(i, runs);
        }
    }
    /// All that who is called may do to those that are used later, and to what it gets itself.
    fn run(&self, r: &Run, s: &State, later: &[V], line: u32) {
        self.called(r.site, s, later, &r.args, line);
        self.passed(&r.args, r.site, s, later);
        self.puts_on(s, r.who, &r.args)
    }
    fn site(&self, who: Vec<Callee>, args: Vec<Vec<Callee>>) -> usize {
        let back = !matches!(who[..], [Callee::Fn(g)] if self.o.f.cx.never.contains(&g));
        self.flows().site(Site { by: self.id, who, args, back })
    }
    /// All rules at one event. `later` are those that are used behind it, but for who gets a new value here.
    /// `last` are those that are not used behind it any more.
    fn event(&self, i: usize, e: &Ev, s: &State, later: &[V], last: &[V], gone: &[V]) {
        // What it gives is used behind it.
        let gives: Vec<V> = if let Do::Return(t) = &e.what { t.iter().chain(&self.o.outs).copied().filter(|v| s.contains_key(v)).collect() } else { vec![] };
        let later = &[later, &gives].concat()[..];
        let mut all = self.o.accesses(e);
        for i in 0..all.len() {
            let more = self.also(&all[i], s);
            all.extend(more);
            let more = self.strays(&all[i], s);
            all.extend(more)
        }
        for a in all {
            for z in later.iter().filter(|z| a.who != Some(**z)) {
                self.hit(&a, &self.name(*z), &s[z], e.line)
            }
            // What it gets may look at itself.
            if let Do::Put(p, t) | Do::Swap(_, p, t) = &e.what
                && let Root::Var(v) = p.root
                && !last.contains(&v)
                && let Some(h) = s.get(t)
            {
                self.hit(&a, &self.name(v), h, e.line)
            }
            self.does(&a, s)
        }
        match &e.what {
            Do::Join | Do::Either | Do::Head | Do::Out(_) | Do::Begin(_) | Do::Look(..) | Do::Aim(_) | Do::Tag(_) | Do::Change(_) | Do::Open(..) | Do::Drop(_) | Do::Return(None)
            | Do::Point(_) => (),
            Do::Def(v, parts) => self.together(s, *v, parts, e.line),
            Do::Put(p, t) | Do::Swap(_, p, t) => {
                self.stays(s, p, *t, e.line);
                self.puts(s, p, *t)
            }
            Do::Fill(p, t) => self.stays(s, p, *t, e.line),
            Do::Call(r, who, _) => {
                self.run(&self.runs[&i][0], s, later, e.line);
                self.twice(*r, &self.o.who(*who), s, later, e.line)
            }
            Do::End(v) | Do::Turn(v) | Do::Fail(v) => later.iter().for_each(|z| self.ends(v, &self.name(*z), &s[z])),
            Do::Return(Some(t)) => if let Some(h) = s.get(t) && self.leads(*t) { self.gives(h, e.line) },
        }
        self.back(s, later, gone);
        for (n, v) in gone.iter().enumerate() {
            let looks = drops(self.o.f.cx, &self.o.t.types[*v], &mut vec![]);
            let line = if e.line > 0 { e.line } else { self.o.f.vars[*v].line };
            // Those that are cleaned up after it use what is in them then.
            let after = gone[n + 1..].iter().filter(|w| drops(self.o.f.cx, &self.o.t.types[**w], &mut vec![]) && s.contains_key(w));
            let later: Vec<V> = later.iter().chain(after).copied().collect();
            self.runs[&i].iter().filter(|r| matches!(r.to, Goes::Gone(k) if k == n)).for_each(|r| self.run(r, s, &later, line));
            // Who cleans it up gets it as a whole, and may change what it leads to.
            if looks {
                let spot = Spot { root: Root::Var(*v), way: vec![], far: 0, more: false };
                let a = Access { spot, change: true, deep: true, by: 0, who: None, turns: vec![], away: false, stray: false };
                later.iter().for_each(|z| self.hit(&a, &self.name(*z), &s[z], line))
            }
            // What was cleaned up before it is gone, and at the end of a block all that began after it.
            if looks && let Some(h) = s.get(v) && !matches!(e.what, Do::Put(..)) {
                self.ends(&gone[..n], &self.name(*v), h);
                if let Do::End(of) = &e.what {
                    let young: Vec<V> = of.iter().copied().filter(|w| self.begun[*w] > self.begun[*v]).collect();
                    self.ends(&young, &self.name(*v), h)
                }
            }
        }
    }
    /// What a closure changes, nothing else that it uses may look at.
    fn together(&self, s: &State, to: V, parts: &[Part], line: u32) {
        for (i, p) in parts.iter().enumerate() {
            let Part::Uses(p, true) = p else { continue };
            for (j, q) in parts.iter().enumerate() {
                if let Part::Uses(Place { root: Root::Var(w), .. }, _) = q && i != j && let Some(h) = s.get(w) {
                    let a = Access { spot: self.o.spot(p), change: true, deep: true, by: 0, who: None, turns: vec![], away: false, stray: false };
                    self.hit(&a, &self.name(*w), h, line)
                }
            }
        }
        let _ = to;
    }
    /// What this function does with global variables, by their names or by what it has of them.
    fn does(&self, a: &Access, s: &State) {
        let mut w = self.flows();
        match a.spot.root {
            Root::Global(_) if a.stray => w.stray(self.id, a.spot.clone()),
            Root::Global(_) => w.does(self.id, &Of::Place(a.spot.clone()), a.change, a.deep),
            Root::Var(v) => {
                for (l, d, _) in s.get(&v).into_iter().flatten() {
                    let of = &self.o.loans[*l].of;
                    if (*d as usize) < a.by && !matches!(of, Of::Caller(..) | Of::Stays | Of::Raw | Of::Held(..)) {
                        w.does(self.id, of, a.change, true)
                    }
                }
            }
        }
    }
    /// Nobody who is used later, and nothing that is handed on, may have a loan that the call is against.
    fn called(&self, call: usize, s: &State, later: &[V], args: &[V], line: u32) {
        for (z, arg) in later.iter().map(|z| (z, None)).chain(args.iter().enumerate().map(|(i, a)| (a, Some(i)))) {
            for (l, _, change) in s.get(z).into_iter().flatten() {
                let of = &self.o.loans[*l].of;
                if let (Of::Caller(x, _), Some(i)) = (of, arg) {
                    self.flows().hands(self.me, *x, call, i)
                }
                if arg.is_some() && !self.leads(*z) {
                    continue;
                }
                if matches!(of, Of::Given(..)) || matches!(of, Of::Place(Spot { root: Root::Global(_), .. })) {
                    self.flows().over(Over { file: self.file(), line, name: arg.is_none().then(|| self.name(*z)), of: of.clone(), change: *change == May::Change, call, arg })
                }
            }
        }
    }
    /// Two ways to change something that functions gave, used by turns.
    fn twice(&self, r: V, who: &[Callee], s: &State, later: &[V], line: u32) {
        if !self.leads(r) {
            return;
        }
        let solo = self.o.f.cx.solo(&self.o.t.types[r]);
        for z in later {
            for (l, _, change) in &s[z] {
                let loan = &self.o.loans[*l];
                if (*change == May::Change || solo) && let Of::Given(c, By::Result) = loan.of && who.contains(&c) {
                    let text = format!("this may lead where {} from line {} leads, which is used later: one of them has to go first", self.name(*z), loan.line);
                    self.flows().late(self.file(), line, text, loan.of.clone(), loan.of.clone())
                }
            }
        }
    }
}
/// A function and the closures in it.
pub(crate) fn all(f: &FnCx, t: &[Trace], me: usize, plan: &Plan) {
    if f.cx.is_extern(me) || f.cx.follows.get() {
        f.cx.safe.borrow_mut().raw.insert(me);
    }
    if f.cx.is_extern(me) {
        return;
    }
    if rooms(f.cx).contains(&me) {
        f.cx.safe.borrow_mut().own(me, Does::Is(me))
    }
    let codes = who::codes(f, t, me);
    for (n, t) in t.iter().enumerate() {
        // As they are handed over: a closure also gets where the variables around it are, which nobody writes.
        let params = if n == 0 { (0..f.vars.len()).filter(|v| f.vars[*v].param && f.vars[*v].level == 0).collect() } else { f.clos[n - 1].params.clone() };
        f.cx.safe.borrow_mut().params(if n == 0 { me } else { inner(me, n - 1) }, params);
        let around: Vec<V> = if n == 0 { vec![] } else { f.clos[n - 1].caught.iter().map(|c| c.0).collect() };
        check(f, t, &codes[n], n, me, &around, plan)
    }
}
