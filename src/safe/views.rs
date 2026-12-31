//! The walk of the rules of docs/LANGUAGE.md 26 over the events of a function: backward to find who is used later,
//! forward to find what everybody looks at, and once more to ask the rules at each event.
use super::calls::{Flows, Over, inner};
use super::lend::Access;
use super::origin::{May, Of, Origin, Spot, State};
use super::marks;
use super::own::Plan;
use super::shown;
use super::trace::{Code, Do, Ev, Part, Place, Root, Trace, Who};
use super::types::{drops, views};
use crate::ir::V;
use crate::sema::{FnCx, Kind, Ty};
use std::cell::{RefCell, RefMut};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

pub(crate) struct View<'a, 'b> {
    pub o: Origin<'a, 'b>,
    /// The function, and what stands for this body among all that are called: a closure is one of its own.
    pub me: usize,
    pub id: usize,
    said: RefCell<HashSet<(u32, String)>>,
    /// Values on their way that are functions or closures: whoever gets one for a time calls it there.
    codes: HashMap<V, usize>,
    /// The event at which each variable began.
    begun: Vec<usize>,
    pub made: HashMap<V, Vec<marks::Made>>,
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
            Of::Given(Some(f)) => format!("what '{}' gave", self.o.f.cx.fn_name(*f)),
            Of::Given(None) => "what a function gave".to_string(),
            Of::Stays => "something global".to_string(),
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
/// The events of one body, asked for all rules of chapter 26.
pub(crate) fn check(f: &FnCx, t: &Trace, level: usize, me: usize, around: &[V], plan: &Plan) {
    let mut o = Origin::new(f, t, level);
    let n = t.evs.len();
    let gone = |i: usize| plan.bodies.get(level).map_or(&[][..], |b| &b[i].0);
    let held = |i: usize| plan.bodies.get(level).map_or(&[][..], |b| &b[i].1);
    o.marked = marks::marked(f, level);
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
    let mut next = HashSet::new();
    for i in (0..n).rev() {
        let after = behind(&live, i, &next);
        next = before(&o, i, after.clone());
        let to = if let Do::Put(Place { root: Root::Var(v), .. }, _) | Do::Swap(_, Place { root: Root::Var(v), .. }, _) = &t.evs[i].what { Some(*v) } else { None };
        let mut l: Vec<V> = next.iter().copied().chain(touched(&o, i, gone(i)).1).chain(to).filter(|v| !after.contains(v)).collect();
        l.sort();
        l.dedup();
        last[i] = l
    }
    // Forward: what everybody looks at.
    let mut has: HashMap<usize, State> = HashMap::from([(0, o.start(around))]);
    let next = |o: &mut Origin, has: &mut HashMap<usize, State>, i: usize, s: &mut State| -> bool {
        o.after(&t.evs[i], s, held(i), gone(i));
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
    let mut v = View { o, me, id: if level == 0 { me } else { inner(me, level - 1) }, said: RefCell::default(), codes: HashMap::new(), begun, made: HashMap::new() };
    v.functions();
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
        v.event(e, s, &later, &last[i], gone(i));
        next(&mut v.o, &mut has, i, s);
    }
}
impl View<'_, '_> {
    /// The functions that are values here. One that is only lent to a call is called there; any other may be
    /// called by whoever calls a value.
    fn functions(&mut self) {
        let mut codes: HashMap<V, Vec<usize>> = HashMap::new();
        let mut code = |v: V, p: &Part| if let Part::Code(c) = p {
            codes.entry(v).or_default().push(match c {
                Code::Fn(n) => *n,
                Code::Closure(n) => inner(self.me, *n),
            })
        };
        for e in &self.o.t.evs {
            match &e.what {
                Do::Def(v, parts) => parts.iter().for_each(|p| code(*v, p)),
                Do::Open(_, names, _) => names.iter().for_each(|(v, p)| code(*v, p)),
                Do::Join | Do::Either | Do::Head | Do::Out(_) | Do::Begin(_) | Do::Put(..) | Do::Swap(..) | Do::Fill(..) | Do::Look(..) | Do::Aim(_) | Do::Tag(_) | Do::Change(_)
                | Do::Call(..) | Do::Drop(_) | Do::End(_) | Do::Turn(_) | Do::Fail(_) | Do::Return(_) | Do::Point(_) => (),
            }
        }
        for (v, all) in codes {
            if v >= self.o.f.vars.len() && matches!(self.o.t.types[v], Ty::Clo(_)) && all.len() == 1 {
                self.codes.insert(v, all[0]);
            } else {
                self.flows().values.extend(all)
            }
        }
    }
    /// All rules at one event. `later` are those that are used behind it, but for who gets a new value here.
    /// `last` are those that are not used behind it any more.
    fn event(&self, e: &Ev, s: &State, later: &[V], last: &[V], gone: &[V]) {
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
            Do::Put(p, t) | Do::Swap(_, p, t) | Do::Fill(p, t) => self.stays(s, p, *t, e.line),
            Do::Call(r, who, args) => {
                let id = if let Who::Fn(f) = who { Some(*f) } else { None };
                let args: Vec<V> = args.iter().map(|a| a.0).collect();
                self.called(id, s, later, &args, e.line);
                for c in args.iter().filter_map(|a| self.codes.get(a)) {
                    self.called(Some(*c), s, later, &args, e.line)
                }
                self.twice(*r, id, s, later, e.line);
                self.passed(&args, id, s, later)
            }
            Do::End(v) | Do::Turn(v) | Do::Fail(v) => later.iter().for_each(|z| self.ends(v, &self.name(*z), &s[z])),
            Do::Return(Some(t)) => if let Some(h) = s.get(t) && self.leads(*t) { self.gives(h, e.line) },
        }
        self.back(e, s, later, gone);
        for (i, v) in gone.iter().enumerate() {
            let mut by = vec![];
            let looks = drops(self.o.f.cx, &self.o.t.types[*v], &mut by);
            let line = if e.line > 0 { e.line } else { self.o.f.vars[*v].line };
            // Those that are cleaned up after it use what is in them then.
            let after = gone[i + 1..].iter().filter(|w| drops(self.o.f.cx, &self.o.t.types[**w], &mut vec![]) && s.contains_key(w));
            let later: Vec<V> = later.iter().chain(after).copied().collect();
            by.into_iter().for_each(|d| self.called(Some(d), s, &later, &[], line));
            // Who cleans it up gets it as a whole, and may change what it leads to.
            if looks {
                let spot = Spot { root: Root::Var(*v), way: vec![], far: 0, more: false };
                let a = Access { spot, change: true, deep: true, by: 0, who: None, turns: vec![], away: false, stray: false };
                later.iter().for_each(|z| self.hit(&a, &self.name(*z), &s[z], line))
            }
            // What was cleaned up before it is gone, and at the end of a block all that began after it.
            if looks && let Some(h) = s.get(v) && !matches!(e.what, Do::Put(..)) {
                self.ends(&gone[..i], &self.name(*v), h);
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
                    if (*d as usize) < a.by && !matches!(of, Of::Caller(..) | Of::Stays | Of::Held(..)) {
                        w.does(self.id, of, a.change, true)
                    }
                }
            }
        }
    }
    fn called(&self, who: Option<usize>, s: &State, later: &[V], args: &[V], line: u32) {
        let cx = &self.o.f.cx;
        // One that does not come back changes nothing for those who call this function.
        if !who.is_some_and(|g| cx.never.contains(&g)) {
            self.flows().calls(self.id, who)
        }
        for (z, name) in later.iter().map(|z| (z, true)).chain(args.iter().filter(|a| self.leads(**a)).map(|a| (a, false))) {
            for (l, _, change) in s.get(z).into_iter().flatten() {
                let of = &self.o.loans[*l].of;
                if matches!(of, Of::Given(_)) || matches!(of, Of::Place(Spot { root: Root::Global(_), .. })) {
                    self.flows().over(Over { file: self.file(), line, name: name.then(|| self.name(*z)), of: of.clone(), change: *change == May::Change, call: who })
                }
            }
        }
    }
    /// Two ways to change something that functions gave, used by turns.
    fn twice(&self, r: V, who: Option<usize>, s: &State, later: &[V], line: u32) {
        if !self.leads(r) {
            return;
        }
        let solo = self.o.f.cx.solo(&self.o.t.types[r]);
        for z in later {
            for (l, _, change) in &s[z] {
                let loan = &self.o.loans[*l];
                if (*change == May::Change || solo) && loan.of == Of::Given(who) {
                    let text = format!("this may lead where {} from line {} leads, which is used later: one of them has to go first", self.name(*z), loan.line);
                    self.flows().late(self.file(), line, text, vec![loan.of.clone()], vec![Of::Given(who)])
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
    let none: [V; 0] = [];
    for (n, t) in t.iter().enumerate() {
        let around: Vec<V> = if n == 0 { none.to_vec() } else { f.clos[n - 1].caught.iter().map(|c| c.0).collect() };
        check(f, t, n, me, &around, plan)
    }
}
