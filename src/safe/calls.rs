//! What a call does to global variables, and all calls behind it: that is known only with the whole program.
use super::marks::Made;
use super::lend;
use super::origin::{Of, Spot};
use super::trace::{Root, Step};
use crate::Error;
use crate::sema::Cx;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;

/// The number of the n-th closure in a function: behind all that functions have.
pub(crate) fn inner(me: usize, n: usize) -> usize {
    1 << 40 | me << 16 | n
}
/// Something may lead to a global variable that something else is done with.
struct Late {
    file: Rc<str>,
    line: u32,
    text: String,
    a: Vec<Of>,
    b: Vec<Of>,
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
    pub call: Option<usize>,
}
/// A `Shared` that is used again after a mark went that was held when it was got.
pub(crate) struct Past {
    pub file: Rc<str>,
    pub line: u32,
    pub text: String,
    /// The type of the mark, and how it may have been made.
    pub of: usize,
    pub made: Vec<Made>,
    /// Which function got it, if it did not go by itself.
    pub by: Option<Option<usize>>,
    /// What gave the memory of the node, and of all that its fields lead to by their types.
    pub givers: Vec<usize>,
}
#[derive(Default)]
pub(crate) struct Flows {
    /// By function: what it changes and what it reads by its name, whom it calls, and what its result may lead to.
    sets: HashMap<usize, HashSet<Of>>,
    /// Those that only get another value: what a slice led to before that stays as it was.
    turns: HashMap<usize, HashSet<Of>>,
    reads: HashMap<usize, HashSet<Of>>,
    /// Those that have an enum of a type that it changes somewhere.
    strays: HashMap<usize, HashSet<Of>>,
    calls: HashMap<usize, BTreeSet<Option<usize>>>,
    gives: HashMap<usize, HashSet<Of>>,
    /// What a call of a value may reach: functions and closures that are used as values. One that is only
    /// handed to a function is called there instead.
    pub values: BTreeSet<usize>,
    late: Vec<Late>,
    over: Vec<Over>,
    past: Vec<Past>,
    /// Functions in assembly and those that follow a pointer: nobody knows where what they give leads.
    pub raw: HashSet<usize>,
}
impl Flows {
    pub fn late(&mut self, file: Rc<str>, line: u32, text: String, a: Vec<Of>, b: Vec<Of>) {
        self.late.push(Late { file, line, text, a, b })
    }
    pub fn over(&mut self, o: Over) {
        self.over.push(o)
    }
    pub fn past(&mut self, p: Past) {
        self.past.push(p)
    }
    pub fn gives(&mut self, by: usize, of: &Of) {
        self.gives.entry(by).or_default().insert(of.clone());
    }
    pub fn does(&mut self, by: usize, of: &Of, change: bool, deep: bool) {
        let far = matches!(of, Of::Place(p) if p.way.contains(&Step::To));
        let of = if let Of::Place(p) = of { Of::Place(Spot { way: vec![], far: 0, more: false, ..p.clone() }) } else { of.clone() };
        let to = if !change {
            &mut self.reads
        } else if deep || far {
            &mut self.sets
        } else {
            &mut self.turns
        };
        to.entry(by).or_default().insert(of);
    }
    pub fn stray(&mut self, by: usize, p: Spot) {
        self.strays.entry(by).or_default().insert(Of::Place(p));
    }
    pub fn calls(&mut self, by: usize, who: Option<usize>) {
        self.calls.entry(by).or_default().insert(who);
    }
    fn who(&self, f: Option<usize>) -> Vec<usize> {
        f.map_or_else(|| self.values.iter().copied().collect(), |f| vec![f])
    }
    /// All that are called when this one is.
    fn reach(&self, f: Option<usize>) -> HashSet<usize> {
        let (mut seen, mut todo) = (HashSet::new(), self.who(f));
        while let Some(f) = todo.pop() {
            if seen.insert(f) {
                todo.extend(self.calls.get(&f).into_iter().flatten().flat_map(|c| self.who(*c)))
            }
        }
        seen
    }
    /// The global variables that these are, and whether nobody knows.
    fn globals<'a>(&self, of: impl IntoIterator<Item = &'a Of>) -> (BTreeSet<usize>, bool) {
        let (mut out, mut raw, mut seen) = (BTreeSet::new(), false, HashSet::new());
        let mut todo: Vec<Of> = of.into_iter().cloned().collect();
        while let Some(o) = todo.pop() {
            match &o {
                Of::Place(p) => {
                    if let Root::Global(g) = p.root {
                        out.insert(g);
                    }
                }
                Of::Given(f) => {
                    for f in self.who(*f) {
                        if seen.insert(f) {
                            raw |= self.raw.contains(&f);
                            todo.extend(self.gives.get(&f).into_iter().flatten().cloned())
                        }
                    }
                }
                Of::Caller(..) | Of::Stays | Of::Held(..) => (),
            }
        }
        (out, raw)
    }
}
/// What is wrong with views of global variables.
pub(crate) fn check(cx: &Cx) -> Vec<Error> {
    let w = cx.safe.borrow();
    let mut out: Vec<Error> = vec![];
    let mut tell = |file: &Rc<str>, line: u32, msg: String| {
        if !out.iter().any(|e| e.line == line && e.file.as_ref() == Some(file)) {
            out.push(Error { line, msg, file: Some(file.clone()), more: vec![] })
        }
    };
    // What these change in the end.
    let sets = |all: &HashSet<usize>| -> BTreeSet<usize> {
        let of = |m: &HashMap<usize, HashSet<Of>>| w.globals(all.iter().filter_map(|f| m.get(f)).flatten()).0;
        &of(&w.sets) | &of(&w.turns)
    };
    for p in &w.past {
        let s = &cx.structs[p.of];
        let mut arenas = sets(&w.reach(s.drop));
        for (f, lent) in &p.made {
            arenas.extend(lent);
            arenas.extend(sets(&w.reach(*f)))
        }
        // Who got it may have let what was made stay.
        let back = p.by.is_none_or(|f| w.reach(f).contains(&s.drop.unwrap()));
        if back && p.givers.iter().any(|g| { let all = w.reach(Some(*g)); all.contains(&s.room.unwrap()) && !arenas.is_disjoint(&sets(&all)) }) {
            tell(&p.file, p.line, p.text.clone())
        }
    }
    for l in &w.late {
        let ((a, raw), (b, too)) = (w.globals(&l.a), w.globals(&l.b));
        if raw && too || !a.is_disjoint(&b) {
            tell(&l.file, l.line, l.text.clone())
        }
    }
    type Does = (BTreeSet<usize>, BTreeSet<usize>, BTreeSet<usize>, BTreeSet<usize>);
    let mut known: HashMap<Option<usize>, Does> = HashMap::new();
    for o in &w.over {
        let (sets, turns, reads, strays) = known.entry(o.call).or_insert_with(|| {
            let all = w.reach(o.call);
            let of = |m: &HashMap<usize, HashSet<Of>>| w.globals(all.iter().filter_map(|f| m.get(f)).flatten()).0;
            (of(&w.sets), of(&w.turns), of(&w.reads), of(&w.strays))
        });
        let there = w.globals([&o.of]).0;
        let behind = matches!(&o.of, Of::Place(p) if p.way.contains(&Step::To));
        let named = matches!(&o.of, Of::Place(p) if lend::inner(p));
        let (x, does, how) = match (there.iter().find(|g| sets.contains(g) || !behind && turns.contains(g) || named && strays.contains(g)), there.iter().find(|g| o.change && reads.contains(g))) {
            (Some(g), _) => (*g, "changes", "looks at that"),
            (None, Some(g)) => (*g, "looks at", "may change that"),
            (None, None) => continue,
        };
        let call = match o.call {
            Some(g) if g >> 40 != 0 => "the closure".to_string(),
            Some(g) => format!("'{}'", cx.fn_name(g)),
            None => "a function that is a value".to_string(),
        };
        let x = &cx.globals[x].0;
        tell(&o.file, o.line, match &o.name {
            Some(n) => format!("{call} {does} '{x}', but {n} {how} and is used later"),
            None => format!("{call} {does} '{x}', but that is used by what is lent to it here"),
        })
    }
    out
}
