//! Whether the stack is large enough. Only functions that come back to themselves can use more of it
//! than is known here, so of each such round one function asks, before it puts anything on the stack.
//! What all others need is worked out from the finished instructions, and is always left free.
//! IMPLEMENTATION.md tells more.
use crate::asm::{self, Arg, Ins, R, Sym};
use crate::project::Target;
use crate::text::{self, Item};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

/// What the machine puts there when an interrupt comes, and for a call of the system.
const ALL: i32 = 12;
/// What FIRQ puts there.
const FAST: i32 = 3;
/// The functions that interrupts start, if there are any.
#[derive(Default)]
pub struct Hits<'a> { pub irq: Option<&'a str>, pub firq: Option<&'a str> }

/// A function, or a place in a routine that is called like one.
#[derive(Default)]
struct Node {
    at: usize,
    /// The most that it has on the stack itself.
    own: i32,
    /// Whom it calls, and what is on the stack then, with the address to come back to.
    calls: BTreeMap<usize, i32>,
    /// The same for functions that are values.
    values: Option<i32>,
}
type Edges = Vec<Vec<(usize, i32)>>;
fn bytes(m: u8) -> i32 { (0..8).filter(|b| m >> b & 1 != 0).map(|b| if b < 4 { 1 } else { 2 }).sum() }

struct Graph<'a> {
    items: &'a [Item],
    places: HashMap<&'a str, usize>,
    /// Where functions and routines begin.
    starts: HashSet<usize>,
    /// The function that each item is in.
    inside: Vec<&'a str>,
    ids: HashMap<usize, usize>,
    nodes: Vec<Node>,
}
impl<'a> Graph<'a> {
    fn new(items: &'a [Item], names: &[String]) -> Graph<'a> {
        let places: HashMap<&str, usize> = items.iter().enumerate().filter_map(|(n, i)| if let Item::Label(l) = i { Some((l.as_str(), n)) } else { None }).collect();
        let starts: HashSet<usize> = names.iter().filter_map(|n| places.get(n.as_str()).copied()).collect();
        let mut now = "";
        let inside = items.iter().enumerate().map(|(n, i)| {
            if let Item::Label(l) = i && starts.contains(&n) { now = l }
            now
        }).collect();
        let mut g = Graph { items, places, starts, inside, ids: HashMap::new(), nodes: vec![] };
        for n in names { if let Some(p) = g.places.get(n.as_str()).copied() { g.id(p); } }
        // It makes new ones on the way.
        let mut n = 0;
        while n < g.nodes.len() {
            g.walk(n);
            n += 1
        }
        g
    }
    fn id(&mut self, at: usize) -> usize {
        *self.ids.entry(at).or_insert_with(|| {
            self.nodes.push(Node { at, ..Node::default() });
            self.nodes.len() - 1
        })
    }
    fn named(&self, n: &str) -> Option<usize> { self.ids.get(self.places.get(n)?).copied() }
    fn place(&self, a: &Arg) -> Option<usize> {
        if let Arg::To(Sym::Name(n)) | Arg::Ext(Sym::Name(n), 0) = a { self.places.get(n.as_str()).copied() } else { None }
    }
    fn calls(&mut self, n: usize, to: usize, deep: i32) {
        let c = self.id(to);
        let d = self.nodes[n].calls.entry(c).or_insert(0);
        *d = deep.max(*d)
    }
    /// All ways through one function.
    fn walk(&mut self, n: usize) {
        let first = self.nodes[n].at;
        let mut seen: HashMap<usize, i32> = HashMap::new();
        let mut open = vec![(first, 0)];
        while let Some((mut p, mut deep)) = open.pop() {
            while p < self.items.len() && seen.get(&p).is_none_or(|d| *d < deep) {
                seen.insert(p, deep);
                if p != first && self.starts.contains(&p) {
                    // It runs on into the next one.
                    self.calls(n, p, deep);
                    break
                }
                let Item::Ins(i) = &self.items[p] else { p += 1; continue };
                let mut most = deep;
                match (i.op, &i.arg) {
                    ("pshs", Arg::Regs(m)) => deep += bytes(*m),
                    ("puls", Arg::Regs(m)) => deep -= bytes(*m),
                    ("leas", Arg::Ix(R::S, v)) => deep -= v,
                    ("swi" | "swi2" | "swi3", _) => most += ALL,
                    (_, Arg::Dec(R::S, k)) => deep += *k as i32,
                    (_, Arg::Inc(R::S, k)) => deep -= *k as i32,
                    ("bsr" | "jsr", a) => {
                        most += 2;
                        match self.place(a) {
                            Some(t) => self.calls(n, t, deep + 2),
                            // A routine at a fixed address is not known here.
                            None if matches!(a, Arg::Imm(_) | Arg::Ext(Sym::Abs, _)) => {}
                            None => self.nodes[n].values = self.nodes[n].values.max(Some(deep + 2)),
                        }
                    }
                    (op, a) if i.is_branch() || matches!(op, "tail" | "jmp") => match self.place(a) {
                        Some(t) if self.starts.contains(&t) => self.calls(n, t, deep),
                        Some(t) => open.push((t, deep)),
                        // Nothing is left there of this one, and not where it was called: it goes back.
                        None if op == "jmp" && deep < 0 => {}
                        None if op == "jmp" && !i.succ.is_empty() => for l in &i.succ { open.push((self.places[format!("{}.{l}", self.inside[p]).as_str()], deep)) },
                        None if matches!(a, Arg::Imm(_) | Arg::Ext(Sym::Abs, _)) => {}
                        None => self.nodes[n].values = self.nodes[n].values.max(Some(deep)),
                    },
                    _ => {}
                }
                self.nodes[n].own = self.nodes[n].own.max(most).max(deep);
                // With `lds` the stack is somewhere else: who does that has seen to it.
                if i.ends() || matches!(i.op, "rti" | "lds") { break }
                p += 1
            }
        }
    }
    /// A call of a value may go to every function whose address is used for anything but a call.
    fn edges(&self, values: &[&str], hits: &Hits) -> Edges {
        let mut taken: BTreeSet<usize> = values.iter().filter_map(|n| self.named(n)).collect();
        for i in self.items {
            if let Item::Ins(i) = i
                && let Arg::ImmSym(Sym::Name(s), _) | Arg::Ext(Sym::Name(s), _) | Arg::IxSym(_, Sym::Name(s), _) | Arg::To(Sym::Name(s)) = &i.arg
                && !(i.is_branch() || matches!(i.op, "bsr" | "jsr" | "tail" | "jmp"))
                && let Some(k) = self.named(s)
                && self.starts.contains(&self.nodes[k].at)
                && ![hits.irq, hits.firq].contains(&Some(s))
            { taken.insert(k); }
        }
        self.nodes.iter().map(|n| {
            let mut e = n.calls.clone();
            if let Some(d) = n.values { for t in &taken { let x = e.entry(*t).or_insert(0); *x = d.max(*x) } }
            e.into_iter().collect()
        }).collect()
    }
}
/// The functions that come back to each other, in groups, when nobody gets into those in `cut`.
/// (Tarjan's way, without calls within calls: a program may have long chains of them.)
fn rounds(e: &Edges, cut: &BTreeSet<usize>) -> Vec<Vec<usize>> {
    let (mut num, mut low, mut on) = (vec![0; e.len()], vec![0; e.len()], vec![false; e.len()]);
    let (mut count, mut row, mut all) = (0, vec![], vec![]);
    for v in 0..e.len() {
        if num[v] != 0 { continue }
        let mut open = vec![(v, 0)];
        while let Some((v, k)) = open.pop() {
            if k == 0 {
                count += 1;
                (num[v], low[v], on[v]) = (count, count, true);
                row.push(v)
            } else {
                let w = e[v][k - 1].0;
                if on[w] && !cut.contains(&w) { low[v] = low[v].min(low[w]) }
            }
            if let Some((w, _)) = e[v].get(k) {
                open.push((v, k + 1));
                if num[*w] == 0 && !cut.contains(w) { open.push((*w, 0)) }
                continue
            }
            if low[v] == num[v] {
                let at = row.iter().position(|w| *w == v).unwrap();
                let group = row.split_off(at);
                for w in &group { on[*w] = false }
                all.push(group)
            }
        }
    }
    all
}
/// Who asks: then nobody comes back to itself with more on the stack than before, and nobody asked.
fn who(e: &Edges) -> BTreeSet<usize> {
    let mut ask = BTreeSet::new();
    loop {
        let mut more = false;
        for group in rounds(e, &ask) {
            let inside: BTreeSet<usize> = group.iter().copied().filter(|v| !ask.contains(v)).collect();
            let within = |v: usize| e[v].iter().filter(|w| inside.contains(&w.0));
            // A jump with nothing on the stack makes a loop and no more.
            if !inside.iter().any(|v| within(*v).any(|w| w.1 > 0)) { continue }
            let mut into: BTreeMap<usize, usize> = BTreeMap::new();
            for v in &inside { for (w, _) in within(*v) { *into.entry(*w).or_default() += 1 } }
            // One that calls itself has to. Else the one that most ways go through.
            let best = inside.iter().copied().max_by_key(|v| (within(*v).any(|w| w.0 == *v && w.1 > 0), into.get(v).copied().unwrap_or(0) * within(*v).count(), usize::MAX - v)).unwrap();
            ask.insert(best);
            more = true
        }
        if !more { return ask }
    }
}
/// The most that each puts on the stack until somebody asks, who needs `over` to say that there is no more.
fn needs(g: &Graph, e: &Edges, ask: &BTreeSet<usize>, over: i32) -> Vec<i32> {
    let mut need: Vec<i32> = g.nodes.iter().map(|n| n.own).collect();
    loop {
        let mut same = true;
        for v in 0..e.len() {
            for (w, d) in &e[v] {
                let n = d + if ask.contains(w) { over } else { need[*w] };
                if n > need[v] { (need[v], same) = (n, false) }
            }
        }
        if same { return need }
    }
}
/// What the program needs on the stack.
#[derive(Debug, Clone, Default, PartialEq)]
pub struct Need {
    /// From `main` on until somebody asks, and for interrupts.
    pub main: i32,
    /// The functions that ask, and how much each of them wants to see.
    pub ask: Vec<(String, i32)>,
}
/// Puts the questions in. `items` are functions and routines, `names` are theirs; `values`: functions whose
/// addresses are in variables. `bss`: how many bytes of variables there will be, and of what else is
/// behind the code. What `os.floor` and its like use is made here as well:
///
/// need.   what has to be free for the stack when the memory in use gets larger: then the first function
///         that asks goes on, but does not come back to itself often
/// asks.   what a function that asks wants to see above the end of that memory
/// limit.  a variable: where that is now, with `asks.` added
pub fn guard(items: &mut Vec<Item>, names: &mut Vec<String>, values: &[&str], hits: &Hits, panic: &str, target: &Target, rest: u32) -> Need {
    let uses = |items: &[Item], n: &str| items.iter().any(|i| matches!(i, Item::Ins(i) if matches!(&i.arg, Arg::Ext(Sym::Name(s), _) if s == n)));
    let moves = uses(items, "limit.");
    // What says that there is no more, for as long as it is not known whether anybody asks.
    let (code, count) = (items.len(), names.len());
    items.push(Item::Label("over.".into()));
    names.push("over.".into());
    items.extend(text::parse("
        leax full.,pcr
        lbra panic.
full.:  fcb 115,116,97,99,107,32,111,118,101,114,102,108,111,119,0
    ", "over.").unwrap());
    if !names.iter().any(|n| n == "panic.") {
        items.extend(text::parse(panic, "panic.").unwrap());
        names.push("panic.".into())
    }
    let g = Graph::new(items, names);
    let e = g.edges(values, hits);
    let ask = who(&e);
    let over = needs(&g, &e, &ask, 0)[g.named("over.").unwrap()];
    let need = needs(&g, &e, &ask, over);
    // What only an interrupt gets to is not interrupted again. It wants to see less, and the first time it has to.
    let get = |from: Vec<usize>| {
        let (mut all, mut open) = (BTreeSet::new(), from);
        while let Some(k) = open.pop() { if all.insert(k) { open.extend(e[k].iter().map(|w| w.0)) } }
        all
    };
    let handlers: Vec<usize> = [hits.irq, hits.firq].iter().flatten().filter_map(|n| g.named(n)).collect();
    let usual = if handlers.is_empty() { (0..e.len()).collect() } else { get(g.named("main").into_iter().collect()) };
    let first = ask.iter().filter(|k| !usual.contains(k)).map(|k| need[*k]).max().unwrap_or(0);
    let inside = needs(&g, &e, &ask, over.max(first));
    let of = |n: &str| g.named(n).map_or(0, |k| inside[k]);
    // An interrupt may come at any time; FIRQ also at the start of the other.
    let extra = ALL + hits.irq.map_or(0, of).max(hits.firq.map_or(0, |f| FAST + of(f)));
    let extra = if hits.irq.is_none() && let Some(f) = hits.firq { ALL.max(FAST + of(f)) } else { extra };
    let want = |k: usize| need[k] + if usual.contains(&k) { extra } else { 0 };
    let said = Need {
        main: g.named("main").map_or(0, |m| need[m] + 2 + extra),
        ask: ask.iter().map(|k| (if let Item::Label(l) = &items[g.nodes[*k].at] { l.clone() } else { unreachable!() }, want(*k))).collect(),
    };
    let most = said.ask.iter().map(|a| a.1).max().unwrap_or(0);
    // With as much as the first of them want to see where main gets to them.
    let first = g.named("main").map_or(0, |m| needs(&g, &e, &ask, over.max(most))[m] + 2);
    let asking: BTreeMap<usize, i32> = ask.iter().map(|k| (g.nodes[*k].at, want(*k))).collect();
    // The system leaves different places for the stack. Where that may be too little, main asks.
    let len = |i: &Item| match i {
        // As long as it can be.
        Item::Ins(i) if i.is_branch() || matches!(i.op, "bsr" | "tail") => 4,
        Item::Ins(Ins { arg: Arg::IxSym(..), .. }) => 4,
        Item::Ins(i) => asm::encode(i, &|_| 0x4000).map_or(4, |e| e.0.len()),
        Item::Skip(k) => *k,
        _ => 0,
    };
    let size: usize = items.iter().map(len).sum::<usize>() + asking.len() * 9 + 8;
    let main = said.main != 0 && target.org as u32 + size as u32 + rest + said.main as u32 > target.sure as u32;
    if ask.is_empty() && !main {
        items.truncate(code);
        names.truncate(count)
    }
    let test = |want: i32, main: bool| Item::Ins(if moves && !main { Ins::new("cmps", Arg::Ext(Sym::Name("limit.".into()), 0)) } else { Ins::new("cmps", Arg::ImmSym(Sym::Name("end.".into()), want)) });
    let to = |n: String| Item::Ins(Ins::new("blo", Arg::To(Sym::Name(n))));
    // A short branch is faster, so there are jumps to the end in between: how far the last one is.
    let (mut far, mut jumps) = (usize::MAX / 2, 0);
    let mut out = Vec::with_capacity(items.len() + 64);
    let mut before = main;
    for (n, i) in std::mem::take(items).into_iter().enumerate() {
        far += len(&i);
        if before && matches!(&i, Item::Ins(Ins { op: "bsr" | "jsr", arg: Arg::To(Sym::Name(s)), .. }) if s == "main") {
            before = false;
            out.extend([test(said.main, true), to("over.".into())])
        }
        let Some(want) = asking.get(&n) else { out.push(i); continue };
        if far > 110 {
            jumps += 1;
            far = 3;
            out.extend([Item::Label(format!("over.{jumps}")), Item::Ins(Ins::new("bra", Arg::To(Sym::Name("over.".into()))))])
        }
        far += 6;
        out.extend([i, test(*want, false), to(format!("over.{jumps}"))])
    }
    if moves {
        names.push("limit.".into());
        out.extend([Item::Label("limit.".into()), Item::Ins(Ins::new("fdb", Arg::To(Sym::Name(format!("end.+{most}")))))])
    }
    for (n, v) in [("need.", said.main.max(most).max(first)), ("asks.", most)] { out.push(Item::Equ(n.into(), v.to_string())) }
    *items = out;
    said
}
