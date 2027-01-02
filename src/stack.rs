//! How much stack a finished program needs, and where it has to ask whether there is enough.
//! PROTOTYPE: KU_STACK=all|loop|back in the environment says how; nothing otherwise.
use crate::asm::{Arg, Ins, R, Sym};
use crate::text::Item;
use std::collections::{HashMap, HashSet, BTreeMap};

/// What an interrupt puts on the stack.
const HIT: i32 = 12;
#[derive(Default, Clone, Debug)]
pub struct Node {
    pub name: String,
    pub own: i32,
    /// Whom it calls, with how much on the stack (the address to come back to included).
    pub calls: BTreeMap<usize, i32>,
    /// The same for calls of functions that are values.
    pub values: Option<i32>,
    pub at: usize,
}
pub struct Graph { pub nodes: Vec<Node>, pub taken: HashSet<usize>, pub odd: Vec<String> }
fn size(m: u8) -> i32 { (0..8).filter(|b| m >> b & 1 != 0).map(|b| if b < 4 { 1 } else { 2 }).sum() }
/// `names`: the functions and routines. Places within them that are called are like functions too.
pub fn graph(items: &[Item], names: &[String]) -> Graph {
    let code_end = items.iter().position(|i| matches!(i, Item::Label(l) if l == "const.")).unwrap();
    let at: HashMap<&str, usize> = items.iter().enumerate().filter_map(|(n, i)| if let Item::Label(l) = i { Some((l.as_str(), n)) } else { None }).collect();
    let named: HashSet<usize> = names.iter().filter_map(|n| at.get(n.as_str()).copied()).filter(|n| *n < code_end).collect();
    // To which function a place belongs, for the names in jump tables.
    let mut scope = vec![""; code_end];
    let mut cur = "start";
    for n in 0..code_end {
        if let Item::Label(l) = &items[n] && named.contains(&n) { cur = l }
        scope[n] = cur
    }
    let mut ids: HashMap<usize, usize> = HashMap::new();
    let mut nodes: Vec<Node> = vec![];
    let mut odd = vec![];
    let mut todo = vec![];
    let mut id = |p: usize, nodes: &mut Vec<Node>, todo: &mut Vec<usize>| *ids.entry(p).or_insert_with(|| {
        nodes.push(Node { name: if let Item::Label(l) = &items[p] { l.clone() } else { "start".into() }, at: p, ..Node::default() });
        todo.push(nodes.len() - 1);
        nodes.len() - 1
    });
    id(0, &mut nodes, &mut todo);
    for n in names { if let Some(p) = at.get(n.as_str()).filter(|p| **p < code_end) { id(*p, &mut nodes, &mut todo); } }
    let mut taken = HashSet::new();
    for i in items {
        if let Item::Ins(i) = i
            && let Arg::ImmSym(Sym::Name(s), _) | Arg::Ext(Sym::Name(s), _) | Arg::IxSym(_, Sym::Name(s), _) | Arg::To(Sym::Name(s)) = &i.arg
            && !(i.is_branch() || matches!(i.op, "bsr" | "jsr" | "tail" | "jmp"))
            && let Some(p) = at.get(s.as_str()) && named.contains(p)
        {
            taken.insert(id(*p, &mut nodes, &mut todo));
        }
    }
    while let Some(k) = todo.pop() {
        let first = nodes[k].at;
        let mut deep: HashMap<usize, i32> = HashMap::new();
        let mut open = vec![(first, 0)];
        while let Some((mut p, mut d)) = open.pop() {
            loop {
                if p >= code_end || deep.get(&p).is_some_and(|o| *o >= d) { break }
                deep.insert(p, d);
                assert!(d < 60000, "{}", nodes[k].name);
                if p != first && named.contains(&p) {
                    // It runs on into the next one.
                    let c = id(p, &mut nodes, &mut todo);
                    let e = nodes[k].calls.entry(c).or_insert(0);
                    *e = d.max(*e);
                    break
                }
                let Item::Ins(i) = &items[p] else { p += 1; continue };
                let to = |s: &Sym| if let Sym::Name(n) = s { at.get(n.as_str()).copied() } else { None };
                match (i.op, &i.arg) {
                    ("pshs", Arg::Regs(m)) => d += size(*m),
                    ("puls", Arg::Regs(m)) => d -= size(*m),
                    ("leas", Arg::Ix(R::S, v)) => d -= v,
                    ("leas" | "lds", _) | ("tfr", Arg::Pair(_, R::S)) | ("exg", Arg::Pair(_, R::S) | Arg::Pair(R::S, _)) => odd.push(nodes[k].name.clone()),
                    ("swi" | "swi2" | "swi3", _) => nodes[k].own = nodes[k].own.max(d + HIT),
                    (_, Arg::Dec(R::S, n)) => d += *n as i32,
                    (_, Arg::Inc(R::S, n)) => d -= *n as i32,
                    _ => {}
                }
                nodes[k].own = nodes[k].own.max(d);
                if matches!(i.op, "bsr" | "jsr") {
                    nodes[k].own = nodes[k].own.max(d + 2);
                    match &i.arg {
                        Arg::To(s) | Arg::Ext(s, 0) if to(s).is_some() => {
                            let c = id(to(s).unwrap(), &mut nodes, &mut todo);
                            let e = nodes[k].calls.entry(c).or_insert(0);
                            *e = (d + 2).max(*e)
                        }
                        _ => nodes[k].values = nodes[k].values.max(Some(d + 2)),
                    }
                }
                if i.is_branch() || i.op == "tail" || i.op == "jmp" {
                    if let Arg::To(s) | Arg::Ext(s, 0) = &i.arg && let Some(t) = to(s) {
                        if named.contains(&t) {
                            let c = id(t, &mut nodes, &mut todo);
                            let e = nodes[k].calls.entry(c).or_insert(0);
                            *e = d.max(*e)
                        } else { open.push((t, d)) }
                    } else if !i.succ.is_empty() && i.op == "jmp" {
                        for l in &i.succ { open.push((at[format!("{}.{l}", scope[p]).as_str()], d)) }
                    } else { odd.push(format!("{}: {}", nodes[k].name, crate::asm::text(i))) }
                }
                if i.ends() { break }
                p += 1
            }
        }
    }
    odd.sort();
    odd.dedup();
    Graph { nodes, taken, odd }
}
/// Calls of values go to every function whose address is taken somewhere.
fn edges(g: &Graph) -> Vec<Vec<(usize, i32)>> {
    g.nodes.iter().map(|n| {
        let mut e: BTreeMap<usize, i32> = n.calls.clone();
        if let Some(d) = n.values { for t in &g.taken { let x = e.entry(*t).or_insert(0); *x = d.max(*x) } }
        e.into_iter().collect()
    }).collect()
}
/// The groups of functions that come back to each other, by Tarjan; `cut` ones are not entered.
fn groups(e: &[Vec<(usize, i32)>], cut: &HashSet<usize>) -> Vec<Vec<usize>> {
    struct T<'a> { e: &'a [Vec<(usize, i32)>], cut: &'a HashSet<usize>, n: usize, low: Vec<usize>, num: Vec<usize>, st: Vec<usize>, on: Vec<bool>, out: Vec<Vec<usize>> }
    fn go(t: &mut T, v: usize) {
        t.n += 1;
        t.num[v] = t.n;
        t.low[v] = t.n;
        t.st.push(v);
        t.on[v] = true;
        for i in 0..t.e[v].len() {
            let w = t.e[v][i].0;
            if t.cut.contains(&w) { continue }
            if t.num[w] == 0 { go(t, w); t.low[v] = t.low[v].min(t.low[w]) } else if t.on[w] { t.low[v] = t.low[v].min(t.num[w]) }
        }
        if t.low[v] == t.num[v] {
            let mut c = vec![];
            loop { let w = t.st.pop().unwrap(); t.on[w] = false; c.push(w); if w == v { break } }
            t.out.push(c)
        }
    }
    let k = e.len();
    let mut t = T { e, cut, n: 0, low: vec![0; k], num: vec![0; k], st: vec![], on: vec![false; k], out: vec![] };
    for v in 0..k { if t.num[v] == 0 { go(&mut t, v) } }
    t.out
}
/// The functions that ask, so that nobody comes back to itself with more on the stack unasked.
fn choose(e: &[Vec<(usize, i32)>]) -> HashSet<usize> {
    let mut cut = HashSet::new();
    loop {
        let mut more = false;
        for c in groups(e, &cut) {
            let inside: HashSet<usize> = c.iter().copied().collect();
            // Only what grows matters: a jump to itself with nothing on the stack is a loop.
            if !c.iter().any(|v| !cut.contains(v) && e[*v].iter().any(|(w, d)| *d > 0 && inside.contains(w) && !cut.contains(w))) { continue }
            // The one through which most ways go: in times out, within the group.
            let mut inn: HashMap<usize, usize> = HashMap::new();
            for v in &c { for (w, _) in &e[*v] { if inside.contains(w) { *inn.entry(*w).or_default() += 1 } } }
            // Itself first, when it calls itself: no other can do it.
            let own = |v: usize| e[v].iter().any(|(w, d)| *w == v && *d > 0);
            let best = c.iter().copied().max_by_key(|v| (own(*v), inn.get(v).copied().unwrap_or(0) * e[*v].iter().filter(|w| inside.contains(&w.0)).count(), usize::MAX - v)).unwrap();
            cut.insert(best);
            more = true
        }
        if !more { return cut }
    }
}
/// The most on the stack from there until somebody asks.
fn needs(g: &Graph, e: &[Vec<(usize, i32)>], ask: &HashSet<usize>, over: i32) -> Vec<i32> {
    let mut need: Vec<i32> = g.nodes.iter().map(|n| n.own).collect();
    loop {
        let mut same = true;
        for v in 0..e.len() {
            for (w, d) in &e[v] {
                let x = d + if ask.contains(w) { over } else { need[*w] };
                assert!(x < 100_000, "{} {}", g.nodes[v].name, g.nodes[*w].name);
                if x > need[v] { need[v] = x; same = false }
            }
        }
        if same { return need }
    }
}
pub fn put_in(items: &mut Vec<Item>, names: &mut Vec<String>, panic: &str) {
    let Ok(how) = std::env::var("KU_STACK") else { return };
    let g = graph(items, names);
    let e = edges(&g);
    let moving = names.iter().any(|n| n == "os.memory" || n == "heap.more" || n == "heap.first");
    let real = |v: usize| names.contains(&g.nodes[v].name) && !g.nodes[v].name.starts_with("__") && !["range.", "panic.", "over."].contains(&g.nodes[v].name.as_str());
    let round = choose(&e);
    let ask: HashSet<usize> = if how == "all" { (0..e.len()).filter(|v| real(*v)).collect() } else { round.clone() };
    let over = g.nodes.iter().position(|n| n.name == "panic.").map_or(40, |_| 40);
    let need = needs(&g, &e, &ask, over);
    let most = ask.iter().map(|v| need[*v]).chain([need[0]]).max().unwrap() + HIT;
    if std::env::var("KU_STACK_SAY").is_ok() {
        let mut l: Vec<_> = round.iter().map(|v| g.nodes[*v].name.as_str()).collect();
        l.sort();
        let n = needs(&g, &e, &round, over);
        eprintln!("STACK {} functions, {} by value, {} ask (of rounds: {}), from the start {}, most {}{}, odd: {:?}\n  {}", g.nodes.len(), g.taken.len(), ask.len(), round.len(), n[0], round.iter().map(|v| n[*v]).max().unwrap_or(0) + HIT, if moving { ", moving" } else { "" }, g.odd, l.join(" "));
    }
    if ask.is_empty() { return }
    let limit = format!("end.+{most}");
    let test = || if moving { Ins::new("cmps", Arg::Ext(Sym::Name("limit.".into()), 0)) } else { Ins::new("cmps", Arg::ImmSym(Sym::Name("end.".into()), most)) };
    let _ = limit;
    let mut places: Vec<usize> = ask.iter().map(|v| g.nodes[*v].at).collect();
    places.sort();
    let set: HashSet<usize> = places.into_iter().collect();
    let code_end = items.iter().position(|i| matches!(i, Item::Label(l) if l == "const.")).unwrap();
    // About how many bytes ago there was a jump to the end.
    let len = |i: &Item| match i { Item::Ins(i) if !matches!(i.arg, Arg::IxSym(..)) => crate::asm::encode(i, &|_| 0x4000).map_or(3, |e| e.0.len()), Item::Ins(_) => 4, _ => 0 };
    let old = std::mem::take(items);
    let (mut since, mut k) = (1000usize, 0);
    let near = !std::env::var("KU_STACK_FAR").is_ok();
    let back: HashMap<usize, ()> = if how == "back" { set.iter().map(|p| (*p, ())).collect() } else { HashMap::new() };
    for (n, i) in old.into_iter().enumerate() {
        if set.contains(&n) && back.is_empty() {
            let Item::Label(name) = &i else { panic!() };
            if near && since > 110 {
                k += 1;
                items.push(Item::Label(format!("over.{k}")));
                items.push(Item::Ins(Ins::new("bra", Arg::To(Sym::Name("over.".into())))));
                since = 3
            }
            let _ = name;
            items.push(i);
            items.push(Item::Ins(test()));
            items.push(Item::Ins(Ins::new("blo", Arg::To(Sym::Name(if near { format!("over.{k}") } else { "over.".into() })))));
            since += 6;
            continue
        }
        if n == code_end {
            items.push(Item::Label("over.".into()));
            names.pop();
            names.push("over.".into());
            names.push("const.".into());
            let msg: String = "stack overflow".bytes().map(|b| b.to_string()).collect::<Vec<_>>().join(",");
            items.extend(crate::text::parse(&format!("        leax ovtx.,pcr\n        lbra panic.\novtx.: fcb {msg},0\n"), "over.").unwrap());
            if !names.iter().any(|n| n == "panic.") {
                items.extend(crate::text::parse(panic, "panic.").unwrap());
                let k = names.len() - 1;
                names.insert(k, "panic.".into())
            }
            if moving { items.extend(crate::text::parse(&format!("limit.: fdb end.+{most}\n"), "over.").unwrap()) }
        }
        since += len(&i);
        items.push(i)
    }
}
