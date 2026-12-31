//! What the rules saw, as text: for the tests, which compare it with what the ku version saw. The same answer by
//! another way would be a mistake that waits.
//!
//! A line for each event: `number line what values >where from here`; without the last if that is only the next
//! one. Variables, values on their way and global variables are counted as they first come up in the function. A
//! place is `v3.2-4.*.@`: the bytes of a field, where something leads, an element; `.1/0` is the first value of the
//! second variant.
use super::calls::{By, Callee};
use super::origin::{Got, Loan, May, Of, Spot, State};
use super::own::{Act, Plan};
use super::trace::{Code, Do, Part, Place, Root, Step, Trace, Who};
use crate::ir::V;
use std::cell::RefCell;
use std::fmt::Write;

thread_local! { static OUT: RefCell<Option<String>> = const { RefCell::new(None) }; }
/// All functions that this checks are shown. One that is gone over again is shown as it was the last time.
pub(crate) fn show<T>(f: impl FnOnce() -> T) -> (T, String) {
    OUT.set(Some(String::new()));
    let r = f();
    let mut all: Vec<(String, String)> = vec![];
    for l in OUT.take().unwrap().lines() {
        if l.starts_with("== ") {
            all.retain(|f| f.0 != l);
            all.push((l.to_string(), String::new()))
        }
        writeln!(all.last_mut().unwrap().1, "{l}").unwrap()
    }
    (r, all.into_iter().map(|f| f.1).collect())
}
pub(crate) fn wanted() -> bool {
    OUT.with_borrow(|o| o.is_some())
}
fn out(t: &str) {
    OUT.with_borrow_mut(|o| if let Some(o) = o { o.push_str(t) })
}
/// The numbers that things have here.
#[derive(Default)]
pub(crate) struct Names {
    vars: Vec<V>,
    globals: Vec<usize>,
    /// What was seen at the event before: the same is not said again.
    last: String,
}
fn number(l: &mut Vec<usize>, x: usize) -> usize {
    l.iter().position(|y| *y == x).unwrap_or_else(|| {
        l.push(x);
        l.len() - 1
    })
}
impl Names {
    fn v(&mut self, v: V) -> String {
        format!("v{}", number(&mut self.vars, v))
    }
    fn vs(&mut self, l: &[V]) -> String {
        l.iter().map(|v| self.v(*v)).collect::<Vec<_>>().join(" ")
    }
    fn root(&mut self, r: Root) -> String {
        match r {
            Root::Var(v) => self.v(v),
            Root::Global(g) => format!("g{}", number(&mut self.globals, g)),
        }
    }
    fn way(&mut self, r: Root, way: impl Iterator<Item = Step>) -> String {
        let mut t = self.root(r);
        for s in way {
            match s {
                Step::Part(a, b) => write!(t, ".{a}-{b}").unwrap(),
                Step::Elem => t += ".@",
                Step::To => t += ".*",
                Step::In(k, n) => write!(t, ".{k}/{n}").unwrap(),
            }
        }
        t
    }
    fn place(&mut self, p: &Place) -> String {
        self.way(p.root, p.way.iter().map(|w| w.0))
    }
    fn part(&mut self, p: &Part) -> String {
        match p {
            Part::Take(p) => self.place(p),
            Part::Lend(p, change) => format!("&{}{}", if *change { "mut " } else { "" }, self.place(p)),
            Part::Uses(p, change) => format!("|{}{}|", if *change { "mut " } else { "" }, self.place(p)),
            Part::New => "new".into(),
            Part::Code(Code::Fn(_)) => "fn".into(),
            Part::Code(Code::Closure(n)) => format!("closure {n}"),
        }
    }
    fn parts<'a>(&mut self, p: impl Iterator<Item = &'a Part>) -> String {
        p.map(|p| self.part(p)).collect::<Vec<_>>().join(", ")
    }
    fn what(&mut self, d: &Do, name: &impl Fn(usize) -> String) -> String {
        match d {
            Do::Join => "join".into(),
            Do::Either => "either".into(),
            Do::Head => "head".into(),
            Do::Out(h) => format!("out {h}"),
            Do::Begin(v) => format!("begin {}", self.v(*v)),
            Do::Def(v, p) => format!("def {} = {}", self.v(*v), self.parts(p.iter())),
            Do::Put(p, v) => format!("put {} = {}", self.place(p), self.v(*v)),
            Do::Swap(o, p, v) => format!("swap {} = {} = {}", self.v(*o), self.place(p), self.v(*v)),
            Do::Fill(p, v) => format!("fill {} = {}", self.place(p), self.v(*v)),
            Do::Look(p, deep) => format!("look {}{}", self.place(p), if *deep { "" } else { " only" }),
            Do::Aim(p) => format!("aim {}", self.place(p)),
            Do::Tag(p) => format!("tag {}", self.place(p)),
            Do::Change(p) => format!("change {}", self.place(p)),
            Do::Open(p, n, apart) => {
                let from = self.place(p);
                let n: Vec<String> = n.iter().map(|(v, p)| format!("{} = {}", self.v(*v), self.part(p))).collect();
                format!("{} {from}: {}", if *apart { "apart" } else { "open" }, n.join(", "))
            }
            Do::Call(r, who, args) => {
                let who = match who {
                    Who::Fn(f) => name(*f),
                    Who::Value(v) => self.v(*v),
                };
                let args: Vec<String> = args.iter().map(|(v, l)| format!("{}{}", self.v(*v), match l { crate::ast::Lend::No => "", crate::ast::Lend::Read => "&", crate::ast::Lend::Write => "&mut" })).collect();
                format!("call {} = {who}({})", self.v(*r), args.join(", "))
            }
            Do::Drop(v) => format!("drop {}", self.v(*v)),
            Do::End(v) => format!("end {}", self.vs(v)),
            Do::Turn(v) => format!("turn {}", self.vs(v)),
            Do::Fail(v) => format!("fail {}", self.vs(v)),
            Do::Return(v) => format!("return {}", self.vs(v.as_slice())),
            Do::Point(n) => format!("point {n}"),
        }
    }
    fn act(&mut self, a: &Act) -> String {
        match a {
            Act::Drop(v) => format!("drop {}", self.v(*v)),
            Act::Flag(p, v, yes) => format!("flag {p} {} {}", self.v(*v), *yes as u8),
            Act::DropIf(p, v) => format!("dropif {p} {}", self.v(*v)),
        }
    }
    fn callee(&mut self, c: &Callee, name: &impl Fn(usize) -> String) -> String {
        match c {
            Callee::Fn(f) if f >> 40 == 0 => name(*f),
            Callee::Fn(f) => format!("closure {}", f & 0xffff),
            Callee::Value => "a value".into(),
            Callee::Param(_, v) => self.v(*v),
        }
    }
    fn spot(&mut self, s: &Spot) -> String {
        format!("{}{}", self.way(s.root, s.way.iter().copied()), if s.more { ".." } else { "" })
    }
    /// What the variables look at before the event.
    pub fn state(&mut self, i: usize, s: &State, loans: &[Loan], name: impl Fn(usize) -> String) {
        let mut all: Vec<(usize, String)> = s.iter().map(|(v, h)| {
            let mut l: Vec<String> = h.iter().map(|(l, d, may)| {
                let of = match &loans[*l].of {
                    Of::Place(s) => self.spot(s),
                    Of::Caller(v, inside) => format!("caller {}{}", self.v(*v), if *inside { ".." } else { "" }),
                    Of::Given(c, by) => format!("{} {}", if *by == By::Result { "given" } else { "put" }, self.callee(c, &name)),
                    Of::Stays => "stays".into(),
                    Of::Raw => "raw".into(),
                    Of::Held(m, _, got) => format!("held {}{}", self.v(*m), match got { Got::Made => " made".into(), Got::There => String::new(), Got::Shown(c, By::Result) => format!(" by {}", self.callee(c, &name)), Got::Shown(c, By::Lent) => format!(" put by {}", self.callee(c, &name)) }),
                };
                format!("{of}/{d}{}", match may { May::Read => "", May::Stand => " stand", May::Change => " mut" })
            }).collect();
            l.sort();
            l.dedup();
            (number(&mut self.vars, *v), l.join("; "))
        }).collect();
        all.sort();
        let t: Vec<String> = all.into_iter().filter(|a| !a.1.is_empty()).map(|(v, l)| format!("v{v}: {l}")).collect();
        let t = t.join(" | ");
        if t != self.last {
            out(&format!("{i} sees {t}\n"));
            self.last = t
        }
    }
}
/// The events of a body, what is dropped at each, and what is done at the points.
pub(crate) fn body(head: &str, t: &Trace, level: usize, plan: &Plan, name: impl Fn(usize) -> String) -> Names {
    let mut n = Names::default();
    let mut text = format!("== {head}{}\n", if level == 0 { String::new() } else { format!(" closure {}", level - 1) });
    for (i, e) in t.evs.iter().enumerate() {
        let to = if e.to[..] == [i + 1] { String::new() } else { format!(" >{}", e.to.iter().map(|t| t.to_string()).collect::<Vec<_>>().join(",")) };
        writeln!(text, "{i} {} {}{to}", e.line, n.what(&e.what, &name).trim_end()).unwrap();
        let (gone, held) = &plan.bodies[level][i];
        if !gone.is_empty() {
            writeln!(text, "{i} gone {}", n.vs(gone)).unwrap()
        }
        if !held.is_empty() {
            writeln!(text, "{i} held {}", n.vs(held)).unwrap()
        }
        if let Do::Point(p) = e.what && let Some(a) = plan.acts.get(&p) && !a.is_empty() {
            writeln!(text, "{i} acts {}", a.iter().map(|a| n.act(a)).collect::<Vec<_>>().join(", ")).unwrap()
        }
    }
    out(&text);
    n
}
