//! Files as modules: finds them, puts them in order, and gives every name its full form
//! ("con.write"), so that the rest of the compiler sees one list of items.
//!
//! What another file may see is decided here from its `pub` items alone. Bodies are never
//! looked at from outside, so a file can be translated knowing only the public parts of
//! the files it uses.
use crate::ast::*;
use crate::{Error, Res, err, lexer, parser};
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::rc::Rc;

#[derive(Debug, Clone)]
pub struct Module {
    /// Empty for the program's first file.
    pub name: String,
    pub file: Rc<str>,
    pub uses: Vec<(String, u32)>,
    pub items: Vec<Top>,
}
/// Where `use` looks.
#[derive(Debug, Clone, Default)]
pub struct Places {
    /// Folders, in order. A name that is in more than one is a mistake.
    pub dirs: Vec<PathBuf>,
    /// Files that come with the target: name.ku by its name, name.s by "name.s".
    pub target: &'static [(&'static str, &'static str)],
    /// What the name of the first file starts from.
    pub root: PathBuf,
}
fn read(name: &str, file: &str, src: &str, places: &Places) -> Res<Module> {
    let at = |e: Error| e.in_file(file);
    let toks = lexer::lex(src).map_err(at)?;
    // print and format are written with these.
    let has = |p: &str| toks.iter().find(|t| t.t == lexer::T::P(if p == "print" { "print" } else { "format" })).map(|t| t.line);
    let more = [("con", has("print")), ("fmt", has("print").or(has("format"))), ("str", has("print").or(has("format")))];
    let (mut uses, mut items) = parser::parse(toks).map_err(at)?;
    for (n, line) in more {
        if let Some(line) = line
            && !uses.iter().any(|u| u.0 == n)
        {
            uses.push((n.into(), line))
        }
    }
    let mut text = None;
    for t in &mut items {
        let Item::Func(f) = &mut t.item else { continue };
        if f.text.is_none() {
            continue;
        }
        let bad = |t: String| Err(Error { line: f.line, msg: t, file: Some(file.into()), more: vec![], rule: None });
        if text.is_none() {
            let own = places.target.iter().find(|t| t.0.strip_suffix(".s") == Some(name) && file.ends_with(COMES)).map(|t| t.1.to_string());
            let p = Path::new(file).with_extension("s");
            text = Some(match own {
                Some(t) => t,
                None => match std::fs::read_to_string(places.root.join(&p)) {
                    Ok(t) => t,
                    Err(e) => return bad(format!("'{}' is extern, so its text belongs in {}: {e}", f.name, p.display())),
                },
            })
        }
        match part(text.as_ref().unwrap(), &f.name) {
            Some(t) => f.text = Some(t.into()),
            None => return bad(format!("there is no '{}:' at the start of a line in the .s file", f.name)),
        }
    }
    Ok(Module { name: name.into(), file: file.into(), uses, items })
}
const COMES: &str = " (comes with ku)";
/// The name of the function that begins in this line of assembly.
pub fn label(l: &str) -> Option<String> {
    l.split_once(':').map(|l| l.0.to_string()).filter(|l| l.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_') && l.chars().all(|c| c.is_ascii_alphanumeric() || c == '_'))
}
/// The lines of one function: from its name to the next one's.
pub fn part(text: &str, name: &str) -> Option<String> {
    let mut lines = text.lines().skip_while(|l| label(l).as_deref() != Some(name));
    let first = lines.next()?;
    let mut out = first[name.len() + 1..].to_string();
    for l in lines.take_while(|l| label(l).is_none()) {
        out += "\n";
        out += l
    }
    Some(out)
}
/// The program that starts with `src`, each file after the ones it uses.
pub fn load(file: &str, src: &str, places: &Places) -> Res<Vec<Module>> {
    let mut done = Vec::new();
    let mut root = read("", file, src, places)?;
    let more = starter(&mut root)?;
    root.items.extend(more);
    visit(root, places, &mut vec![], &mut done)?;
    if let Some(m) = atomic(&done, places)? {
        done.insert(0, m)
    }
    Ok(done)
}
/// What `atomic { }` calls. No file can be named like that.
pub(crate) const ATOMIC: &str = "atomic$";
/// Where a program has a function that an interrupt calls, what keeps the interrupts off. Without one there are none.
fn atomic(mods: &[Module], places: &Places) -> Res<Option<Module>> {
    let mut all = mods.iter().flat_map(|m| m.items.iter().filter_map(move |t| match &t.item {
        Item::Func(f) => f.handler().map(|h| (m, f, h)),
        _ => None,
    }));
    let Some((m, f, h)) = all.next() else { return Ok(None) };
    let bad = |m: &Module, line, msg: String| Err(Error { line, msg, file: Some(m.file.clone()), more: vec![], rule: None });
    let mut seen = vec![h];
    for (n, g, h) in all {
        if seen.contains(&h) {
            return bad(n, g.line, format!("there is another interrupt fn {h} in {}; a program has one, which calls what belongs to each device", m.file));
        }
        seen.push(h)
    }
    let Some((_, src)) = places.target.iter().find(|t| t.0 == ATOMIC) else {
        return bad(m, f.line, format!("no interrupt gets to a program here, the system takes them: interrupt fn {h} is for a board without one"));
    };
    read(ATOMIC, &format!("{ATOMIC}.ku{COMES}"), src, places).map(Some)
}
/// A main that gives a Result<u8, Error> gets another one around it, which says what went wrong.
fn starter(m: &mut Module) -> Res<Vec<Top>> {
    for t in &mut m.items {
        if let Item::Func(f) = &mut t.item {
            f.root = f.name == "main"
        }
    }
    if m.items.iter().any(|t| name(&t.item).0 == "Error") {
        return Ok(vec![]);
    }
    let Some(f) = m.items.iter_mut().find_map(|t| match &mut t.item {
        Item::Func(f) if f.name == "main" => Some(f),
        _ => None,
    }) else {
        return Ok(vec![]);
    };
    if !matches!(&f.ret, Some(TyE { k: TK::Gen(r, a), .. }) if r == "Result" && matches!(&a[..], [_, TyE { k: TK::Name(e), .. }] if e == "Error")) {
        return Ok(vec![]);
    }
    // No program can write this name.
    const REALLY: &str = "main.really";
    f.name = REALLY.into();
    let (p, a) = if f.params.is_empty() { ("", "") } else { ("args: [][]u8", "args") };
    let line = f.line;
    let text = format!("fn main({p}) -> u8 {{ match really({a}) {{ Ok(n) => return n, Err(e) => return con.failed(e.text, e.code) }} }}");
    if !m.uses.iter().any(|u| u.0 == "con") {
        m.uses.push(("con".into(), line))
    }
    let mut all = parser::parse(lexer::lex(&text)?)?.1;
    if let Some(Top { item: Item::Func(f), .. }) = all.first_mut() {
        f.root = true;
        if let Some(SK::Match(Expr { k: EK::Call(n, _), .. }, ..)) = f.body.first_mut().map(|s| &mut s.k) {
            *n = REALLY.into()
        }
    }
    Ok(all)
}
fn visit(m: Module, places: &Places, open: &mut Vec<String>, done: &mut Vec<Module>) -> Res<()> {
    open.push(m.name.clone());
    for (n, line) in &m.uses {
        let bad = |t: String| Err(Error { line: *line, msg: t, file: Some(m.file.clone()), more: vec![], rule: None });
        if let Some(at) = open.iter().position(|o| o == n) {
            let ring: Vec<&str> = open[at..].iter().chain([n]).map(|s| s.as_str()).collect();
            return bad(format!("files cannot use each other in a circle: {}", ring.join(" -> ")));
        }
        if done.iter().any(|d| d.name == *n) {
            continue;
        }
        let mut found: Vec<PathBuf> = places.dirs.iter().map(|d| d.join(format!("{n}.ku"))).filter(|p| p.is_file()).collect();
        found.dedup();
        let next = match (&found[..], places.target.iter().chain(crate::project::LIB).find(|t| t.0 == n)) {
            ([p], _) => {
                let src = std::fs::read_to_string(p).map_err(|e| Error { line: *line, msg: format!("{}: {e}", p.display()), file: Some(m.file.clone()), more: vec![], rule: None })?;
                read(n, &p.display().to_string(), &src, places)?
            }
            ([], Some((_, src))) => read(n, &format!("{n}.ku{COMES}"), src, places)?,
            ([], None) => {
                let dirs: Vec<String> = places.dirs.iter().map(|d| if d.as_os_str().is_empty() { ".".into() } else { d.display().to_string() }).collect();
                return bad(format!("there is no {n}.ku in {}{}", dirs.join(", "), if places.target.is_empty() { "" } else { " or in the target" }));
            }
            _ => return bad(format!("{n}.ku is in more than one place: {}", found.iter().map(|p| p.display().to_string()).collect::<Vec<_>>().join(", "))),
        };
        visit(next, places, open, done)?
    }
    open.pop();
    done.push(m);
    Ok(())
}
/// Only what others may see: `pub` items, function bodies left out.
pub fn public(m: &Module) -> Module {
    let mut m = m.clone();
    m.items.retain(|t| t.public);
    for t in &mut m.items {
        if let Item::Func(f) = &mut t.item {
            f.body = vec![Stmt { k: SK::Loop(vec![]), line: f.line, on: None }]
        }
    }
    m
}
fn name(i: &Item) -> (&String, u32) {
    match i {
        Item::Func(f) => (&f.name, f.line),
        Item::Global { name, line, .. } | Item::Const { name, line, .. } | Item::Struct { name, line, .. } | Item::Enum { name, line, .. } => (name, *line),
    }
}
/// The names of a file: those of its own items, and whether others may use them.
type Names = HashMap<String, bool>;

/// One list with full names. The number of its file stays with each item.
pub fn join(mods: &[Module]) -> Res<Vec<Top>> {
    let mut names: HashMap<&str, Names> = HashMap::new();
    let mut wrong = vec![];
    let mut out: Vec<Top> = Vec::new();
    // The names that each of them mentions.
    let mut said = vec![];
    for (n, m) in mods.iter().enumerate() {
        let mut own = Names::new();
        for t in &m.items {
            let (n, line) = name(&t.item);
            if m.uses.iter().any(|u| u.0 == *n) {
                return Err(Error { line, msg: format!("'{n}' is the name of a file used here"), file: Some(m.file.clone()), more: vec![], rule: None });
            }
            own.insert(n.clone(), t.public);
        }
        let consts = m.items.iter().filter_map(|t| if let Item::Const { name, line, .. } = &t.item { Some((name.as_str(), *line)) } else { None }).collect();
        let mut r = Names2 { me: &m.name, own: &own, consts, all: &names, uses: m.uses.iter().map(|u| u.0.as_str()).collect(), scope: vec![], types: HashSet::new(), said: Default::default() };
        for t in &m.items {
            let mut t = t.clone();
            t.module = n;
            t.file = m.file.clone();
            if let Err(e) = r.item(&mut t) {
                wrong.push((out.len(), e.in_file(&m.file)))
            }
            said.push(r.said.take());
            out.push(t)
        }
        names.insert(&m.name, own);
    }
    idle(&mut out, &said);
    // Whether there are marks is said in one place, by which `new` goes as well (`sema`, `new_node`).
    let marks = out.iter().any(|t| !t.idle && name(&t.item).0 == "arena.mark");
    for t in &mut out {
        if let Item::Const { name, val, .. } = &mut t.item && name == MARKS {
            val.k = EK::Bool(marks)
        }
    }
    Error::all(wrong.into_iter().filter(|w| !out[w.0].idle).map(|w| w.1).collect())?;
    Ok(out)
}
/// Marks the functions and variables of files that come with ku which nobody uses.
fn idle(all: &mut [Top], said: &[Vec<String>]) {
    let at: HashMap<String, usize> = all.iter().enumerate().map(|(n, t)| (name(&t.item).0.clone(), n)).collect();
    let mut todo = vec![];
    for (n, t) in all.iter_mut().enumerate() {
        // Nobody writes down that `atomic { }` uses these.
        t.idle = t.file.ends_with(COMES) && !t.file.starts_with(ATOMIC) && matches!(t.item, Item::Func(_) | Item::Global { .. });
        if !t.idle {
            todo.push(n)
        }
    }
    while let Some(n) = todo.pop() {
        for n in said[n].iter().filter_map(|s| at.get(s)) {
            if std::mem::take(&mut all[*n].idle) {
                todo.push(*n)
            }
        }
    }
}
/// Whether the program has marks: what an arena does for them costs room and time.
pub(crate) const MARKS: &str = "arena.MARKS";
/// What `print` and `format` call: see `sema::shown`.
const WRITES: [&str; 11] = ["con.write", "con.putc", "con.putn", "fmt.add", "fmt.digits", "fmt.end", "fmt.fill", "fmt.long", "fmt.one", "fmt.yes", "str.from"];
struct Names2<'a> {
    me: &'a str,
    own: &'a Names,
    consts: HashMap<&'a str, u32>,
    all: &'a HashMap<&'a str, Names>,
    uses: Vec<&'a str>,
    /// Variables, innermost last.
    scope: Vec<Vec<String>>,
    /// Type parameters of the item.
    types: HashSet<String>,
    /// The full names that were met in it.
    said: std::cell::RefCell<Vec<String>>,
}
impl Names2<'_> {
    fn full(&self, n: &str) -> String {
        // What every file has without `use` stays that in the others, whatever this program calls so.
        let n = if self.me.is_empty() && !matches!(n, "min" | "max" | "abs" | "panic" | "assert" | "usize") { n.into() } else { format!("{}.{n}", if self.me.is_empty() { "main" } else { self.me }) };
        self.said.borrow_mut().push(n.clone());
        n
    }
    fn var(&self, n: &str) -> bool {
        self.scope.iter().flatten().any(|v| v == n)
    }
    /// A new name: a constant of this file keeps its own.
    fn fresh(&self, n: &str, line: u32) -> Res<()> {
        // It is said where the second of the two stands.
        self.consts.get(n).map_or(Ok(()), |&l| err(l.max(line), format!("'{n}' is the name of a constant in this file")))
    }
    fn is_file(&self, n: &str) -> bool {
        self.uses.contains(&n) && !self.var(n)
    }
    /// con.name, seen from here.
    fn there(&self, m: &str, n: &str, line: u32) -> Res<String> {
        match self.all[m].get(n) {
            Some(true) => {
                self.said.borrow_mut().push(format!("{m}.{n}"));
                Ok(format!("{m}.{n}"))
            }
            Some(false) => err(line, format!("'{n}' in {m}.ku is not pub")),
            None => err(line, format!("{m}.ku has no '{n}'")),
        }
    }
    fn plain(&self, n: &mut String) {
        if !self.var(n) && self.own.contains_key(n.as_str()) {
            *n = self.full(n)
        }
    }
    fn ty(&self, t: &mut TyE) -> Res<()> {
        let line = t.line;
        match &mut t.k {
            TK::Name(n) | TK::Gen(n, _) => {
                if let Some((m, x)) = n.split_once('.') {
                    if !self.uses.contains(&m) {
                        return err(line, format!("'{m}' is not a file used here; write 'use {m}' at the top"));
                    }
                    *n = self.there(m, x, line)?
                } else if !self.types.contains(n.as_str()) && self.own.contains_key(n.as_str()) {
                    *n = self.full(n)
                } else if n == "Shared" && !self.types.contains(n.as_str()) {
                    // As with all that is there without `use`: a type of the program comes first.
                    match &mut t.k {
                        TK::Gen(_, a) if a.len() == 1 => t.k = TK::Ref(Box::new(a.remove(0))),
                        TK::Gen(_, a) => return err(line, format!("Shared takes 1 type arguments, not {}", a.len())),
                        _ => return err(line, "Shared needs its type arguments, like Shared<Node>"),
                    }
                }
            }
            _ => (),
        }
        match &mut t.k {
            TK::Name(_) => (),
            TK::Gen(_, a) => a.iter_mut().try_for_each(|t| self.ty(t))?,
            TK::Ptr(t) | TK::Lent(t, _) | TK::Ref(t) | TK::Slice(t, _) => self.ty(t)?,
            TK::Arr(n, t) | TK::List(n, t) => {
                self.ex_const(n)?;
                self.ty(t)?
            }
            TK::Fn(p, r) => {
                p.iter_mut().try_for_each(|t| self.ty(&mut t.0))?;
                if let Some(r) = r {
                    self.ty(r)?
                }
            }
        }
        Ok(())
    }
    /// A public item may only mention types that are public too: who uses it must be able
    /// to know their size.
    fn open(&self, t: &TyE, what: &str) -> Res<()> {
        match &t.k {
            TK::Name(n) | TK::Gen(n, _) => {
                let short = n.rsplit('.').next().unwrap();
                if *n == self.full(short) && self.own.get(short) == Some(&false) && !self.types.contains(short) {
                    return err(t.line, format!("'{what}' is pub, but its type mentions '{short}', which is not"));
                }
                if let TK::Gen(_, a) = &t.k {
                    a.iter().try_for_each(|t| self.open(t, what))?
                }
                Ok(())
            }
            TK::Ptr(t) | TK::Lent(t, _) | TK::Ref(t) | TK::Slice(t, _) | TK::Arr(_, t) | TK::List(_, t) => self.open(t, what),
            TK::Fn(p, r) => {
                p.iter().try_for_each(|t| self.open(&t.0, what))?;
                r.iter().try_for_each(|t| self.open(t, what))
            }
        }
    }
    /// The arena that nodes lie in, or the function that gives memory for them, of this file or another one.
    fn room(&self, r: &mut Option<Room>) -> Res<()> {
        let Some(Room { name: n, arena, line }) = r else { return Ok(()) };
        // What `new` calls and needs then is named nowhere.
        if *arena {
            self.said.borrow_mut().extend(["arena.take", "arena.take_of"].map(String::from))
        }
        if let Some((m, x)) = n.split_once('.') {
            if !self.uses.contains(&m) {
                return err(*line, format!("'{m}' is not a file used here; write 'use {m}' at the top"));
            }
            *n = self.there(m, x, *line)?
        } else if self.own.contains_key(n.as_str()) {
            *n = self.full(n)
        } else {
            return err(*line, format!("there is no {} '{n}' in this file", if *arena { "var" } else { "fn" }));
        }
        Ok(())
    }
    fn item(&mut self, t: &mut Top) -> Res<()> {
        let public = t.public;
        let short = name(&t.item).0.clone();
        let full = self.full(&short);
        self.types.clear();
        match &mut t.item {
            Item::Func(f) => {
                f.name = full;
                let mut v = Vec::new();
                for (n, t, ..) in &mut f.params {
                    self.ty(t)?;
                    self.fresh(n, f.line)?;
                    v.push(n.clone());
                    if public {
                        self.open(t, &short)?
                    }
                }
                if let Some(t) = &mut f.ret {
                    self.ty(t)?;
                    if public {
                        self.open(t, &short)?
                    }
                }
                self.scope.push(v);
                self.block(&mut f.body)?;
                self.scope.pop();
            }
            Item::Global { name, ty, init, .. } => {
                *name = full;
                if let Some(t) = ty {
                    self.ty(t)?;
                    if public {
                        self.open(t, &short)?
                    }
                }
                if let Some(e) = init {
                    self.ex(e)?
                }
            }
            Item::Const { name, ty, val, .. } => {
                *name = full;
                if let Some(t) = ty {
                    self.ty(t)?
                }
                self.ex(val)?
            }
            Item::Struct { name, params, fields, drop, next, room, .. } => {
                *name = full;
                self.room(room)?;
                for (d, line) in drop.iter_mut().chain(next) {
                    if !self.own.contains_key(d) {
                        return err(*line, format!("there is no fn '{d}' in this file"));
                    }
                    *d = self.full(d)
                }
                self.types = params.iter().cloned().collect();
                for (_, t) in fields {
                    self.ty(t)?;
                    if public {
                        self.open(t, &short)?
                    }
                }
            }
            Item::Enum { name, params, common, variants, room, .. } => {
                *name = full;
                self.room(room)?;
                self.types = params.iter().cloned().collect();
                for t in common.iter_mut().map(|c| &mut c.1).chain(variants.iter_mut().flat_map(|v| &mut v.1)) {
                    self.ty(t)?;
                    if public {
                        self.open(t, &short)?
                    }
                }
            }
        }
        Ok(())
    }
    fn block(&mut self, b: &mut Block) -> Res<()> {
        self.scope.push(vec![]);
        b.iter_mut().try_for_each(|s| self.stmt(s))?;
        self.scope.pop();
        Ok(())
    }
    /// A block with variables of its own.
    fn with(&mut self, v: Vec<String>, b: &mut Block) -> Res<()> {
        self.scope.push(v);
        self.block(b)?;
        self.scope.pop();
        Ok(())
    }
    fn declare(&mut self, n: &str) {
        self.scope.last_mut().unwrap().push(n.into())
    }
    fn stmt(&mut self, s: &mut Stmt) -> Res<()> {
        let line = s.line;
        match &mut s.k {
            SK::Var { name, ty, init, .. } => {
                if let Some(t) = ty {
                    self.ty(t)?
                }
                if let Some(e) = init {
                    self.ex(e)?
                }
                let n = name.clone();
                self.fresh(&n, line)?;
                self.declare(&n)
            }
            SK::Take { name, parts, init, .. } => {
                self.ex(init)?;
                match name.split_once('.') {
                    Some((m, x)) if self.is_file(m) => *name = self.there(m, x, line)?,
                    Some((m, _)) => return err(line, format!("'{m}' is not a file used here")),
                    None => if self.own.contains_key(name.as_str()) { *name = self.full(name) },
                }
                for p in parts {
                    if let Some((n, ..)) = p.named() {
                        self.fresh(n, p.line)?;
                        self.declare(n)
                    }
                }
            }
            SK::LetElse { pat, init, other, .. } => {
                self.ex(init)?;
                self.block(other)?;
                self.pattern(pat)?.iter().for_each(|n| self.declare(n))
            }
            SK::Assign(l, _, r) => {
                self.ex(l)?;
                self.ex(r)?
            }
            SK::Expr(e) | SK::Return(Some(e)) | SK::Break(Some(e)) => self.ex(e)?,
            SK::If(c, t, e) => {
                self.scope.push(vec![]);
                self.ex(c)?;
                self.block(t)?;
                self.scope.pop();
                self.block(e)?
            }
            SK::While(c, b) => {
                self.scope.push(vec![]);
                self.ex(c)?;
                self.block(b)?;
                self.scope.pop();
            }
            SK::Loop(b) | SK::Block(b) | SK::Unsafe(b) | SK::Atomic(b) => self.block(b)?,
            SK::For { var, lo, hi, body } => {
                self.ex(lo)?;
                self.ex(hi)?;
                self.fresh(var, line)?;
                self.with(vec![var.clone()], body)?
            }
            SK::Each { var, arr, body, .. } => {
                self.ex(arr)?;
                self.fresh(var, line)?;
                self.with(vec![var.clone()], body)?
            }
            SK::Chain { pat, over, body } => {
                self.ex(over)?;
                pat.names().iter().try_for_each(|n| self.fresh(n, line))?;
                self.with(pat.names(), body)?
            }
            SK::Match(e, arms, other) => {
                self.ex(e)?;
                for (keys, b) in arms {
                    let mut v = Vec::new();
                    for k in keys {
                        v.extend(self.pattern(k)?)
                    }
                    self.with(v, b)?
                }
                if let Some(b) = other {
                    self.block(b)?
                }
            }
            SK::Break(None) | SK::Continue | SK::Return(None) => (),
        }
        Ok(())
    }
    /// The names in a pattern are new; what stands before them is not.
    fn pattern(&mut self, k: &mut Expr) -> Res<Vec<String>> {
        let args = match &mut k.k {
            EK::Call(_, a) | EK::Variant(_, _, a) | EK::CallP(_, a) => std::mem::take(a),
            _ => vec![],
        };
        let v: Vec<String> = args.iter().filter_map(|a| a.named().map(|n| n.0.to_string())).collect();
        v.iter().try_for_each(|n| self.fresh(n, k.line))?;
        if !matches!(&k.k, EK::Call(..)) {
            self.ex(k)?
        }
        if let EK::Call(_, a) | EK::Variant(_, _, a) | EK::CallP(_, a) = &mut k.k {
            *a = args
        }
        Ok(v)
    }
    fn ex_const(&self, e: &mut Expr) -> Res<()> {
        let mut me = Names2 { me: self.me, own: self.own, consts: self.consts.clone(), all: self.all, uses: self.uses.clone(), scope: vec![], types: HashSet::new(), said: Default::default() };
        me.ex(e)
    }
    fn ex(&mut self, e: &mut Expr) -> Res<()> {
        let line = e.line;
        match &mut e.k {
            EK::Int(_) | EK::Bool(_) | EK::Str(_) => (),
            EK::Name(n) => {
                if self.is_file(n) {
                    return err(line, format!("'{n}' is a file; name something in it, like {n}.x"));
                }
                self.plain(n)
            }
            EK::Un(_, a) | EK::Deref(a) | EK::Unsafe(a) | EK::Try(a, _) | EK::Addr(a) | EK::AddrMut(a) | EK::Ref(a, _) | EK::Mut(a) | EK::New(a) => self.ex(a)?,
            EK::Bin(_, a, b) | EK::Index(a, b) => {
                self.ex(a)?;
                self.ex(b)?
            }
            EK::Let(p, v) => {
                self.ex(v)?;
                self.pattern(p)?.iter().for_each(|n| self.declare(n))
            }
            EK::Slice(a, x, y) => {
                self.ex(a)?;
                x.iter_mut().chain(y).try_for_each(|e| self.ex(e))?
            }
            EK::As(a, t) => {
                self.ex(a)?;
                self.ty(t)?
            }
            EK::Print(b, v) => {
                self.said.borrow_mut().extend(WRITES.map(String::from));
                if let Some(b) = b {
                    self.ex(b)?
                }
                v.iter_mut().try_for_each(|x| self.ex(&mut x.0))?
            }
            EK::SizeOf(t) => self.ty(t)?,
            EK::Call(n, args) => {
                self.plain(n);
                args.iter_mut().try_for_each(|a| self.ex(a))?
            }
            EK::Field(a, x) => {
                if let EK::Name(m) = &a.k
                    && self.is_file(m)
                {
                    e.k = EK::Name(self.there(m, x, line)?);
                    return Ok(());
                }
                self.ex(a)?
            }
            // m.f(...) of a file, Enum.Variant(...), or a function in a field.
            EK::Variant(a, x, args) => {
                args.iter_mut().try_for_each(|a| self.ex(a))?;
                if self.is_file(a) {
                    e.k = EK::Call(self.there(a, x, line)?, std::mem::take(args));
                    return Ok(());
                }
                self.plain(a)
            }
            EK::CallP(f, args) => {
                args.iter_mut().try_for_each(|a| self.ex(a))?;
                // file.Enum.Variant(...)
                if let EK::Field(b, v) = &f.k
                    && let EK::Field(m, en) = &b.k
                    && let EK::Name(m) = &m.k
                    && self.is_file(m)
                    && en.starts_with(|c: char| c.is_ascii_uppercase())
                {
                    e.k = EK::Variant(self.there(m, en, line)?, v.clone(), std::mem::take(args));
                    return Ok(());
                }
                self.ex(f)?
            }
            EK::Closure(names, b, _) => {
                let v: Vec<String> = names.iter().flat_map(|p| p.names()).collect();
                v.iter().try_for_each(|n| self.fresh(n, line))?;
                self.with(v, b)?
            }
            EK::Range(a, b) => {
                self.ex(a)?;
                self.ex(b)?
            }
            EK::Stmt(s) => self.stmt(s)?,
            EK::List(v) => v.iter_mut().try_for_each(|a| self.ex(a))?,
        }
        Ok(())
    }
}
/// The folder a file is in.
pub fn folder(file: &str) -> PathBuf {
    Path::new(file).parent().map(|p| p.to_path_buf()).unwrap_or_default()
}
