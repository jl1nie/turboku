//! Whole programs as trees: what `make` makes, `meaning` runs and `shrink` cuts down. Printed
//! with as few brackets as LANGUAGE.md 7 allows.
use std::fmt::Write;

#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum T {
    /// How many bits, and whether it has a sign.
    Int(u8, bool),
    Bool,
    Arr(usize, Box<T>),
    /// Whether it can be written through.
    Slice(bool, Box<T>),
    List(usize, Box<T>),
    Struct(usize),
    Enum(usize),
    Opt(Box<T>),
    Tup(Vec<T>),
    /// A node of that struct or enum.
    Ref(Box<T>),
    /// The type with an owner.
    Own,
    Fun(Vec<T>, Box<T>),
    /// Lent in a parameter, and whether to change it.
    Lent(bool, Box<T>),
    None,
}
pub const U8: T = T::Int(8, false);
pub const U16: T = T::Int(16, false);
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op { Add, Sub, Mul, Div, Rem, Shl, Shr, And, Or, Xor, Eq, Ne, Lt, Le, Gt, Ge, All, Any }
impl Op {
    /// How it is written, and how strongly it holds.
    pub fn text(self) -> (&'static str, u8) {
        use Op::*;
        match self {
            Mul => ("*", 10), Div => ("/", 10), Rem => ("%", 10), Add => ("+", 9), Sub => ("-", 9), Shl => ("<<", 8), Shr => (">>", 8), And => ("&", 7), Xor => ("^", 6), Or => ("|", 5),
            Eq => ("==", 4), Ne => ("!=", 4), Lt => ("<", 4), Le => ("<=", 4), Gt => (">", 4), Ge => (">=", 4), All => ("&&", 3), Any => ("||", 2),
        }
    }
}
#[derive(Clone, Debug)]
pub struct Ex {
    pub t: T,
    pub k: K,
    /// To find it again.
    pub id: u32,
}
#[derive(Clone, Debug)]
pub enum K {
    /// Also `true` and `false`.
    Num(i64),
    Var(String),
    /// A name with its value.
    Const(String, i64),
    Text(String),
    Field(Box<Ex>, usize),
    Index(Box<Ex>, Box<Ex>),
    Cut(Box<Ex>, Option<Box<Ex>>, Option<Box<Ex>>),
    Len(Box<Ex>),
    Neg(Box<Ex>),
    Com(Box<Ex>),
    Not(Box<Ex>),
    Bin(Op, Box<Ex>, Box<Ex>),
    /// Whether it is written with `as`.
    Conv(bool, Box<Ex>),
    Min(Box<Ex>, Box<Ex>),
    Max(Box<Ex>, Box<Ex>),
    Abs(Box<Ex>),
    Call(String, Vec<Ex>),
    Lend(Box<Ex>),
    Closure(Vec<(String, T)>, Vec<S>),
    /// A struct, a tuple, or the variant of an enum with that number.
    Make(usize, Vec<Ex>),
    /// The same as a node.
    New(usize, Vec<Ex>),
    If(Box<Ex>, Box<Ex>, Box<Ex>),
    Match(Box<Ex>, Vec<(Pat, Ex)>),
    Block(Vec<S>, Box<Ex>),
    Replace(Box<Ex>, Box<Ex>),
    Push(Box<Ex>, Box<Ex>),
    Pop(Box<Ex>),
    /// `?`
    Try(Box<Ex>),
    /// A chain: where it comes from, its steps, how it ends.
    Chain(Box<Ex>, Vec<Link>, Box<Link>),
}
#[derive(Clone, Debug)]
pub struct Link {
    pub name: &'static str,
    pub args: Vec<Ex>,
}
/// What a name in a pattern stands for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum By { Value, View, Change }
#[derive(Clone, Debug)]
pub enum Pat {
    Nums(Vec<i64>),
    /// Variants by number, and names for what is in them.
    Of(Vec<usize>, Vec<Option<(By, String)>>),
    Rest,
}
#[derive(Clone, Debug)]
pub struct S {
    pub k: Sk,
    pub id: u32,
}
#[derive(Clone, Debug)]
pub enum Sk {
    Let { change: bool, name: String, typed: bool, e: Ex },
    /// `let (a, b) = e`
    Apart(Vec<Option<String>>, Ex),
    /// With an operator in front of the `=`, or none.
    Set(Ex, Option<Op>, Ex),
    Do(Ex),
    If(Ex, Vec<S>, Vec<S>),
    /// With more conditions behind it.
    IfLet(Pat, Ex, Option<Ex>, Vec<S>, Vec<S>),
    LetElse(Pat, Ex, Vec<S>),
    While(Ex, Vec<S>),
    WhileLet(Pat, Ex, Vec<S>),
    Loop(Vec<S>),
    /// `for i in a..b`
    For(String, Ex, Ex, Vec<S>),
    /// Over an array, a slice, a list or a chain; or the places of it.
    Each(String, bool, Ex, Vec<S>),
    Match(Ex, Vec<(Pat, Vec<S>)>),
    Block(Vec<S>),
    Break,
    Continue,
    Return(Option<Ex>),
    /// Values with a space behind each, and a new line.
    Print(Vec<(Ex, &'static str)>),
    Assert(Ex),
}
#[derive(Clone, Debug)]
pub struct Fun {
    pub name: String,
    pub open: bool,
    /// Which parameter the result views, if it is said.
    pub from: Option<String>,
    pub params: Vec<(String, T)>,
    pub ret: T,
    pub body: Vec<S>,
}
#[derive(Clone, Debug)]
pub enum Def {
    Struct(Vec<T>),
    /// The variants with what is in them.
    Enum(Vec<Vec<T>>),
}
#[derive(Clone, Debug, Default)]
pub struct Prog {
    pub types: Vec<Def>,
    /// Those that are made of nodes.
    pub nodes: Vec<usize>,
    pub consts: Vec<(String, Option<T>, i64)>,
    /// With a first value, or full of zeros.
    pub vars: Vec<(String, bool, T, Option<Ex>)>,
    pub funs: Vec<Fun>,
    pub owner: bool,
    pub ids: u32,
}
impl Prog {
    pub fn fields(&self, t: &T) -> Vec<T> {
        match t {
            T::Tup(l) => l.clone(),
            T::Struct(n) => match self.types.get(*n) { Some(Def::Struct(l)) => l.clone(), _ => vec![] },
            T::Ref(t) => self.fields(t),
            T::Lent(_, t) => self.fields(t),
            _ => vec![],
        }
    }
    pub fn variants(&self, t: &T) -> Vec<Vec<T>> {
        match t {
            T::Opt(t) => vec![vec![], vec![(**t).clone()]],
            T::Enum(n) => match self.types.get(*n) { Some(Def::Enum(l)) => l.clone(), _ => vec![] },
            T::Ref(t) | T::Lent(_, t) => self.variants(t),
            _ => vec![],
        }
    }
    pub fn ty(&self, t: &T) -> String {
        match t {
            T::Int(n, s) => format!("{}{n}", if *s { "i" } else { "u" }),
            T::Bool => "bool".into(),
            T::Arr(n, t) => format!("[{n}]{}", self.ty(t)),
            T::Slice(m, t) => format!("[]{}{}", if *m { "mut " } else { "" }, self.ty(t)),
            T::List(n, t) => format!("[..{n}]{}", self.ty(t)),
            T::Struct(n) | T::Enum(n) => format!("Y{n}"),
            T::Opt(t) => format!("Option<{}>", self.ty(t)),
            T::Tup(l) => format!("({})", l.iter().map(|t| self.ty(t)).collect::<Vec<_>>().join(", ")),
            T::Ref(t) => format!("Shared<{}>", self.ty(t)),
            T::Own => "File".into(),
            T::Fun(a, r) => format!("fn({}){}", a.iter().map(|t| self.ty(t)).collect::<Vec<_>>().join(", "), if **r == T::None { String::new() } else { format!(" -> {}", self.ty(r)) }),
            T::Lent(m, t) => format!("&{}{}", if *m { "mut " } else { "" }, self.ty(t)),
            T::None => "()".into(),
        }
    }
    fn variant(&self, t: &T, n: usize) -> String {
        match t {
            T::Opt(_) => ["None", "Some"][n].into(),
            T::Enum(k) => format!("V{k}{}", (b'a' + n as u8) as char),
            T::Ref(t) | T::Lent(_, t) => self.variant(t, n),
            _ => unreachable!(),
        }
    }
    pub fn text(&self) -> String {
        let mut o = Out { p: self, s: String::new(), deep: 0 };
        // Whoever hands out memory for nodes says so.
        if !self.nodes.is_empty() { o.s += "unsafe\n" }
        if self.owner || !self.nodes.is_empty() { o.s += "use con\n" }
        if !self.nodes.is_empty() { o.s += "use arena\nvar trees: arena.Arena\nvar room: [1500]u8\nfn tree(n: usize) -> *u8 { return arena.take(&mut trees, n) }\n" }
        if self.owner { o.s += "pub own struct File { n: u8 } drop close\nfn close(f: File) {\n    let File(n) = f\n    print(\"-{n} \")\n}\nfn open(n: u8) -> File {\n    print(\"+{n} \")\n    return File(n)\n}\nfn number(f: &File) -> u8 { return f.n }\nfn renumber(f: &mut File, n: u8) { f.n = n }\n" }
        let open = if self.funs.iter().any(|f| f.open) { "pub " } else { "" };
        for (n, d) in self.types.iter().enumerate() {
            let new = if self.nodes.contains(&n) { " new tree" } else { "" };
            match d {
                Def::Struct(l) => writeln!(o.s, "{open}struct Y{n} {{ {} }}{new}", l.iter().enumerate().map(|(i, t)| format!("f{i}: {}", self.ty(t))).collect::<Vec<_>>().join(", ")).unwrap(),
                Def::Enum(l) => writeln!(o.s, "{open}enum Y{n} {{ {} }}{new}", l.iter().enumerate().map(|(i, l)| {
                    let v = self.variant(&T::Enum(n), i);
                    if l.is_empty() { v } else { format!("{v}({})", l.iter().map(|t| self.ty(t)).collect::<Vec<_>>().join(", ")) }
                }).collect::<Vec<_>>().join(", ")).unwrap(),
            }
        }
        for (n, t, v) in &self.consts {
            writeln!(o.s, "const {n}{} = {v}", t.as_ref().map_or(String::new(), |t| format!(": {}", self.ty(t)))).unwrap()
        }
        for (n, change, t, e) in &self.vars {
            let e = e.as_ref().map_or(String::new(), |e| format!(" = {}", o.first(e)));
            writeln!(o.s, "{} {n}: {}{e}", if *change { "var" } else { "let" }, self.ty(t)).unwrap()
        }
        for f in &self.funs {
            let params = f.params.iter().map(|(n, t)| format!("{n}: {}", self.ty(t))).collect::<Vec<_>>().join(", ");
            let ret = if f.ret == T::None { String::new() } else { format!(" -> {}{}", self.ty(&f.ret), f.from.as_ref().map_or(String::new(), |n| format!(" from {n}"))) };
            writeln!(o.s, "{}fn {}({params}){ret} {{", if f.open { "pub " } else { "" }, f.name).unwrap();
            if f.name == "main" && !self.nodes.is_empty() { o.s += "    unsafe {\n        trees = arena.new(&mut room)\n }" }
            o.block(&f.body);
            o.s += "}\n"
        }
        o.s
    }
}
/// Whether its type is only seen from what is around it.
fn loose(e: &Ex) -> bool {
    match &e.k {
        K::Num(_) => e.t != T::Bool,
        // One without a type of its own.
        K::Const(n, _) => n.starts_with('N'),
        // So is how long an array is, for both compilers.
        K::Len(a) => matches!(a.t, T::Arr(..)),
        K::Neg(a) | K::Com(a) | K::Abs(a) => loose(a),
        K::Bin(Op::Shl | Op::Shr, a, _) => loose(a),
        K::Bin(op, a, b) => op.text().1 > 4 && loose(a) && loose(b),
        K::Min(a, b) | K::Max(a, b) | K::If(_, a, b) => loose(a) && loose(b),
        K::Block(_, a) => loose(a),
        K::Match(_, l) => l.iter().all(|a| loose(&a.1)),
        // The first value of a fold.
        K::Chain(_, _, end) => end.args.len() == 2 && loose(&end.args[0]),
        _ => false,
    }
}
/// Whether it ends in `as` and a type.
fn last_as(e: &Ex) -> bool {
    match &e.k { K::Conv(how, _) => *how, K::Bin(_, _, b) => last_as(b), K::Neg(a) | K::Com(a) | K::Not(a) => last_as(a), _ => false }
}
struct Out<'a> {
    p: &'a Prog,
    s: String,
    deep: usize,
}
impl Out<'_> {
    fn line(&mut self, s: &str) {
        writeln!(self.s, "{}{s}", "    ".repeat(self.deep)).unwrap()
    }
    fn block(&mut self, b: &[S]) {
        self.deep += 1;
        for s in b { self.stmt(s) }
        self.deep -= 1
    }
    /// Lines of a block that stands inside an expression.
    fn inside(&self, b: &[S]) -> String {
        let mut o = Out { p: self.p, s: String::new(), deep: self.deep };
        o.block(b);
        o.s
    }
    /// The first value of a global variable: a list in place of what fills an array.
    fn first(&self, e: &Ex) -> String {
        match (&e.t, &e.k) {
            (T::Arr(..), K::Make(_, l)) => format!("[{}]", l.iter().map(|e| self.first(e)).collect::<Vec<_>>().join(", ")),
            (_, K::Num(n)) if e.t != T::Bool => n.to_string(),
            _ => self.ex(e, true, 0),
        }
    }
    fn two(&self, a: &Ex, b: &Ex, known: bool) -> (bool, bool) {
        match (loose(a), loose(b)) {
            (true, true) => (false, true),
            (false, _) => (false, true),
            _ => (known || !loose(b), true),
        }
    }
    /// `known` says that the type of a number is clear from outside; `need` is how strongly it
    /// has to hold together there.
    fn ex(&self, e: &Ex, known: bool, need: u8) -> String {
        let list = |l: &[Ex]| l.iter().map(|e| self.ex(e, true, 0)).collect::<Vec<_>>().join(", ");
        let (s, has) = match &e.k {
            K::Num(n) if e.t == T::Bool => ((if *n != 0 { "true" } else { "false" }).to_string(), 20),
            K::Num(n) if known => (n.to_string(), if *n < 0 { 11 } else { 20 }),
            K::Num(n) => (format!("{}({n})", self.p.ty(&e.t)), 20),
            K::Const(n, _) if !known && loose(e) => (format!("{}({n})", self.p.ty(&e.t)), 20),
            K::Var(n) | K::Const(n, _) => (n.clone(), 20),
            K::Text(s) => (format!("\"{s}\""), 20),
            K::Field(a, n) => (match &a.t { T::Tup(_) => format!("{}.{n}", self.ex(a, false, 20)), _ => format!("{}.f{n}", self.ex(a, false, 20)) }, 20),
            K::Index(a, i) => (format!("{}[{}]", self.ex(a, false, 20), self.ex(i, matches!(i.k, K::Num(_)), 0)), 20),
            // A range that a chain starts from.
            K::Cut(a, Some(x), Some(y)) if a.t == T::None => {
                let (kx, ky) = self.two(x, y, false);
                (format!("({}..{})", self.ex(x, kx, 5), self.ex(y, ky, 5)), 20)
            }
            K::Cut(a, x, y) => {
                let end = |e: &Option<Box<Ex>>| e.as_ref().map_or(String::new(), |e| self.ex(e, matches!(e.k, K::Num(_)), 5));
                (format!("{}[{}..{}]", self.ex(a, false, 20), end(x), end(y)), 20)
            }
            K::Len(a) => (format!("u16({}.len)", self.ex(a, false, 20)), 20),
            K::Neg(a) => (format!("-{}", self.ex(a, false, if matches!(a.k, K::Neg(_) | K::Num(_)) { 30 } else { 11 })), 11),
            K::Com(a) => (format!("~{}", self.ex(a, false, 11)), 11),
            K::Not(a) => (format!("!{}", self.ex(a, false, 11)), 11),
            K::Bin(op, a, b) => {
                let (t, has) = op.text();
                let (ka, kb) = if matches!(op, Op::Shl | Op::Shr) { (false, true) } else { self.two(a, b, known) };
                // Comparisons do not chain, and `x as T <` would begin a list of types.
                let left = if has == 4 { if matches!(op, Op::Lt) && last_as(a) { 20 } else { 5 } } else if matches!(op, Op::Shl) && last_as(a) { 20 } else { has };
                (format!("{} {t} {}", self.ex(a, ka, left), self.ex(b, kb, has + 1)), has)
            }
            K::Conv(true, a) => (format!("{} as {}", self.ex(a, false, 19), self.p.ty(&e.t)), 19),
            K::Conv(_, a) => (format!("{}({})", self.p.ty(&e.t), self.ex(a, false, 0)), 20),
            K::Min(a, b) | K::Max(a, b) => {
                let (ka, kb) = self.two(a, b, false);
                (format!("{}({}, {})", if matches!(e.k, K::Min(..)) { "min" } else { "max" }, self.ex(a, ka, 0), self.ex(b, kb, 0)), 20)
            }
            K::Abs(a) => (format!("abs({})", self.ex(a, false, 0)), 20),
            K::Call(f, a) => (format!("{f}({})", list(a)), 20),
            K::Lend(a) => (format!("&{}", self.ex(a, false, 11)), 11),
            K::Closure(l, b) => {
                let names = l.iter().map(|l| l.0.clone()).collect::<Vec<_>>().join(", ");
                match &b[..] {
                    // Where nobody else says what type it gives, it says so itself.
                    [S { k: Sk::Return(Some(b)), .. }] => (format!("|{names}| {}", self.ex(b, matches!(e.t, T::Lent(..)), 0)), 0),
                    _ => (format!("|{names}| {{\n{}{}}}", self.inside(b), "    ".repeat(self.deep)), 0),
                }
            }
            K::Make(n, a) | K::New(n, a) => {
                let new = if matches!(e.k, K::New(..)) { "new " } else { "" };
                let name = match &e.t { T::Tup(_) => String::new(), T::Struct(k) => format!("Y{k}"), T::Ref(t) => match &**t { T::Struct(k) => format!("Y{k}"), t => self.p.variant(t, *n) }, t => self.p.variant(t, *n) };
                (if a.is_empty() { format!("{new}{name}") } else if let T::Tup(_) = e.t { format!("({})", a.iter().map(|e| self.ex(e, false, 0)).collect::<Vec<_>>().join(", ")) } else { format!("{new}{name}({})", list(a)) }, 20)
            }
            K::If(c, a, b) => {
                let (ka, kb) = if known { (true, true) } else { self.two(a, b, false) };
                (format!("if {} {{ {} }} else {{ {} }}", self.ex(c, false, 0), self.ex(a, ka, 0), self.ex(b, kb, 0)), 1)
            }
            K::Match(a, l) => {
                let arms: Vec<_> = l.iter().map(|(p, e)| format!("{} => {}", self.pat(p, &a.t), self.ex(e, known, 0))).collect();
                (format!("match {} {{ {} }}", self.ex(a, false, 0), arms.join(", ")), 1)
            }
            K::Block(b, a) => {
                let mut o = Out { p: self.p, s: String::new(), deep: self.deep };
                o.block(b);
                o.deep += 1;
                let last = o.ex(a, known, 0);
                o.line(&last);
                (format!("{{\n{}{}}}", o.s, "    ".repeat(self.deep)), 1)
            }
            K::Replace(a, b) => (format!("replace({}, {})", self.ex(a, false, 0), self.ex(b, true, 0)), 20),
            K::Push(a, b) => (format!("{}.push({})", self.ex(a, false, 20), self.ex(b, true, 0)), 20),
            K::Pop(a) => (format!("{}.pop()", self.ex(a, false, 20)), 20),
            K::Try(a) => (format!("{}?", self.ex(a, false, 20)), 20),
            K::Chain(a, l, end) => {
                let from = self.ex(a, false, 20);
                let steps: String = l.iter().chain([&**end]).map(|l| match l.name {
                    "" => String::new(),
                    // All numbers of these programs are of a type that is the same everywhere.
                    "enumerate" => ".enumerate().map(|(n_, x_)| (u16(n_), x_))".into(),
                    n => format!(".{n}({})", list(&l.args)),
                }).collect();
                (if end.name == "count" { format!("u16({from}{steps})") } else { format!("{from}{steps}") }, 20)
            }
        };
        if has < need { format!("({s})") } else { s }
    }
    fn pat(&self, p: &Pat, t: &T) -> String {
        match p {
            Pat::Rest => "_".into(),
            Pat::Nums(l) => l.iter().map(|n| n.to_string()).collect::<Vec<_>>().join(" | "),
            Pat::Of(l, names) => {
                let all = self.p.variants(t);
                l.iter().map(|n| {
                    let v = self.p.variant(t, *n);
                    if all.get(*n).is_none_or(|l| l.is_empty()) { return v }
                    let of = (0..all[*n].len()).map(|i| match names.get(i) {
                        Some(Some((By::Value, n))) => n.clone(),
                        Some(Some((By::View, n))) => format!("&{n}"),
                        Some(Some((By::Change, n))) => format!("&mut {n}"),
                        _ => "_".into(),
                    }).collect::<Vec<_>>().join(", ");
                    format!("{v}({of})")
                }).collect::<Vec<_>>().join(" | ")
            }
        }
    }
    fn stmt(&mut self, s: &S) {
        match &s.k {
            Sk::Let { change, name, typed, e } => {
                let v = if *change { "var" } else { "let" };
                let t = if *typed { format!(": {}", self.p.ty(&e.t)) } else { String::new() };
                if let (T::Arr(n, of), K::Make(_, l)) = (&e.t, &e.k) {
                    // Only global variables have lists of values.
                    self.line(&format!("var {name}: {}", self.p.ty(&e.t)));
                    if l.len() == 1 {
                        let v = self.ex(&l[0], true, 0);
                        self.line(&format!("for z{name} in 0..{n} {{ {name}[z{name}] = {v} }}"))
                    } else {
                        for (i, x) in l.iter().enumerate() {
                            let v = self.ex(x, true, 0);
                            self.line(&format!("{name}[{i}] = {v}"))
                        }
                    }
                    let _ = of;
                    return;
                }
                if let (T::List(..), K::Make(_, l)) = (&e.t, &e.k) {
                    self.line(&format!("var {name}: {} = []", self.p.ty(&e.t)));
                    for x in l {
                        let v = self.ex(x, true, 0);
                        self.line(&format!("{name}.push({v})"))
                    }
                    return;
                }
                let e = self.ex(e, *typed, 0);
                self.line(&format!("{v} {name}{t} = {e}"))
            }
            Sk::Apart(l, e) => {
                let l = l.iter().map(|n| n.clone().unwrap_or("_".into())).collect::<Vec<_>>().join(", ");
                let e = self.ex(e, false, 0);
                self.line(&format!("let ({l}) = {e}"))
            }
            Sk::Set(p, op, e) => {
                let s = format!("{} {}= {}", self.ex(p, false, 0), op.map_or("", |o| o.text().0), self.ex(e, true, 0));
                self.line(&s)
            }
            Sk::Do(e) => {
                let e = self.ex(e, false, 0);
                self.line(&e)
            }
            Sk::If(c, a, b) => {
                let c = self.ex(c, false, 0);
                self.line(&format!("if {c} {{"));
                self.block(a);
                self.other(b)
            }
            Sk::IfLet(p, e, c, a, b) => {
                let c = c.as_ref().map_or(String::new(), |c| format!(" && {}", self.ex(c, false, 4)));
                let h = format!("if let {} = {}{c} {{", self.pat(p, &e.t), self.ex(e, false, 5));
                self.line(&h);
                self.block(a);
                self.other(b)
            }
            Sk::LetElse(p, e, b) => {
                let h = format!("let {} = {} else {{", self.pat(p, &e.t), self.ex(e, false, 0));
                self.line(&h);
                self.block(b);
                self.line("}")
            }
            Sk::While(c, b) => {
                let c = self.ex(c, false, 0);
                self.line(&format!("while {c} {{"));
                self.block(b);
                self.line("}")
            }
            Sk::WhileLet(p, e, b) => {
                let h = format!("while let {} = {} {{", self.pat(p, &e.t), self.ex(e, false, 0));
                self.line(&h);
                self.block(b);
                self.line("}")
            }
            Sk::Loop(b) => {
                self.line("loop {");
                self.block(b);
                self.line("}")
            }
            Sk::For(n, a, b, body) => {
                let (ka, kb) = self.two(a, b, false);
                let h = format!("for {n} in {}..{} {{", self.ex(a, ka, 5), self.ex(b, kb, 5));
                self.line(&h);
                self.block(body);
                self.line("}")
            }
            Sk::Each(n, places, e, body) => {
                let h = format!("for {} in {}{} {{", n.trim_end_matches(".*"), if *places { "&" } else { "" }, self.ex(e, false, if *places { 11 } else { 0 }));
                self.line(&h);
                self.block(body);
                self.line("}")
            }
            Sk::Match(e, l) => {
                let h = format!("match {} {{", self.ex(e, false, 0));
                self.line(&h);
                self.deep += 1;
                for (p, b) in l {
                    let p = self.pat(p, &e.t);
                    self.line(&format!("{p} => {{"));
                    self.block(b);
                    self.line("}")
                }
                self.deep -= 1;
                self.line("}")
            }
            Sk::Block(b) => {
                self.line("{");
                self.block(b);
                self.line("}")
            }
            Sk::Break => self.line("break"),
            Sk::Continue => self.line("continue"),
            Sk::Return(None) => self.line("return"),
            Sk::Return(Some(e)) => {
                let e = self.ex(e, true, 0);
                self.line(&format!("return {e}"))
            }
            Sk::Print(l) => {
                let l: String = l.iter().map(|(e, how)| format!("{{{}{how}}} ", self.ex(e, false, 0))).collect();
                self.line(&format!("print(\"{}\\n\")", l.trim_end()))
            }
            Sk::Assert(e) => {
                let e = self.ex(e, false, 0);
                self.line(&format!("assert({e})"))
            }
        }
    }
    fn other(&mut self, b: &[S]) {
        if !b.is_empty() {
            self.line("} else {");
            self.block(b)
        }
        self.line("}")
    }
}
/// The expressions right inside one.
pub fn kids(e: &mut Ex) -> Vec<&mut Ex> {
    match &mut e.k {
        K::Num(_) | K::Var(_) | K::Const(..) | K::Text(_) | K::Closure(..) => vec![],
        K::Field(a, _) | K::Len(a) | K::Neg(a) | K::Com(a) | K::Not(a) | K::Conv(_, a) | K::Abs(a) | K::Lend(a) | K::Pop(a) | K::Try(a) | K::Block(_, a) => vec![a],
        K::Index(a, b) | K::Bin(_, a, b) | K::Min(a, b) | K::Max(a, b) | K::Replace(a, b) | K::Push(a, b) => vec![a, b],
        K::Cut(a, b, c) => [Some(a), b.as_mut(), c.as_mut()].into_iter().flatten().map(|b| &mut **b).collect(),
        K::Call(_, l) | K::Make(_, l) | K::New(_, l) => l.iter_mut().collect(),
        K::If(a, b, c) => vec![a, b, c],
        K::Match(a, l) => std::iter::once(&mut **a).chain(l.iter_mut().map(|l| &mut l.1)).collect(),
        K::Chain(a, l, end) => std::iter::once(&mut **a).chain(l.iter_mut().flat_map(|l| &mut l.args)).chain(&mut end.args).collect(),
    }
}
/// The expressions of a statement, and the blocks right inside it.
pub fn parts(s: &mut S) -> (Vec<&mut Ex>, Vec<&mut Vec<S>>) {
    match &mut s.k {
        Sk::Let { e, .. } | Sk::Apart(_, e) | Sk::Do(e) | Sk::Return(Some(e)) | Sk::Assert(e) => (vec![e], vec![]),
        Sk::Set(a, _, b) => (vec![a, b], vec![]),
        Sk::If(c, a, b) => (vec![c], vec![a, b]),
        Sk::IfLet(_, e, c, a, b) => (std::iter::once(e).chain(c).collect(), vec![a, b]),
        Sk::LetElse(_, e, b) | Sk::While(e, b) | Sk::WhileLet(_, e, b) | Sk::Each(_, _, e, b) => (vec![e], vec![b]),
        Sk::Loop(b) | Sk::Block(b) => (vec![], vec![b]),
        Sk::For(_, x, y, b) => (vec![x, y], vec![b]),
        Sk::Match(e, l) => (vec![e], l.iter_mut().map(|l| &mut l.1).collect()),
        Sk::Break | Sk::Continue | Sk::Return(None) => (vec![], vec![]),
        Sk::Print(l) => (l.iter_mut().map(|l| &mut l.0).collect(), vec![]),
    }
}
/// Every expression from the outside in, and every block, until one of them says that it is done.
pub fn walk_ex(e: &mut Ex, ex: &mut dyn FnMut(&mut Ex) -> bool, block: &mut dyn FnMut(&mut Vec<S>) -> bool) -> bool {
    if ex(e) { return true }
    if let K::Closure(_, b) | K::Block(b, _) = &mut e.k && walk(b, ex, block) { return true }
    kids(e).into_iter().any(|k| walk_ex(k, ex, block))
}
pub fn walk(b: &mut Vec<S>, ex: &mut dyn FnMut(&mut Ex) -> bool, block: &mut dyn FnMut(&mut Vec<S>) -> bool) -> bool {
    if block(b) { return true }
    b.iter_mut().any(|s| {
        let (l, m) = parts(s);
        l.into_iter().any(|e| walk_ex(e, ex, block)) || m.into_iter().any(|b| walk(b, ex, block))
    })
}
