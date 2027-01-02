//! Type inference and checking, one function at a time, then lowering to `ir`.
//!
//! Every integer literal and every `var`/`let` without a type starts as an unknown;
//! using it with a typed value fixes it. What is still unknown at the end of the
//! function gets a default, so inference never crosses a function boundary.
use crate::ast::{Room, self, BinOp, EK, Expr, GOES_ON, Item, Lend, SK, Stmt, TK, Top, TyE, UnOp};
use crate::ir::{self, Base, Datum, Ex, K, Op, Rel, S, V};
use crate::{Res, err, opt};
use std::collections::HashMap;
use std::rc::Rc;
/// In front of the function that `for` asks.
const NEXT: &str = ".next ";
/// The variable that is there as long as an `atomic { }` is. No program can write this name.
pub(crate) const HELD: &str = "atomic { }";

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Ty {
    U8, I8, U16, I16, U32, I32,
    /// As wide as an address: here a word like `U16`, but another type. Once all types are known
    /// it is one, see `plain_words`.
    Usize,
    Bool, Void,
    Ptr(Rc<Ty>),
    /// &T or, with true, &mut T: where something is that somebody else has. Like a slice of one element.
    Lent(Rc<Ty>, bool),
    /// Leads to a node, which `new` has made: always there, and always of the kind it was made as.
    Ref(Rc<Ty>),
    Arr(u32, Rc<Ty>),
    /// Address and number of elements, two words.
    Slice(Rc<Ty>, bool),
    /// Up to so many elements in place: how many there are, then room for all.
    List(u32, Rc<Ty>),
    /// Address of a function; as the type of a lent parameter also the place of outer variables.
    Fn(Rc<FnTy>),
    Clo(Rc<FnTy>),
    /// Definition and type arguments.
    Struct(usize, Rc<Vec<Ty>>),
    Enum(usize, Rc<Vec<Ty>>),
    /// Type parameter, only inside a definition.
    Param(usize),
    /// Not known yet.
    Var(usize),
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FnTy {
    pub params: Vec<Ty>,
    pub ret: Ty,
}
impl FnTy {
    /// How each parameter is lent.
    pub fn lent(&self) -> impl Iterator<Item = Lend> {
        self.params.iter().map(Ty::lent)
    }
}
impl Ty {
    pub fn lent(&self) -> Lend {
        match self {
            Ty::Lent(_, true) => Lend::Write,
            Ty::Lent(_, false) | Ty::Clo(_) => Lend::Read,
            _ => Lend::No,
        }
    }
}
impl Clo {
    pub(crate) fn kind(&self) -> Rc<FnTy> {
        self.ty.clone()
    }
}
impl Cx {
    /// How long each text of the program is.
    pub(crate) fn texts(&self) -> Vec<usize> {
        self.strs.iter().map(|s| s.len()).collect()
    }
    pub(crate) fn fn_name(&self, f: usize) -> String {
        self.fn_ids.iter().find(|x| *x.1 == f).map_or("?".into(), |x| x.0.clone())
    }
    pub(crate) fn file(&self) -> Rc<str> {
        self.file.clone()
    }
    pub(crate) fn is_extern(&self, f: usize) -> bool {
        self.outside.contains(&f)
    }
    /// A mistake with views. They are told when there are no others; of a function only the first.
    pub(crate) fn view(&self, line: u32, msg: impl Into<String>) {
        self.mistake(Some(2), line, msg)
    }
    /// The rule is one of the eight, 0 where that cannot be told, or nothing if it is another one.
    pub(crate) fn mistake(&self, rule: Option<u8>, line: u32, msg: impl Into<String>) {
        self.found.borrow_mut().push(crate::Error { line, msg: msg.into(), file: Some(self.file.clone()), more: vec![], rule })
    }
    /// The function is named here; an `unsafe fn` only in `unsafe { }`.
    fn usable(&self, f: usize, line: u32) -> Res<()> {
        self.used.set(self.used.get() || self.bare.contains(&f));
        if let Some(h) = self.handlers.iter().find(|h| h.1 == f) {
            return err(line, format!("'{}' is only called by the interrupt; put what it does into another interrupt fn, and use that", h.0));
        }
        if self.bare.contains(&f) && self.open == 0 {
            return err(line, format!("'{}' is an unsafe fn: write unsafe {{ }} around what uses it", self.fn_name(f)));
        }
        // It may keep what it gets. The one around it was made for it.
        if self.fn_ids.get("main") == Some(&f) && self.roots.contains(&f) {
            return err(line, "'main' is only called by the system; put what it does into another fn, and use that");
        }
        Ok(())
    }
    /// Raw memory, which is only touched in `unsafe { }`.
    fn raw(&self, line: u32, what: &str) {
        self.used.set(true);
        self.follows.set(true);
        if self.open == 0 {
            self.mistake(None, line, format!("{what} is only used in unsafe {{ }}"))
        }
    }
}
impl Ty {
    /// What is left of the value in this type.
    fn cut(&self, v: i64) -> i64 {
        match self {
            Ty::U8 => v as u8 as i64,
            Ty::I8 => v as i8 as i64,
            Ty::U16 | Ty::Usize => v as u16 as i64,
            Ty::I16 => v as i16 as i64,
            Ty::U32 => v as u32 as i64,
            Ty::I32 => v as i32 as i64,
            _ => v,
        }
    }
    pub(crate) fn int(&self) -> bool {
        matches!(self, Ty::U8 | Ty::I8 | Ty::U16 | Ty::I16 | Ty::U32 | Ty::I32 | Ty::Usize)
    }
    pub(crate) fn signed(&self) -> bool {
        matches!(self, Ty::I8 | Ty::I16 | Ty::I32)
    }
    /// Four bytes: worked on as two words.
    pub(crate) fn wide(&self) -> bool {
        matches!(self, Ty::U32 | Ty::I32)
    }
    /// Kept in two variables and passed as two words: high and low, or address and length.
    pub(crate) fn pair(&self) -> bool {
        self.wide() || matches!(self, Ty::Slice(..))
    }
    pub(crate) fn range(&self) -> (i64, i64) {
        match self {
            Ty::U8 => (0, 255),
            Ty::I8 => (-128, 127),
            Ty::U16 | Ty::Usize => (0, 65535),
            Ty::U32 => (0, 0xffff_ffff),
            Ty::I32 => (-0x8000_0000, 0x7fff_ffff),
            _ => (-32768, 32767),
        }
    }
}
#[derive(Debug, Clone)]
enum Slot {
    Any,
    Int,
    Is(Ty),
}
#[derive(Debug, Clone)]
pub(crate) struct StructDef {
    pub name: String,
    params: Vec<String>,
    pub fields: Vec<(String, Ty)>,
    /// The fields are there.
    known: bool,
    pub own: bool,
    /// What is called with a value that nobody has taken when its variable ends.
    pub drop: Option<usize>,
    /// What a `for` calls to get the next value.
    pub next: Option<usize>,
    /// Its values are nodes: made by `new` only, and reached by a ref only.
    pub node: bool,
    /// What gives the memory for them. Of an own struct: the nodes with memory from there go when
    /// a value of it goes, so it is a mark.
    pub room: Option<Giver>,
    module: usize,
}
/// The variable with what an arena knows of a kind of node.
fn kind_of(name: &str, variant: usize) -> String {
    format!("{name}${variant}")
}
/// What gives the memory of a node.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Giver {
    /// This unsafe function.
    Fn(usize),
    /// The arena in this global variable.
    Arena(usize),
}
/// In memory: a tag byte, then the values; the size is that of the largest variant.
#[derive(Debug, Clone)]
pub(crate) struct EnumDef {
    pub name: String,
    params: Vec<String>,
    /// The names of what all variants have; their values stand first in each of `variants`.
    pub common: Vec<String>,
    pub variants: Vec<(String, Vec<Ty>)>,
    known: bool,
    pub node: bool,
    pub room: Option<Giver>,
    module: usize,
}
#[derive(Debug, Clone)]
struct CVal {
    v: i64,
    ty: Option<Ty>,
    /// From a `~` of a literal: the type it gets may cut it.
    any: bool,
}
#[derive(Debug, Clone)]
pub(crate) struct TE {
    pub k: TEK,
    pub ty: Ty,
    pub line: u32,
}
#[derive(Debug, Clone)]
pub(crate) enum TEK {
    Int(i64),
    Local(V),
    Global(usize),
    Str(usize),
    Deref(Box<TE>),
    /// The bool tells whether the base is an array in place (else a pointer value).
    Index(Box<TE>, Box<TE>, bool),
    Field(Box<TE>, usize),
    Bin(BinOp, Box<TE>, Box<TE>),
    Un(UnOp, Box<TE>),
    Cast(Box<TE>),
    Call(usize, Vec<TE>),
    /// & or &mut: whether it says that this may be changed.
    Addr(Box<TE>, bool),
    /// Build an enum (variant number) or a struct from its values.
    Make(Option<usize>, Vec<TE>),
    /// Put a value in a place; what was there is the result.
    Replace(Box<TE>, Box<TE>),
    Func(usize),
    CallP(Box<TE>, Vec<TE>),
    /// Lent where a function is wanted.
    Closure(usize),
    Plain(Box<TE>),
    /// A place whose address is known, only while lowering.
    At(Ex),
    /// A value that was worked out, only while lowering; the high word of one with two.
    Is(Ex, Ex),
    /// Statements that come first, then the value.
    Do(Vec<TS>, Box<TE>),
    /// Address and length make a slice; the bool picks the address of one, or its length.
    Slice(Box<TE>, Box<TE>),
    Half(Box<TE>, bool),
    /// A list with nothing in it.
    Empty,
    /// Show a text and stop.
    Panic(Box<TE>),
    /// A value that has to be less than another, or no more if the bool is set; else the program stops.
    Check(Box<TE>, Box<TE>, bool),
    /// A text or a value written by print, or put into the buffer of format at a place in it.
    Show(Box<TE>, Option<i64>, Vec<TE>),
}
#[derive(Debug, Clone)]
pub(crate) enum TS {
    /// l = l op r; calls in l happen once.
    Update(TE, TE),
    /// A new variable whose value is built in place.
    Init(TE, TE),
    Set(TE, TE),
    Expr(TE),
    If(TE, Vec<TS>, Vec<TS>),
    While(TE, Vec<TS>),
    /// The bool: no `break` leaves it, but for those that give the caller a value.
    Loop(Vec<TS>, bool),
    /// While the first holds (for the first turn too if the bool is set): body, and what
    /// comes after each turn.
    Steps(Option<TE>, bool, Vec<TS>, Vec<TS>),
    For(V, TE, TE, Vec<TS>),
    /// pointer variable, element variable (by value) or none, array, length
    Each(V, Option<V>, TE, u32, Vec<TS>),
    Match(TE, Vec<(Vec<i64>, Vec<TS>)>, Vec<TS>, bool),
    /// Enum: tags, variables with the number of the value they take, body.
    MatchE(TE, Vec<(Vec<i64>, Vec<(V, usize)>, Vec<TS>)>, Vec<TS>, bool),
    Break,
    Continue,
    Return(Option<TE>),
    /// Take a struct apart: variables with the number of their field.
    Take(TE, Vec<(V, usize)>),
    /// Nothing gets here: a call before it does not come back.
    Never,
    /// In a condition that takes values with an owner: it does not hold, and what it has taken so
    /// far ends here. Does nothing by itself: the value of the condition says so already.
    Fail,
    /// A variable without a value, and the end of variables.
    Decl(V),
    End(Vec<V>),
    /// A place where values may be dropped, only while `moves` is at work.
    Point(usize),
}
/// What a variable is there for.
#[derive(Clone, Copy, PartialEq, Debug)]
pub(crate) enum Kind {
    /// It has a name in the source.
    Named,
    /// It walks over what a `for` goes through, for a name in the source.
    Walks,
    /// What a pattern takes apart, which is there as long as the names are.
    Kept,
    /// Another name of the compiler: it is there while the statement is.
    Made,
}
#[derive(Debug, Clone)]
pub(crate) struct LVar {
    pub name: String,
    pub kind: Kind,
    pub ty: Ty,
    mutable: bool,
    pub addr_taken: bool,
    pub line: u32,
    /// The name stands for what the pointer points to.
    pub lent: Lend,
    /// Number of the closure it belongs to, 0 for the function itself.
    pub level: usize,
    pub param: bool,
    /// A closure inside uses it, so it lives in memory with the others of its kind.
    pub caught: bool,
    /// A pointer that stays what it is: a number in the source.
    number: Option<u16>,
}
pub(crate) struct Clo {
    parent: usize,
    pub params: Vec<V>,
    pub body: Vec<TS>,
    ty: Rc<FnTy>,
    /// The variable that holds the place of the outer variables.
    env: V,
    /// Outer variables it uses, with the line.
    pub caught: Vec<(V, u32)>,
    /// The first one that it names, also when only for the length of an array.
    names: Option<(V, u32)>,
}
#[derive(Default)]
pub(crate) struct Cx {
    range: crate::codegen::Range,
    pub structs: Vec<StructDef>,
    struct_ids: HashMap<String, usize>,
    pub enums: Vec<EnumDef>,
    pub(crate) enum_ids: HashMap<String, usize>,
    /// Type parameters of the definition being read.
    tparams: Vec<String>,
    /// Without a value as long as that is not worked out.
    consts: HashMap<String, Option<CVal>>,
    /// The names that the constants of each file have there.
    consts_of: std::collections::HashSet<(usize, String)>,
    pub globals: Vec<(String, Ty, bool, Option<u16>)>,
    pub(crate) global_ids: HashMap<String, usize>,
    pub sigs: Vec<Rc<FnTy>>,
    /// Kinds of calls through values.
    kinds: Vec<ir::Sig>,
    /// Closures, numbered after the functions.
    closures: Vec<ir::Func>,
    funcs: usize,
    pub fn_ids: HashMap<String, usize>,
    /// Functions that do not come back.
    pub(crate) never: std::collections::HashSet<usize>,
    strs: Vec<Vec<u8>>,
    notes: Vec<crate::Error>,
    /// File of the item at hand, its name, and functions that only their own file may call.
    module: usize,
    file: Rc<str>,
    /// Files that begin with `unsafe`.
    /// How many `unsafe { }` are around this.
    open: usize,
    /// Whether something was there that needs it.
    used: std::cell::Cell<bool>,
    /// Whether the function at hand follows a pointer: nobody knows where what it gives leads.
    pub(crate) follows: std::cell::Cell<bool>,
    outside: std::collections::HashSet<usize>,
    /// Written `unsafe fn`.
    bare: std::collections::HashSet<usize>,
    pub(crate) roots: std::collections::HashSet<usize>,
    /// Written `interrupt fn`, and those of them that an interrupt calls.
    interrupt: std::collections::HashSet<usize>,
    handlers: Vec<(String, usize)>,
    /// Written `atomic var`.
    pub(crate) atomic: std::collections::HashSet<usize>,
    /// Into which parameters what a function gives may lead; `None`: nothing was said.
    pub froms: Vec<Option<Vec<usize>>>,
    /// Mistakes with views, of the function at hand.
    pub found: std::cell::RefCell<Vec<crate::Error>>,
    pub(crate) safe: std::cell::RefCell<crate::safe::calls::Flows>,
    /// The program as the rules see it.
    pub(crate) core: std::cell::RefCell<crate::safe::unfold::Core>,
    /// Nesting of layouts, to stop at types that contain themselves.
    depth: std::cell::Cell<u32>,
}

pub fn check(items: &[Top], range: crate::codegen::Range) -> Res<ir::Program> {
    crate::safe::trees::begin();
    let mut cx = Cx { range, ..Cx::default() };
    let mut file: Rc<str> = "".into();
    let r = all(&mut cx, items, &mut file);
    r.map_err(|e| e.in_file(&file))
}
/// The names that a constant or the size of a type is worked out from. `whole`: only behind an
/// address, where nothing but the lengths of arrays matters, it is not asked for.
fn needs<'a>(t: &'a TyE, whole: bool, out: &mut Vec<&'a str>) {
    match &t.k {
        TK::Name(n) if whole => out.push(n),
        TK::Name(_) => (),
        TK::Gen(n, a) => {
            if whole {
                out.push(n)
            }
            a.iter().for_each(|t| needs(t, whole, out))
        }
        TK::Ptr(t) | TK::Lent(t, _) | TK::Ref(t) | TK::Slice(t, _) => needs(t, false, out),
        TK::Arr(n, t) | TK::List(n, t) => {
            counts(n, out);
            // Whether something in a list has an owner is asked at once.
            needs(t, whole || matches!(&t.k, TK::List(..)), out)
        }
        TK::Fn(p, r) => p.iter().map(|p| &p.0).chain(r.as_deref()).for_each(|t| needs(t, false, out)),
    }
}
fn as_usize(a: &Expr, line: u32) -> Expr {
    Expr { k: EK::As(Box::new(a.clone()), TyE { k: TK::Name("usize".into()), line }), line }
}
fn counts<'a>(e: &'a Expr, out: &mut Vec<&'a str>) {
    match &e.k {
        EK::Name(n) => out.push(n),
        EK::SizeOf(t) => needs(t, true, out),
        EK::As(a, t) => {
            counts(a, out);
            needs(t, false, out)
        }
        EK::Call(n, a) if n == "usize" => a.iter().for_each(|a| counts(a, out)),
        EK::Un(_, a) | EK::Field(a, _) => counts(a, out),
        EK::Bin(_, a, b) => {
            counts(a, out);
            counts(b, out)
        }
        _ => (),
    }
}
fn define(cx: &mut Cx, items: &[Top], n: usize, names: &HashMap<&str, usize>, seen: &mut [bool], file: &mut Rc<str>) -> Res<()> {
    // One that is still being worked out has no value yet: who needs it says so.
    if std::mem::replace(&mut seen[n], true) {
        return Ok(());
    }
    let top = &items[n];
    let mut first = vec![];
    match &top.item {
        Item::Const { ty, val, .. } => {
            counts(val, &mut first);
            ty.iter().for_each(|t| needs(t, false, &mut first))
        }
        Item::Struct { fields, .. } => fields.iter().for_each(|f| needs(&f.1, true, &mut first)),
        Item::Enum { common, variants, .. } => common.iter().map(|c| &c.1).chain(variants.iter().flat_map(|v| &v.1)).for_each(|t| needs(t, true, &mut first)),
        _ => return Ok(()),
    }
    for f in first {
        match names.get(f) {
            Some(k) => define(cx, items, *k, names, seen, file)?,
            // A variant: those that have it.
            None => {
                for (k, x) in items.iter().enumerate() {
                    if matches!(&x.item, Item::Enum { variants, .. } if variants.iter().any(|v| v.0 == f)) {
                        define(cx, items, k, names, seen, file)?
                    }
                }
            }
        }
    }
    *file = top.file.clone();
    cx.module = top.module;
    cx.file = top.file.clone();
    match &top.item {
        Item::Const { name, ty, val, .. } => {
            let mut c = cx.cval(val)?;
            if let Some(t) = ty {
                let t = cx.ty(t)?;
                if c.ty.as_ref().map_or(!t.int(), |c| *c != t) {
                    return err(val.line, format!("expected {}, found {}", cx.show(&t), c.ty.as_ref().map_or("an integer".into(), |c| cx.show(c))));
                }
                if c.any {
                    c = CVal { v: t.cut(c.v), ty: None, any: false }
                }
                if t.int() && !(t.range().0..=t.range().1).contains(&c.v) {
                    return err(val.line, format!("{} does not fit in {}", c.v, cx.show(&t)));
                }
                c.ty = Some(t)
            }
            cx.consts.insert(name.clone(), Some(c));
        }
        Item::Struct { name, params, fields, .. } => {
            cx.tparams = params.clone();
            let mut v = Vec::new();
            for (n, t) in fields {
                v.push((n.clone(), cx.ty(t)?))
            }
            cx.tparams.clear();
            let id = cx.struct_ids[name];
            cx.structs[id].fields = v;
            cx.structs[id].known = true
        }
        Item::Enum { name, params, common, variants, .. } => {
            cx.tparams = params.clone();
            let first: Vec<Ty> = common.iter().map(|c| cx.ty(&c.1)).collect::<Res<_>>()?;
            let mut v: Vec<(String, Vec<Ty>)> = Vec::new();
            for (n, tys, l) in variants {
                if v.iter().any(|v| v.0 == *n) {
                    return err(*l, format!("variant '{n}' is there twice"));
                }
                v.push((n.clone(), first.iter().cloned().map(Ok).chain(tys.iter().map(|t| cx.ty(t))).collect::<Res<_>>()?))
            }
            cx.tparams.clear();
            let id = cx.enum_ids[name];
            cx.enums[id].variants = v;
            cx.enums[id].known = true
        }
        _ => (),
    }
    Ok(())
}
fn all(cx: &mut Cx, items: &[Top], file: &mut Rc<str>) -> Res<ir::Program> {
    let mut seen: HashMap<&str, u32> = HashMap::new();
    for top in items {
        *file = top.file.clone();
        cx.module = top.module;
        cx.file = top.file.clone();
        let it = &top.item;
        let (n, l) = match it {
            Item::Func(f) => (&f.name, f.line),
            Item::Global { name, line, .. } | Item::Const { name, line, .. } | Item::Struct { name, line, .. } | Item::Enum { name, line, .. } => (name, *line),
        };
        if matches!(n.as_str(), "u8" | "i8" | "u16" | "i16" | "u32" | "i32" | "bool") {
            return err(l, format!("'{n}' is a built-in type"));
        }
        if let Some(p) = seen.insert(n, l) {
            return err(l, format!("'{n}' is already defined on line {p}"));
        }
        match it {
            Item::Struct { name, params, own, room, next, .. } => {
                if let Some(Room { line: l, .. }) = room && !params.is_empty() {
                    return err(*l, "what ends in new or from cannot have type parameters");
                }
                if let (Some(Room { line: l, .. }), Some(_), true) = (room, next, *own) {
                    return err(*l, "an own struct that ends in from cannot have a next");
                }
                cx.struct_ids.insert(name.clone(), cx.structs.len());
                cx.structs.push(StructDef { name: name.clone(), params: params.clone(), fields: vec![], known: false, own: *own, drop: None, next: None, node: room.is_some() && !own, room: None, module: top.module })
            }
            Item::Enum { name, params, common, variants, room, line } => {
                if let Some(Room { line: l, .. }) = room && !params.is_empty() {
                    return err(*l, "what ends in new cannot have type parameters");
                }
                if room.is_none() && !common.is_empty() {
                    return err(*line, "only an enum that ends in new has fields that all variants share");
                }
                if variants.is_empty() || variants.len() > 256 {
                    return err(*line, "an enum has 1 to 256 variants");
                }
                cx.enum_ids.insert(name.clone(), cx.enums.len());
                cx.enums.push(EnumDef { name: name.clone(), params: params.clone(), common: common.iter().map(|c| c.0.clone()).collect(), variants: vec![], known: false, node: room.is_some(), room: None, module: top.module })
            }
            Item::Const { name, .. } => {
                cx.consts_of.insert((top.module, name.clone()));
                cx.consts.insert(name.clone(), None);
            }
            _ => (),
        }
    }
    // Constants and types, each behind those that it needs.
    let names: HashMap<&str, usize> = items.iter().enumerate().filter_map(|(n, top)| match &top.item {
        Item::Const { name, .. } | Item::Struct { name, .. } | Item::Enum { name, .. } => Some((name.as_str(), n)),
        _ => None,
    }).collect();
    let mut seen = vec![false; items.len()];
    for n in 0..items.len() {
        define(cx, items, n, &names, &mut seen, file)?
    }
    for top in items {
        *file = top.file.clone();
        let (t, line) = match &top.item {
            Item::Struct { name, params, line, .. } => (Ty::Struct(cx.struct_ids[name], Rc::new(vec![Ty::U8; params.len()])), *line),
            Item::Enum { name, params, line, .. } => (Ty::Enum(cx.enum_ids[name], Rc::new(vec![Ty::U8; params.len()])), *line),
            _ => continue,
        };
        if cx.endless(&t, 0) {
            return err(line, "this type contains itself; use a pointer");
        }
    }
    for top in items {
        *file = top.file.clone();
        cx.module = top.module;
        cx.file = top.file.clone();
        let it = &top.item;
        if let Item::Func(f) = it {
            let ret = f.ret.clone().map(Box::new);
            let t = cx.fn_ty(&f.params.iter().map(|p| (p.1.clone(), p.2)).collect::<Vec<_>>(), &ret)?;
            for t in t.params.iter().chain([&t.ret]).filter(|t| !matches!(t, Ty::Void | Ty::Clo(_))) {
                cx.size(t, f.line)?;
            }
            if f.name == "main" {
                let ok = match &t.params[..] {
                    [] => true,
                    [Ty::Slice(a, _)] => matches!(&**a, Ty::Slice(b, false) if **b == Ty::U8),
                    _ => false,
                };
                if !ok || !matches!(t.ret, Ty::Void | Ty::U8) {
                    return err(f.line, "main is written fn main(), with (args: [][]u8) for the arguments and -> u8 for a result if it needs them");
                }
            }
            if f.never {
                cx.never.insert(cx.sigs.len());
            }
            if f.bare {
                cx.bare.insert(cx.sigs.len());
            }
            if f.interrupt {
                cx.interrupt.insert(cx.sigs.len());
            }
            if let Some(h) = f.handler() {
                if !t.params.is_empty() || t.ret != Ty::Void || f.text.is_some() || f.bare || f.never {
                    return err(f.line, format!("the interrupt gives nothing and takes nothing: interrupt fn {h}() {{ ... }}"));
                }
                cx.handlers.push((h.into(), cx.sigs.len()))
            }
            if f.root {
                cx.roots.insert(cx.sigs.len());
            }
            if f.text.is_some() {
                cx.outside.insert(cx.sigs.len());
            }
            let from = crate::safe::types::leads(cx, f, &t)?;
            cx.froms.push(from);
            cx.fn_ids.insert(f.name.clone(), cx.sigs.len());
            cx.sigs.push(t)
        }
    }
    cx.funcs = cx.sigs.len();
    // Those are known when all variables are.
    let mut arenas = vec![];
    // `unsafe` stands in front of its name.
    let gives = |cx: &mut Cx, r: &Room| -> Res<usize> {
        let Some(&f) = cx.fn_ids.get(&r.name) else { return err(r.line, format!("there is no fn '{}'", r.name)) };
        cx.open += 1;
        let y = cx.usable(f, r.line);
        cx.open -= 1;
        y.map(|_| f)
    };
    for top in items {
        *file = top.file.clone();
        cx.module = top.module;
        let (name, r, line, is_enum) = match &top.item {
            // A mark: nodes with memory from there go with it.
            Item::Struct { name, own: true, room: Some(r), .. } => {
                let f = gives(cx, r)?;
                if cx.sigs[f].ret != Ty::Ptr(Rc::new(Ty::U8)) {
                    return err(r.line, format!("'{}' has to be a fn that gives *u8, the memory that goes with a value of this", r.name));
                }
                cx.structs[cx.struct_ids[name]].room = Some(Giver::Fn(f));
                continue;
            }
            Item::Struct { name, room: Some(r), line, .. } => (name, r, *line, false),
            Item::Enum { name, room: Some(r), line, .. } => (name, r, *line, true),
            _ => continue,
        };
        if r.arena {
            arenas.push((top, name, r, is_enum));
        } else {
            let f = gives(cx, r)?;
            let s = &cx.sigs[f];
            if s.params[..] != [Ty::Usize] || s.ret != Ty::Ptr(Rc::new(Ty::U8)) {
                return err(r.line, format!("'{}' has to be a fn(usize) -> *u8, which gives so many bytes", r.name));
            }
            cx.lies_in(name, is_enum, Giver::Fn(f))
        }
        let t = if is_enum { Ty::Enum(cx.enum_ids[name], Rc::default()) } else { Ty::Struct(cx.struct_ids[name], Rc::default()) };
        if cx.own(&t) {
            return err(line, "a node cannot hold what has an owner: nobody would close it when the nodes are thrown away");
        }
    }
    for top in items {
        *file = top.file.clone();
        cx.file = top.file.clone();
        cx.module = top.module;
        let Item::Struct { name, own, params, drop, next, line, .. } = &top.item else { continue };
        let id = cx.struct_ids[name];
        if *own && drop.is_none() {
            return err(*line, format!("an own struct names what drops it: own struct {name} {{ ... }} drop close"));
        }
        if !params.is_empty() && (*own || next.is_some()) {
            return err(*line, "a struct that names its drop or next cannot have type parameters");
        }
        let this = |t: &Ty| matches!(t, Ty::Struct(i, _) if *i == id);
        if let Some((d, at)) = drop {
            let Some(&f) = cx.fn_ids.get(d) else { return err(*at, format!("there is no fn '{d}'")) };
            cx.usable(f, *at)?;
            let s = &cx.sigs[f];
            if !matches!(&s.params[..], [t] if this(t)) || cx.own(&s.ret) {
                return err(*at, format!("'{d}' has to be a fn that takes a {name} and nothing else"));
            }
            cx.structs[id].drop = Some(f)
        }
        if let Some((n, at)) = next {
            let Some(&f) = cx.fn_ids.get(n) else { return err(*at, format!("there is no fn '{n}'")) };
            cx.usable(f, *at)?;
            let s = &cx.sigs[f];
            if !matches!(&s.params[..], [Ty::Lent(t, true)] if this(t)) || !matches!(&s.ret, Ty::Enum(o, _) if cx.enums[*o].name == "Option") {
                return err(*at, format!("'{n}' has to be a fn(&mut {name}) -> Option<...>"));
            }
            cx.structs[id].next = Some(f)
        }
    }
    let mut globals = Vec::new();
    for top in items {
        *file = top.file.clone();
        cx.module = top.module;
        cx.file = top.file.clone();
        let it = &top.item;
        if let Item::Global { name, mutable, atomic, ty, init, line } = it {
            let (t, init) = cx.global(ty, init, *line)?;
            let size = cx.size(&t, *line)?;
            if *atomic {
                if let Some(x) = cx.elsewhere(&t) {
                    return err(*line, format!("an atomic var cannot hold {}: what that leads to is not kept from the interrupts", cx.show(&x)));
                }
                cx.atomic.insert(cx.globals.len());
            }
            if cx.own(&t) && !cx.empty(&t) {
                return err(*line, format!("a global starts as zeros, which would make a {} out of nothing; use Option<...>, which starts as None", cx.show(&t)));
            }
            if init.is_none() && cx.points(&t) {
                return err(*line, cx.unset(name, &t))
            }
            cx.global_ids.insert(name.clone(), cx.globals.len());
            // A pointer that never changes and is a number in the source may lead to a device:
            // who follows it has to see that.
            let to = match init.as_deref() {
                Some([Datum::Byte(h), Datum::Byte(l)]) if !mutable && matches!(t, Ty::Ptr(_)) => Some((*h as u16) << 8 | *l as u16),
                _ => None,
            };
            cx.globals.push((name.clone(), t, *mutable, to));
            globals.push(ir::Global { name: name.clone(), size, init })
        }
    }
    for (top, name, r, is_enum) in arenas {
        *file = top.file.clone();
        let t = if is_enum { Ty::Enum(cx.enum_ids[name], Rc::default()) } else { Ty::Struct(cx.struct_ids[name], Rc::default()) };
        let Some(&g) = cx.global_ids.get(&r.name) else {
            return err(r.line, match cx.fn_ids.get(&r.name) {
                Some(_) => format!("nobody checks that the memory from '{0}' is free: write new unsafe {0}", r.name),
                None => format!("there is no var '{}'", r.name),
            });
        };
        if !matches!(cx.globals[g].1, Ty::Struct(i, _) if Some(i) == cx.comes("Arena")) || !cx.globals[g].2 {
            return err(r.line, format!("'{}' has to be an arena: var {0}: arena.Arena", r.name));
        }
        if cx.atomic.contains(&g) {
            return err(r.line, format!("the nodes in '{}' are used anywhere, so this cannot be an atomic var", r.name));
        }
        cx.lies_in(name, is_enum, Giver::Arena(g));
        // With marks each kind of node, a type and a variant, has pieces of memory of its own.
        if cx.marks() {
            let t2 = Ty::Struct(cx.comes("Kind").unwrap(), Rc::default());
            let size = cx.size(&t2, r.line)?;
            for k in 0..if let Ty::Enum(i, _) = t { cx.enums[i].variants.len() } else { 1 } {
                let name = kind_of(name, k);
                cx.global_ids.insert(name.clone(), cx.globals.len());
                cx.globals.push((name.clone(), t2.clone(), true, None));
                globals.push(ir::Global { name, size, init: None })
            }
        }
    }
    let (mut funcs, mut wrong) = (Vec::new(), Vec::new());
    // Of the headings, and of what globals begin with, each one counts.
    let mut viewed = cx.found.take();
    cx.core.borrow_mut().early = !viewed.is_empty();
    let mut spare: Vec<Cx> = items.iter().map(|_| Cx::default()).collect();
    let mut read = Vec::new();
    for (top, own) in items.iter().zip(&mut spare) {
        *file = top.file.clone();
        cx.module = top.module;
        cx.file = top.file.clone();
        if let Item::Func(f) = &top.item {
            // It is put aside until all are read, and leaves what is common to all of them.
            std::mem::swap(cx, own);
            let mut c = FnCx::new(own);
            let body = c.read(f);
            std::mem::swap(cx, c.cx);
            match body {
                Ok(body) => read.push((top, f, c, body)),
                Err(e) => wrong.push(e.in_file(file)),
            }
            let found = cx.found.take();
            // The first one of a function may be why there are others.
            if crate::safe::asked::on() { viewed.extend(found) } else { viewed.extend(found.into_iter().min_by_key(|e| e.line)) }
        }
    }
    let reach = match cx.range {
        crate::codegen::Range::Open if wrong.is_empty() => reach(cx, &mut read, &globals),
        _ => Default::default(),
    };
    for (top, f, mut c, body) in read {
        cx.module = top.module;
        cx.file = top.file.clone();
        std::mem::swap(cx, c.cx);
        let g = c.finish(f, body, &reach);
        std::mem::swap(cx, c.cx);
        match g {
            Ok(mut g) => {
                g.text = f.text.clone();
                funcs.push(g)
            }
            Err(e) => wrong.push(e.in_file(&top.file)),
        }
    }
    crate::Error::all(wrong)?;
    crate::safe::asked::keep(&cx.core.borrow());
    viewed.extend(crate::safe::calls::check(cx));
    crate::Error::all(viewed)?;
    funcs.append(&mut cx.closures);
    // Calls through values are numbered after the last function.
    let n = funcs.len();
    for f in &mut funcs {
        fn fix(e: &mut Ex, n: usize) {
            if let K::Call(f, _) = &mut e.k
                && *f >= ir::SIG
            {
                *f = *f - ir::SIG + n
            }
            for k in e.kids_mut() {
                fix(k, n)
            }
        }
        ir::each_ex_mut(&mut f.body, &mut |e| fix(e, n));
        ir::each_s_mut(&mut f.body, &mut |s| {
            if let S::CallE(f, ..) = s
                && *f >= ir::SIG
            {
                *f = *f - ir::SIG + n
            }
        })
    }
    let handlers = cx.handlers.iter().map(|h| (h.0.clone(), cx.fn_name(h.1))).collect();
    Ok(ir::Program { handlers, funcs, globals, sigs: std::mem::take(&mut cx.kinds), strs: std::mem::take(&mut cx.strs), notes: std::mem::take(&mut cx.notes) })
}
/// What the parameters can be of functions that are called by nobody but the functions of their
/// own file.
fn reach(cx: &Cx, read: &mut [(&Top, &ast::Func, FnCx, Vec<TS>)], globals: &[ir::Global]) -> crate::bounds::Reach {
    fn values(b: &mut [TS], out: &mut std::collections::HashSet<usize>) {
        fn ex(e: &mut TE, out: &mut std::collections::HashSet<usize>) {
            if let TEK::Func(f) = e.k {
                out.insert(f);
            }
            if let TEK::Do(b, _) = &mut e.k {
                values(b, out)
            }
            crate::moves::parts_of(e).into_iter().for_each(|e| ex(e, out))
        }
        for s in b {
            let (e, b) = crate::moves::inside_of(s);
            e.into_iter().for_each(|e| ex(e, out));
            b.into_iter().for_each(|b| values(b, out))
        }
    }
    // Somebody has the address of these, or calls them without saying so.
    let mut open: std::collections::HashSet<usize> = cx.structs.iter().filter_map(|s| s.drop).collect();
    open.extend(globals.iter().filter_map(|g| g.init.as_ref()).flatten().filter_map(|d| match d { Datum::Func(f) => Some(*f), _ => None }));
    for (_, _, c, body) in read.iter_mut() {
        c.clos.iter_mut().for_each(|k| values(&mut k.body, &mut open));
        values(body, &mut open)
    }
    let mut all = vec![];
    let mut closed = std::collections::HashSet::new();
    for (top, f, c, body) in read.iter_mut() {
        let id = cx.fn_ids[&f.name];
        if !top.public && f.name != "main" && f.text.is_none() && !open.contains(&id) {
            closed.insert(id);
        }
        all.push((id, f, c, body))
    }
    // The closures of a function are looked at apart from what it is made of.
    let mut clos: Vec<Vec<Clo>> = all.iter_mut().map(|a| std::mem::take(&mut a.2.clos)).collect();
    let mut parts: Vec<_> = all.iter_mut().zip(&mut clos).map(|((id, _, c, body), k)| (*id, &**c, k.iter_mut().map(|k| &mut k.body).chain([&mut **body]).collect())).collect();
    let r = crate::bounds::Reach::new(&mut parts, &closed);
    drop(parts);
    for (a, k) in all.iter_mut().zip(clos) {
        a.2.clos = k
    }
    r
}
impl TE {
    pub(crate) fn place(&self) -> bool {
        matches!(self.k, TEK::Local(_) | TEK::Global(_) | TEK::Deref(_) | TEK::Index(..) | TEK::Field(..))
    }
    /// A place that is there before and after: no part of a value that is made on the spot.
    fn lasts(&self) -> bool {
        match &self.k {
            TEK::Field(b, _) | TEK::Index(b, _, true) => b.lasts(),
            _ => self.place(),
        }
    }
    /// A value being made, not one that already has a place.
    fn fresh(&self) -> bool {
        matches!(self.k, TEK::Make(..) | TEK::Call(..) | TEK::CallP(..) | TEK::Replace(..) | TEK::Do(..) | TEK::Empty)
    }
    pub(crate) fn calls(&self) -> bool {
        match &self.k {
            TEK::Call(..) | TEK::CallP(..) | TEK::Replace(..) | TEK::Do(..) | TEK::Panic(_) | TEK::Check(..) | TEK::Show(..) => true,
            TEK::Plain(a) | TEK::Half(a, _) => a.calls(),
            TEK::Empty | TEK::At(_) | TEK::Is(..) | TEK::Func(_) | TEK::Closure(_) | TEK::Int(_) | TEK::Local(_) | TEK::Global(_) | TEK::Str(_) => false,
            TEK::Deref(a) | TEK::Field(a, _) | TEK::Un(_, a) | TEK::Cast(a) | TEK::Addr(a, _) => a.calls(),
            TEK::Index(a, b, _) | TEK::Bin(_, a, b) | TEK::Slice(a, b) => a.calls() || b.calls(),
            TEK::Make(_, a) => a.iter().any(|a| a.calls()),
        }
    }
    /// The same, but for checks, which only look.
    pub(crate) fn acts(&self) -> bool {
        match &self.k {
            TEK::Check(a, b, _) => a.acts() || b.acts(),
            TEK::Plain(a) | TEK::Half(a, _) | TEK::Deref(a) | TEK::Field(a, _) | TEK::Un(_, a) | TEK::Cast(a) | TEK::Addr(a, _) => a.acts(),
            TEK::Index(a, b, _) | TEK::Bin(_, a, b) | TEK::Slice(a, b) => a.acts() || b.acts(),
            TEK::Make(_, a) => a.iter().any(|a| a.acts()),
            _ => self.calls(),
        }
    }
    /// Built from constants and other such values only.
    pub(crate) fn still(&self) -> bool {
        match &self.k {
            TEK::Int(_) | TEK::Str(_) | TEK::Empty => true,
            TEK::Make(_, a) => a.iter().all(|a| a.still()),
            _ => false,
        }
    }
}
/// The variable in memory that an address belongs to.
fn root(a: &Ex) -> Option<V> {
    match &a.k {
        K::Addr(Base::Local(v), _) => Some(*v),
        K::Elem { base, .. } => root(base),
        K::Bin(Op::Add, a, _) => root(a),
        _ => None,
    }
}
impl Cx {
    pub fn show(&self, t: &Ty) -> String {
        match t {
            Ty::U8 => "u8".into(),
            Ty::I8 => "i8".into(),
            Ty::U16 => "u16".into(),
            Ty::Usize => "usize".into(),
            Ty::I16 => "i16".into(),
            Ty::U32 => "u32".into(),
            Ty::I32 => "i32".into(),
            Ty::Bool => "bool".into(),
            Ty::Void => "nothing".into(),
            Ty::Ptr(t) => format!("*{}", self.show(t)),
            Ty::Lent(t, m) => format!("&{}{}", if *m { "mut " } else { "" }, self.show(t)),
            Ty::Ref(t) => format!("Shared<{}>", self.show(t)),
            Ty::Arr(n, t) => format!("[{n}]{}", self.show(t)),
            Ty::Slice(t, m) => format!("[]{}{}", if *m { "mut " } else { "" }, self.show(t)),
            Ty::List(n, t) => format!("[..{n}]{}", self.show(t)),
            Ty::Struct(i, a) if self.structs[*i].name.starts_with('(') => format!("({})", a.iter().map(|t| self.show(t)).collect::<Vec<_>>().join(", ")),
            Ty::Struct(i, a) => self.structs[*i].name.clone() + &self.show_args(a),
            Ty::Enum(i, a) => self.enums[*i].name.clone() + &self.show_args(a),
            Ty::Fn(f) | Ty::Clo(f) => {
                let p: Vec<String> = f.params.iter().map(|t| self.show(t)).collect();
                let amp = if matches!(t, Ty::Clo(_)) { "&" } else { "" };
                let ret = if f.ret == Ty::Void { String::new() } else { format!(" -> {}", self.show(&f.ret)) };
                format!("{amp}fn({}){ret}", p.join(", "))
            }
            Ty::Param(i) => format!("parameter {i}"),
            Ty::Var(_) => "an unknown type".into(),
        }
    }
    pub(crate) fn size(&self, t: &Ty, line: u32) -> Res<u32> {
        Ok(match t {
            Ty::Arr(n, t) => {
                let s = n * self.size(t, line)?;
                if s > 0xffff {
                    return err(line, "array is larger than the address space");
                }
                s
            }
            Ty::Struct(..) | Ty::Enum(..) | Ty::List(..) => self.layout(t, None, line)?.1,
            Ty::Var(_) | Ty::Param(_) => return err(line, "the size of this type is not known here"),
            Ty::Void => 0,
            Ty::U8 | Ty::I8 | Ty::Bool => 1,
            Ty::U16 | Ty::I16 | Ty::Usize | Ty::Ptr(_) | Ty::Lent(..) | Ty::Ref(_) | Ty::Fn(_) => 2,
            Ty::Clo(_) | Ty::Slice(..) | Ty::U32 | Ty::I32 => 4,
        })
    }
    fn fn_ty(&self, params: &[(TyE, Lend)], ret: &Option<Box<TyE>>) -> Res<Rc<FnTy>> {
        let mut f = FnTy { params: vec![], ret: Ty::Void };
        for (t, lent) in params {
            let t = self.ty(t)?;
            f.params.push(match (t, lent) {
                (t, Lend::No) => t,
                (Ty::Fn(f), _) => Ty::Clo(f),
                (t, _) => Ty::Lent(Rc::new(t), *lent == Lend::Write),
            })
        }
        if let Some(t) = ret {
            f.ret = self.ty(t)?
        }
        Ok(Rc::new(f))
    }
    /// The kind of call for a function type; the result is a function number for `K::Call`.
    fn kind(&mut self, f: &FnTy, env: bool) -> usize {
        let mut params = Vec::new();
        for t in &f.params {
            match t {
                Ty::Clo(_) => params.extend([(2, false), (2, true)]),
                t if t.pair() => params.extend([(2, false), (2, !t.wide())]),
                t if self.agg(t) => params.push((2, true)),
                t => params.push((self.w(t), self.pointer(t))),
            }
        }
        let ret_w = if f.ret.pair() { 4 } else { self.w(&f.ret) };
        if ret_w == 0 && f.ret != Ty::Void {
            params.push((2, true))
        }
        self.kind_of(ir::Sig { params, ret_w, ret_ptr: self.pointer(&f.ret), env })
    }
    /// Whether a value of this type would have another one in it, and so on without an end.
    /// An array somewhere in it: such a thing is filled piece by piece.
    pub fn has_array(&self, t: &Ty) -> bool {
        match t {
            Ty::Struct(i, a) => self.structs[*i].fields.iter().any(|f| self.has_array(&subst(&f.1, a))),
            Ty::Enum(i, a) => self.enums[*i].variants.iter().any(|v| v.1.iter().any(|f| self.has_array(&subst(f, a)))),
            Ty::Arr(..) | Ty::List(..) => true,
            _ => false,
        }
    }
    /// The first type in it whose values lead somewhere else. Where a pointer leads is a matter of `unsafe { }`.
    fn elsewhere(&self, t: &Ty) -> Option<Ty> {
        match t {
            Ty::Lent(..) | Ty::Slice(..) | Ty::Ref(_) | Ty::Fn(_) | Ty::Clo(_) => Some(t.clone()),
            Ty::Struct(i, a) => self.structs[*i].fields.iter().find_map(|f| self.elsewhere(&subst(&f.1, a))),
            Ty::Enum(i, a) => self.enums[*i].variants.iter().flat_map(|v| &v.1).find_map(|f| self.elsewhere(&subst(f, a))),
            Ty::Arr(_, t) | Ty::List(_, t) => self.elsewhere(t),
            _ => None,
        }
    }
    fn endless(&self, t: &Ty, deep: u32) -> bool {
        deep > 40 || match t {
            Ty::Struct(i, a) => self.structs[*i].fields.iter().any(|f| self.endless(&subst(&f.1, a), deep + 1)),
            Ty::Enum(i, a) => self.enums[*i].variants.iter().any(|v| v.1.iter().any(|f| self.endless(&subst(f, a), deep + 1))),
            Ty::Arr(_, t) | Ty::List(_, t) => self.endless(t, deep),
            _ => false,
        }
    }
    fn kind_of(&mut self, s: ir::Sig) -> usize {
        let n = self.kinds.iter().position(|k| *k == s).unwrap_or_else(|| {
            self.kinds.push(s);
            self.kinds.len() - 1
        });
        ir::SIG + n
    }
    /// Offsets of the values of a struct or of one variant, and the size of the whole type.
    pub(crate) fn layout(&self, t: &Ty, variant: Option<usize>, line: u32) -> Res<(Vec<u32>, u32)> {
        let place = |f: &[Ty], start: u32, a: &[Ty]| -> Res<(Vec<u32>, u32)> {
            let (mut o, mut at) = (Vec::new(), start);
            for t in f {
                o.push(at);
                at += self.size(&subst(t, a), line)?;
                if at > 0xffff {
                    return err(line, "this type is larger than the address space");
                }
            }
            Ok((o, at))
        };
        if let Ty::List(n, e) = t {
            self.listed(e, line)?;
            let head = if *n < 256 { 1 } else { 2 };
            let size = head + self.size(&Ty::Arr(*n, e.clone()), line)?;
            return if size > 0xffff { err(line, "this list is larger than the address space") } else { Ok((vec![0, head], size)) };
        }
        let d = self.depth.get();
        if d > 40 {
            self.depth.set(0);
            return err(line, "this type contains itself; use a pointer");
        }
        let known = match t {
            Ty::Struct(i, _) => self.structs[*i].known,
            Ty::Enum(i, _) => self.enums[*i].known,
            _ => true,
        };
        if !known {
            return err(line, format!("the size of {} goes round in a circle", self.show(t)));
        }
        self.depth.set(d + 1);
        let r = match t {
            Ty::Struct(i, a) => {
                let f: Vec<Ty> = self.structs[*i].fields.iter().map(|f| f.1.clone()).collect();
                place(&f, 0, a).and_then(|r| if r.1 == 0 { err(line, format!("struct {} is empty", self.structs[*i].name)) } else { Ok(r) })
            }
            Ty::Enum(..) if let Some(n) = self.niche(t) => Ok((if Some(n) == variant { vec![0] } else { vec![] }, 2)),
            Ty::Enum(i, a) => {
                let (mut size, mut off) = (1, vec![]);
                let mut bad = None;
                for (n, v) in self.enums[*i].variants.iter().enumerate() {
                    match place(&v.1, 1, a) {
                        Ok((o, s)) => {
                            size = size.max(s);
                            if Some(n) == variant {
                                off = o
                            } else if variant.is_none() {
                                // What all of them have.
                                off = o[..self.enums[*i].common.len()].to_vec()
                            }
                        }
                        Err(e) => bad = Some(e),
                    }
                }
                match bad {
                    Some(e) => Err(e),
                    None => Ok((off, size)),
                }
            }
            _ => unreachable!(),
        };
        self.depth.set(d);
        r
    }
    /// Two variants, one with nothing in it and the other with a pointer: kept as the pointer,
    /// or 0. The number of the one with the pointer.
    pub(crate) fn niche(&self, t: &Ty) -> Option<usize> {
        let Ty::Enum(i, a) = t else { return None };
        let v = &self.enums[*i].variants;
        let n = v.iter().position(|v| !v.1.is_empty())?;
        (v.len() == 2 && v[1 - n].1.is_empty() && v[n].1.len() == 1 && matches!(subst(&v[n].1[0], a), Ty::Ptr(_) | Ty::Lent(..) | Ty::Ref(_) | Ty::Fn(_)) && !self.enums[*i].node).then_some(n)
    }
    /// The struct Error that every program has, unless it has its own.
    fn error(&self) -> Option<usize> {
        self.structs.iter().position(|s| s.name == "Error" && s.module == usize::MAX)
    }
    /// A type of the arena that comes with ku.
    pub(crate) fn comes(&self, n: &str) -> Option<usize> {
        self.struct_ids.get(&format!("arena.{n}")).copied()
    }
    /// Whether there are marks, as `arena` has it: this is the only place where that is asked.
    fn marks(&self) -> bool {
        matches!(self.consts.get(crate::modules::MARKS), Some(Some(CVal { v: 1, .. })))
    }
    fn lies_in(&mut self, name: &str, is_enum: bool, g: Giver) {
        if is_enum { self.enums[self.enum_ids[name]].room = Some(g) } else { self.structs[self.struct_ids[name]].room = Some(g) }
    }
    /// A function by its full name.
    fn named(&self, n: &str, line: u32) -> Res<usize> {
        match self.fn_ids.get(n) {
            Some(&f) => Ok(f),
            None => {
                let (m, f) = n.split_once('.').unwrap();
                err(line, format!("{m}.ku has no '{f}', which print and format need"))
            }
        }
    }
    /// Zeros would be a pointer to nowhere in it.
    fn points(&self, t: &Ty) -> bool {
        match t {
            Ty::Ptr(_) | Ty::Lent(..) | Ty::Ref(_) | Ty::Fn(_) => true,
            Ty::Struct(i, a) => self.structs[*i].fields.iter().any(|f| self.points(&subst(&f.1, a))),
            Ty::Enum(i, a) => self.niche(t).is_none() && self.enums[*i].variants[0].1.iter().any(|f| self.points(&subst(f, a))),
            Ty::Arr(_, t) => self.points(t),
            _ => false,
        }
    }
    /// It is a pointer, or none.
    fn pointer(&self, t: &Ty) -> bool {
        matches!(t, Ty::Ptr(_) | Ty::Lent(..) | Ty::Ref(_)) || self.niche(t).is_some()
    }
    /// Width of a value in registers: 1 (B), 2 (D), 3 (tag in B, the rest in X); 0 for memory only.
    fn w(&self, t: &Ty) -> u8 {
        match t {
            t if self.node(t) => 0,
            Ty::U8 | Ty::I8 | Ty::Bool => 1,
            Ty::U16 | Ty::I16 | Ty::Usize | Ty::Ptr(_) | Ty::Lent(..) | Ty::Ref(_) | Ty::Fn(_) => 2,
            Ty::Enum(i, a) => match self.size(t, 0) {
                Ok(n @ 1..=3) if self.enums[*i].variants.iter().all(|v| v.1.iter().all(|f| self.w(&subst(f, a)) != 0)) => n as u8,
                _ => 0,
            },
            Ty::Struct(i, a) => match self.size(t, 0) {
                Ok(n @ 1..=2) if self.structs[*i].fields.iter().all(|f| self.w(&subst(&f.1, a)) != 0) => n as u8,
                _ => 0,
            },
            _ => 0,
        }
    }
    /// More than a register: built and copied in memory.
    /// Values of this type have one owner: an own struct, or anything that holds one.
    pub fn own(&self, t: &Ty) -> bool {
        match t {
            Ty::Struct(i, a) => self.structs[*i].own || self.structs[*i].fields.iter().any(|f| self.own(&subst(&f.1, a))),
            Ty::Enum(i, a) => self.enums[*i].variants.iter().any(|v| v.1.iter().any(|f| self.own(&subst(f, a)))),
            Ty::Arr(_, t) | Ty::List(_, t) => self.own(t),
            _ => false,
        }
    }
    /// Only one may write through a slice at a time: what is one to write through, or has one in it, moves like
    /// an owned value when it goes somewhere. What a slice leads to is not in it.
    pub fn solo(&self, t: &Ty) -> bool {
        match t {
            Ty::Slice(_, m) | Ty::Lent(_, m) => *m,
            Ty::Struct(i, a) => self.structs[*i].fields.iter().any(|f| self.solo(&subst(&f.1, a))),
            Ty::Enum(i, a) => self.enums[*i].variants.iter().any(|v| v.1.iter().any(|f| self.solo(&subst(f, a)))),
            Ty::Arr(_, t) | Ty::List(_, t) => self.solo(t),
            _ => false,
        }
    }
    /// Values of this type move: whoever has it put somewhere has it no more.
    pub fn moves(&self, t: &Ty) -> bool {
        self.own(t) || self.solo(t)
    }
    /// The elements of a list.
    fn listed(&self, e: &Ty, line: u32) -> Res<()> {
        if self.own(e) { err(line, format!("a list cannot hold a {}, which has one owner; use an array of Option and replace", self.show(e))) } else { Ok(()) }
    }
    /// The same for the lists in this type, whose elements may have come by a type parameter. What is
    /// not known yet is seen when its size is asked for.
    fn lists(&self, t: &Ty, line: u32) -> Res<()> {
        match t {
            Ty::Struct(i, a) => self.structs[*i].fields.iter().try_for_each(|f| self.lists(&subst(&f.1, a), line)),
            Ty::Enum(i, a) => self.enums[*i].variants.iter().flat_map(|v| &v.1).try_for_each(|f| self.lists(&subst(f, a), line)),
            Ty::Arr(_, e) => self.lists(e, line),
            Ty::List(_, e) => {
                self.listed(e, line)?;
                self.lists(e, line)
            }
            _ => Ok(()),
        }
    }
    /// Zeros in memory are a value of this type that holds nothing owned.
    fn empty(&self, t: &Ty) -> bool {
        match t {
            Ty::Enum(i, a) => self.enums[*i].variants[0].1.iter().all(|f| self.empty(&subst(f, a))),
            // An arena without memory is one.
            Ty::Struct(i, a) => (!self.structs[*i].own || Some(*i) == self.comes("Arena")) && self.structs[*i].fields.iter().all(|f| self.empty(&subst(&f.1, a))),
            Ty::Arr(_, t) => self.empty(t),
            Ty::Slice(..) => true,
            _ => true,
        }
    }
    fn unset(&self, name: &str, t: &Ty) -> String {
        if matches!(t, Ty::Ptr(_) | Ty::Lent(..) | Ty::Ref(_) | Ty::Fn(_)) {
            format!("'{name}' needs a value; if it may be missing, make it an Option<{}>", self.show(t))
        } else {
            format!("'{name}' holds pointers, so it needs a value; those that may be missing are an Option<*T>")
        }
    }
    /// The inside of an own struct belongs to the file that defines it.
    fn inside(&self, id: usize, line: u32, what: &str) -> Res<()> {
        let d = &self.structs[id];
        if d.own && d.module != self.module {
            return err(line, format!("only the file that defines {} can {what}", d.name));
        }
        Ok(())
    }
    pub(crate) fn agg(&self, t: &Ty) -> bool {
        t.pair() || matches!(t, Ty::Arr(..) | Ty::List(..) | Ty::Struct(..) | Ty::Enum(..)) && !matches!(self.w(t), 1 | 2)
    }
    fn show_args(&self, a: &[Ty]) -> String {
        if a.is_empty() {
            return String::new();
        }
        format!("<{}>", a.iter().map(|t| self.show(t)).collect::<Vec<_>>().join(", "))
    }
    pub(crate) fn node(&self, t: &Ty) -> bool {
        match t {
            Ty::Struct(i, _) => self.structs[*i].node,
            Ty::Enum(i, _) => self.enums[*i].node,
            _ => false,
        }
    }
    /// The bytes that `new` takes: a variant gets no more than it needs.
    fn node_size(&self, t: &Ty, variant: Option<usize>, line: u32) -> Res<u32> {
        let Ty::Enum(i, _) = t else { return self.size(t, line) };
        self.enums[*i].variants[variant.unwrap()].1.iter().try_fold(1, |n, t| Ok(n + self.size(t, line)?))
    }
    fn ty(&self, t: &TyE) -> Res<Ty> {
        let r = self.any_ty(t)?;
        if self.node(&r) {
            return err(t.line, format!("{0} is made by new, so it stands in Shared only; write Shared<{0}>", self.show(&r)));
        }
        Ok(r)
    }
    /// Whether `n(x)` converts, and calls nothing: the program may have something with this name.
    fn to_usize(&self, n: &str, args: &[Expr]) -> bool {
        n == "usize" && args.len() == 1 && !self.fn_ids.contains_key(n) && !self.struct_ids.contains_key(n)
    }
    fn any_ty(&self, t: &TyE) -> Res<Ty> {
        Ok(match &t.k {
            TK::Name(n) => match n.as_str() {
                "u8" => Ty::U8,
                "i8" => Ty::I8,
                "u16" => Ty::U16,
                "i16" => Ty::I16,
                "u32" => Ty::U32,
                "i32" => Ty::I32,
                "bool" => Ty::Bool,
                _ => match (self.struct_ids.get(n), self.enum_ids.get(n)) {
                    _ if self.tparams.contains(n) => Ty::Param(self.tparams.iter().position(|p| p == n).unwrap()),
                    (Some(i), _) if self.structs[*i].params.is_empty() => Ty::Struct(*i, Rc::default()),
                    (_, Some(i)) if self.enums[*i].params.is_empty() => Ty::Enum(*i, Rc::default()),
                    (Some(_), _) | (_, Some(_)) => return err(t.line, format!("{n} needs its type arguments, like {n}<u16>")),
                    // A type of the program with this name comes first, as with all that is there without `use`.
                    _ if n == "usize" => Ty::Usize,
                    _ => return err(t.line, format!("unknown type '{n}'")),
                },
            },
            TK::Gen(n, a) => {
                let a = Rc::new(a.iter().map(|t| self.ty(t)).collect::<Res<Vec<_>>>()?);
                let (want, r) = match (self.struct_ids.get(n), self.enum_ids.get(n)) {
                    (Some(i), _) => (self.structs[*i].params.len(), Ty::Struct(*i, a.clone())),
                    (_, Some(i)) => (self.enums[*i].params.len(), Ty::Enum(*i, a.clone())),
                    _ => return err(t.line, format!("unknown type '{n}'")),
                };
                if want != a.len() {
                    return err(t.line, format!("{n} takes {want} type arguments, not {}", a.len()));
                }
                // One without an end is told where all are known.
                if !self.endless(&r, 0) { self.lists(&r, t.line)? }
                r
            }
            TK::Fn(p, r) => Ty::Fn(self.fn_ty(p, r)?),
            TK::Ptr(p) => Ty::Ptr(Rc::new(self.ty(p)?)),
            TK::Lent(p, m) => Ty::Lent(Rc::new(self.ty(p)?), *m),
            TK::Ref(p) => {
                let r = self.any_ty(p)?;
                if !self.node(&r) {
                    return err(t.line, format!("Shared leads to what new makes, and {0} is not made that way; end its definition in new and what gives the memory", self.show(&r)));
                }
                Ty::Ref(Rc::new(r))
            }
            TK::Slice(e, m) => Ty::Slice(Rc::new(self.ty(e)?), *m),
            TK::List(n, e) => {
                let v = self.cval(n)?.v;
                if !(1..=65535).contains(&v) {
                    return err(t.line, "a list has room for 1 to 65535 elements");
                }
                let e = self.ty(e)?;
                self.listed(&e, t.line)?;
                Ty::List(v as u32, Rc::new(e))
            }
            TK::Arr(n, e) => {
                let v = self.cval(n)?.v;
                if !(1..=65535).contains(&v) {
                    return err(t.line, "array length must be 1 to 65535");
                }
                Ty::Arr(v as u32, Rc::new(self.ty(e)?))
            }
        })
    }
    pub(crate) fn variant(&self, id: usize, v: &str, line: u32) -> Res<usize> {
        let d = &self.enums[id];
        match d.variants.iter().position(|x| x.0 == v) {
            Some(i) => Ok(i),
            None => err(line, format!("{} has no variant '{v}'", d.name)),
        }
    }
    /// The name of a constant is that alone: the variant takes its enum in front.
    fn no_const(&self, id: usize, n: &str, line: u32) -> Res<()> {
        if !self.consts_of.contains(&(self.module, n.into())) {
            return Ok(());
        }
        let short = n.rsplit('.').next().unwrap();
        err(line, format!("'{short}' is a constant here; the variant is {}.{short}", self.enums[id].name))
    }
    /// A variant of an enum whose variants have no values.
    fn simple(&self, id: usize, v: &str, line: u32) -> Res<CVal> {
        if self.enums[id].variants.iter().any(|v| !v.1.is_empty()) {
            return err(line, format!("{} carries values and cannot be a constant", self.enums[id].name));
        }
        Ok(CVal { v: self.variant(id, v, line)? as i64, ty: Some(Ty::Enum(id, Rc::default())), any: false })
    }
    /// The enum that a bare variant name belongs to, when there is only one.
    fn owner(&self, n: &str) -> Option<usize> {
        let mut it = self.enums.iter().enumerate().filter(|(_, e)| (e.module == self.module || e.module == usize::MAX) && e.variants.iter().any(|v| v.0 == n));
        match (it.next(), it.next()) {
            (Some((i, _)), None) => Some(i),
            _ => None,
        }
    }
    fn cval(&self, e: &Expr) -> Res<CVal> {
        let ok = |v, ty| Ok(CVal { v, ty, any: false });
        // Every step must fit the type, once there is one.
        let fits = |v: i64, ty: Option<Ty>| match &ty {
            Some(t) if t.int() && !(t.range().0..=t.range().1).contains(&v) => err(e.line, format!("{v} does not fit in {}", self.show(t))),
            _ => ok(v, ty),
        };
        match &e.k {
            EK::Int(v) => ok(*v, None),
            EK::Bool(b) => ok(*b as i64, Some(Ty::Bool)),
            EK::Name(n) => match (self.consts.get(n), self.owner(n)) {
                (Some(Some(c)), _) => Ok(c.clone()),
                (Some(None), _) => err(e.line, format!("the value of '{n}' goes round in a circle")),
                (None, Some(id)) => self.simple(id, n, e.line),
                (None, None) => err(e.line, format!("'{n}' is not a constant")),
            },
            EK::Field(a, v) if matches!(&a.k, EK::Name(n) if self.enum_ids.contains_key(n)) => {
                let EK::Name(n) = &a.k else { unreachable!() };
                self.simple(self.enum_ids[n], v, e.line)
            }
            EK::SizeOf(t) => ok(self.size(&self.ty(t)?, e.line)? as i64, None),
            EK::Call(n, a) if self.to_usize(n, a) => self.cval(&as_usize(&a[0], e.line)),
            EK::As(a, t) => {
                let (a, t) = (self.cval(a)?, self.ty(t)?);
                if a.ty.as_ref() == Some(&t) {
                    return Ok(a);
                }
                if t == Ty::Bool {
                    return err(e.line, "to get a bool, compare: x != 0");
                }
                if matches!(t, Ty::Ptr(_)) {
                    if !matches!(a.ty, None | Some(Ty::Usize)) {
                        return err(e.line, "pointers convert to and from usize only");
                    }
                    if a.v as u16 == 0 {
                        return err(e.line, "nothing is at address 0; what may be missing is an Option<*T>");
                    }
                }
                let v = match t {
                    Ty::U8 => a.v as u8 as i64,
                    Ty::I8 => a.v as i8 as i64,
                    Ty::I16 => a.v as i16 as i64,
                    Ty::U16 | Ty::Usize | Ty::Ptr(_) => a.v as u16 as i64,
                    Ty::U32 => a.v as u32 as i64,
                    Ty::I32 => a.v as i32 as i64,
                    _ => return err(e.line, "cannot convert a constant to this type"),
                };
                ok(v, Some(t))
            }
            EK::Un(op, a) => {
                let a = self.cval(a)?;
                let bool = a.ty == Some(Ty::Bool);
                if *op == UnOp::LNot && !bool {
                    return err(e.line, "'!' works on bool; use ~ for bits");
                }
                if *op != UnOp::LNot && a.ty.as_ref().is_some_and(|t| !t.int()) {
                    return err(e.line, "expected an integer");
                }
                match op {
                    UnOp::Neg => fits(-a.v, a.ty),
                    UnOp::Not if a.ty.is_none() => Ok(CVal { v: !a.v, ty: None, any: !a.any && a.v >= 0 }),
                    UnOp::Not => ok(match a.ty {
                        Some(Ty::U8) => !a.v & 0xff,
                        Some(Ty::U32) => !a.v & 0xffff_ffff,
                        Some(Ty::I32) => !a.v,
                        _ => !a.v & 0xffff,
                    }, a.ty),
                    UnOp::LNot => ok((a.v == 0) as i64, Some(Ty::Bool)),
                }
            }
            EK::Bin(op, a, b) => {
                let (mut a, mut b) = (self.cval(a)?, self.cval(b)?);
                if [&a, &b].iter().any(|x| x.ty.as_ref().is_some_and(|t| !t.int())) {
                    return err(e.line, "expected an integer");
                }
                let shift = matches!(op, BinOp::Shl | BinOp::Shr);
                if shift && b.ty.as_ref().is_some_and(|t| *t != Ty::U8) {
                    return err(e.line, "how far to shift is a u8; convert it, like u8(n)");
                }
                // One without a type gets that of the other, and has to fit.
                if !shift && let Some(t) = a.ty.clone().or(b.ty.clone()) {
                    for x in [&mut a, &mut b] {
                        if x.ty.is_none() {
                            *x = fits(if x.any { t.cut(x.v) } else { x.v }, Some(t.clone()))?
                        }
                    }
                }
                let v = match op {
                    BinOp::Add => a.v + b.v,
                    BinOp::Sub => a.v - b.v,
                    BinOp::Mul => a.v.saturating_mul(b.v),
                    BinOp::Div | BinOp::Rem if b.v == 0 => return err(e.line, "division by zero"),
                    BinOp::Div => a.v / b.v,
                    BinOp::Rem => a.v % b.v,
                    BinOp::And => a.v & b.v,
                    BinOp::Or => a.v | b.v,
                    BinOp::Xor => a.v ^ b.v,
                    BinOp::Shl if (0..32).contains(&b.v) => a.v << b.v,
                    BinOp::Shr if (0..32).contains(&b.v) => a.v >> b.v,
                    _ => return err(e.line, "this operator is not allowed in a constant"),
                };
                if !(-0x8000_0000..=0xffff_ffff).contains(&v) {
                    return err(e.line, format!("constant {v} does not fit in 32 bits"));
                }
                if let (Some(x), Some(y)) = (&a.ty, &b.ty)
                    && x != y
                    && !shift
                {
                    return err(e.line, format!("the two sides differ: {} and {}; convert one, like {}(x)", self.show(x), self.show(y), self.show(x)));
                }
                let any = v < 0 && (a.any || b.any);
                match a.ty.or(b.ty.filter(|_| !shift)) {
                    Some(t) => fits(if any { t.cut(v) } else { v }, Some(t)),
                    None => Ok(CVal { v, ty: None, any }),
                }
            }
            _ => err(e.line, "expected a constant"),
        }
    }
    fn global(&mut self, ty: &Option<TyE>, init: &Option<Expr>, line: u32) -> Res<(Ty, Option<Vec<Datum>>)> {
        let want = match ty {
            Some(t) => Some(self.ty(t)?),
            None => None,
        };
        let Some(e) = init else {
            return match want {
                Some(t) => Ok((t, None)),
                None => err(line, "a global needs a type or an initial value"),
            };
        };
        if let (EK::List(_), None) = (&e.k, &want) {
            return err(e.line, "an array with a list needs its type, like [3]u8");
        }
        let t = match want {
            Some(t) => t,
            None => self.first_type(e)?,
        };
        let mut out = Vec::new();
        self.datum(e, &t, &mut out)?;
        Ok((t, Some(out)))
    }
    /// The type of a global that says none.
    fn first_type(&mut self, e: &Expr) -> Res<Ty> {
        if let EK::Str(_) = e.k {
            return Ok(Ty::Ptr(Rc::new(Ty::U8)));
        }
        if let EK::Call(n, _) = &e.k
            && let Some(&id) = self.struct_ids.get(n)
        {
            if !self.structs[id].params.is_empty() {
                return err(e.line, "a global with a tuple or with a struct that has type parameters needs its type");
            }
            return Ok(Ty::Struct(id, Rc::default()));
        }
        let c = self.cval(e)?;
        Ok(c.ty.unwrap_or(match c.v {
            ..-32768 => Ty::I32,
            ..=32767 => Ty::I16,
            ..=65535 => Ty::U16,
            _ => Ty::U32,
        }))
    }
    fn datum(&mut self, e: &Expr, t: &Ty, out: &mut Vec<Datum>) -> Res<()> {
        match (&e.k, t) {
            // How many there are, those, and nothing for the rest.
            (EK::List(v), Ty::List(n, x)) => {
                if v.len() > *n as usize {
                    return err(e.line, format!("the list has room for {n} elements, here are {}", v.len()));
                }
                let k = v.len() as u16;
                out.extend(if *n < 256 { vec![k as u8] } else { k.to_be_bytes().into() }.into_iter().map(Datum::Byte));
                v.iter().try_for_each(|e| self.datum(e, x, out))?;
                let rest = (*n - k as u32) * self.size(x, e.line)?;
                out.extend((0..rest).map(|_| Datum::Byte(0)));
                return Ok(());
            }
            (EK::List(v), Ty::Arr(n, x)) => {
                if v.len() != *n as usize {
                    return err(e.line, format!("the array holds {n} elements, the list has {}", v.len()));
                }
                return v.iter().try_for_each(|e| self.datum(e, x, out));
            }
            (EK::List(_), _) => return err(e.line, "a list initialises an array"),
            // An array takes the bytes in place, a pointer refers to them.
            (EK::Str(s), Ty::Arr(n, x)) if **x == Ty::U8 => {
                if s.len() > *n as usize {
                    return err(e.line, "the string is longer than the array");
                }
                out.extend((0..*n as usize).map(|i| Datum::Byte(s.get(i).copied().unwrap_or(0))));
                return Ok(());
            }
            _ => (),
        }
        if let (EK::Str(s), Ty::Ptr(p)) = (&e.k, t)
            && **p == Ty::U8
        {
            self.strs.push(s.clone());
            out.push(Datum::Str(self.strs.len() - 1));
            return Ok(());
        }
        if let (EK::Str(s), Ty::Slice(p, m)) = (&e.k, t)
            && **p == Ty::U8
        {
            if *m && !s.is_empty() {
                self.view(e.line, "this is only a view to read; to write through it takes a []mut")
            }
            self.strs.push(s.clone());
            out.push(Datum::Str(self.strs.len() - 1));
            out.extend((s.len() as u16).to_be_bytes().map(Datum::Byte));
            return Ok(());
        }
        if let (EK::Name(n), Ty::Fn(want)) = (&e.k, t)
            && let Some(&f) = self.fn_ids.get(n)
        {
            self.usable(f, e.line)?;
            if self.sigs[f] != *want {
                return err(e.line, format!("expected {}, found {}", self.show(t), self.show(&Ty::Fn(self.sigs[f].clone()))));
            }
            // It may be what a call of a value reaches.
            self.safe.get_mut().value(f, &self.sigs[f]);
            out.push(Datum::Func(f));
            return Ok(());
        }
        if let (Some(n), Ty::Enum(i, a)) = (self.niche(t), t) {
            let v = &self.enums[*i].variants;
            match &e.k {
                EK::Name(x) if *x == v[1 - n].0 => {
                    out.extend([Datum::Byte(0), Datum::Byte(0)]);
                    return Ok(());
                }
                EK::Call(x, args) if *x == v[n].0 && args.len() == 1 => {
                    let t = subst(&v[n].1[0], a);
                    return self.datum(&args[0], &t, out);
                }
                _ => return err(e.line, format!("expected {} or {}(...)", v[1 - n].0, v[n].0)),
            }
        }
        if matches!(t, Ty::Fn(_)) {
            return err(e.line, format!("expected the name of a {}", self.show(t)));
        }
        if let (EK::Call(n, args), Ty::Struct(id, a)) = (&e.k, t)
            && self.struct_ids.get(n) == Some(id)
        {
            let fields = self.structs[*id].fields.clone();
            if args.len() != fields.len() {
                return err(e.line, format!("{} has {} fields, here are {} values", self.show(t), fields.len(), args.len()));
            }
            if self.own(t) {
                return err(e.line, format!("a {} has one owner and cannot be the first value of a global", self.show(t)));
            }
            return args.iter().zip(&fields).try_for_each(|(x, f)| self.datum(x, &subst(&f.1, a), out));
        }
        let c = self.cval(e)?;
        let v = if c.any { t.cut(c.v) } else { c.v };
        if c.ty.as_ref().map_or(!t.int(), |c| c != t) {
            return err(e.line, format!("expected {}, found {}", self.show(t), c.ty.map_or("an integer".into(), |c| self.show(&c))));
        }
        if t.int() && !(t.range().0..=t.range().1).contains(&v) {
            return err(e.line, format!("{v} does not fit in {}", self.show(t)));
        }
        match self.w(t) {
            1 => out.push(Datum::Byte(v as u8)),
            2 => out.extend((v as u16).to_be_bytes().map(Datum::Byte)),
            _ if t.wide() => out.extend((v as u32).to_be_bytes().map(Datum::Byte)),
            _ => return err(e.line, "this type cannot be initialised here"),
        }
        Ok(())
    }
}
/// A condition: a value, or a variant to look for that takes statements.
enum Test {
    Is(TE),
    /// The same, but it takes values with an owner.
    Owned(TE),
    Find(TE, usize, Vec<(V, usize)>),
}
/// What `&&` joins in a condition.
enum Link {
    Is(TE),
    /// Takes a value with an owner apart, or lends from it.
    Take(TE, usize, Vec<(V, usize)>),
}
fn both(a: TE, b: TE, line: u32) -> TE {
    TE { k: TEK::Bin(BinOp::LAnd, Box::new(a), Box::new(b)), ty: Ty::Bool, line }
}
/// Where a value that is not a register goes.
#[derive(Debug, Clone)]
enum Place {
    /// At an address.
    Mem(Ex),
    /// Tag and value of a small enum, in two variables.
    Split(V, V),
}
pub(crate) struct FnCx<'a> {
    /// Statements an expression needs first.
    pre: Vec<S>,
    /// The left side of the next operator is what a place holds, read after the right side.
    late: bool,
    /// Behind `new`: a node may be made.
    making: bool,
    pub cx: &'a mut Cx,
    /// The variable of the `atomic { }` around this, if there is one in this function or closure.
    held: Option<V>,
    slots: Vec<Slot>,
    pub vars: Vec<LVar>,
    pub(crate) scope: Vec<Vec<(String, V)>>,
    /// Literals to check once types are known.
    lits: Vec<(i64, Ty, u32)>,
    /// `for` ranges with constant ends: type, first, end.
    ranges: Vec<(Ty, i64, i64, u32)>,
    pub(crate) loops: u32,
    /// In a closure of a chain: 'return' stands only at its end.
    pub(crate) chained: bool,
    /// What the loop of a chain still does behind the turn, and whether a filter is around.
    pub(crate) behind: Vec<TS>,
    pub(crate) sieved: bool,
    ret: Ty,
    /// What the last statement of the next block has to give, if anything, and where that goes:
    /// into a variable, or back to the caller.
    sink: Option<Ty>,
    goal: Option<V>,
    /// The same for `break` in the loop at hand, and whether there was one without a value.
    outlet: Option<(Ty, Option<V>)>,
    left: bool,
    ivars: Vec<ir::Var>,
    out: Option<V>,
    /// Parameters that hold an address instead of the value.
    boxed: Vec<bool>,
    /// Tag and value variables of small enums.
    split: Vec<Option<(V, V)>>,
    /// Closures of this function; number n is level n + 1.
    pub clos: Vec<Clo>,
    /// Being checked or lowered: 0 for the function itself.
    level: usize,
    /// Pointers without a name to what is reached only for reading.
    to_read: Vec<V>,
    /// Target and place of a lent function.
    pairs: HashMap<V, (V, V)>,
    /// Where caught variables are in the block of their level.
    caught: Vec<Option<u32>>,
    /// The variable that holds the block of the level being lowered.
    block_var: Option<V>,
    /// Number of this function's first closure; variables with the blocks; enclosing levels.
    first: usize,
    envs: Vec<V>,
    up: Vec<usize>,
    /// Closures that use outer variables.
    used: Vec<bool>,
}
impl LVar {
    pub fn new(name: &str, ty: Ty, line: u32, level: usize) -> LVar {
        LVar { name: name.into(), kind: Kind::Named, ty, mutable: true, addr_taken: false, line, lent: Lend::No, level, param: false, caught: false, number: None }
    }
    pub fn in_memory(&self) -> bool {
        self.addr_taken || self.caught
    }
    pub(crate) fn is_mutable(&self) -> bool {
        self.mutable
    }
    pub(crate) fn freeze(&mut self) {
        self.mutable = false
    }
}
impl<'a> FnCx<'a> {
    fn new(cx: &'a mut Cx) -> FnCx<'a> {
        FnCx {
            pre: vec![],
            late: false,
            making: false,
            cx, held: None, slots: vec![], vars: vec![], scope: vec![vec![]], lits: vec![], ranges: vec![],
            loops: 0, chained: false, behind: vec![], sieved: false, ret: Ty::Void, sink: None, goal: None, outlet: None, left: false, ivars: vec![], out: None, boxed: vec![], split: vec![],
            clos: vec![], level: 0, to_read: vec![], pairs: HashMap::new(), caught: vec![], block_var: None, first: 0, envs: vec![], up: vec![], used: vec![],
        }
    }
    /// Types, and all that can be wrong.
    fn read(&mut self, f: &ast::Func) -> Res<Vec<TS>> {
        let c = self;
        let sig = c.cx.sigs[c.cx.fn_ids[&f.name]].clone();
        c.ret = sig.ret.clone();
        for ((n, _, _, change), t) in f.params.iter().zip(&sig.params) {
            let v = c.declare(n, t.clone(), *change, f.line);
            c.vars[v].lent = if matches!(t, Ty::Clo(_)) { Lend::No } else { t.lent() };
            c.vars[v].param = true
        }
        let ret = c.ret.clone();
        c.cx.follows.set(false);
        // While that runs, no other interrupt comes.
        let start = f.handler().map(|_| c.off(f.line));
        let mut body = c.arm(&f.body, &Some(ret).filter(|t| *t != Ty::Void))?;
        body.splice(0..0, start);
        if f.never && !returns(&body) {
            return err(f.end_line, format!("'{}' never comes back, but its end can be reached", f.name));
        }
        if sig.ret != Ty::Void && !returns(&body) {
            return err(f.end_line, format!("'{}' can end without returning a value", f.name));
        }
        c.defaults()?;
        for v in &c.vars {
            if contains_var(&c.res(&v.ty)) {
                return err(v.line, format!("the type of '{}' is not known", v.name));
            }
        }
        let me = c.cx.fn_ids[&f.name];
        crate::safe::trees::body(c, me, &body, "Y");
        c.plain_words(&mut body);
        let whole = crate::moves::check(c, &mut body, me)?;
        if f.interrupt {
            let mut line = f.line;
            c.clos.iter().map(|k| &k.body).chain([&body]).try_for_each(|b| c.apart(b, &mut line))?
        }
        for v in 0..f.params.len() {
            let t = c.res(&c.vars[v].ty);
            if whole[v] || c.vars[v].lent != Lend::No || c.cx.own(&t) || !matches!(t, Ty::Struct(..) | Ty::Enum(..) | Ty::Arr(..) | Ty::List(..)) {
                continue;
            }
            let n = c.cx.size(&t, f.line)?;
            if n > 4 {
                let msg = format!("each call copies the {n} bytes of '{0}', which is only read; '{0}: &{1}' lends it", c.vars[v].name, c.cx.show(&t));
                let file = Some(c.cx.file.clone());
                c.cx.notes.push(crate::Error { line: f.line, msg, file, more: vec![], rule: None })
            }
        }
        Ok(body)
    }
    /// What stands for an `atomic { }` from here on, where the interrupts are off already or there are none.
    fn off(&mut self, line: u32) -> TS {
        let v = self.declare(HELD, Ty::U8, false, line);
        self.held = Some(v);
        TS::Decl(v)
    }
    /// An `interrupt fn` and the program itself have nothing in common but what is atomic. `line`: what was seen last;
    /// what cleans up has none.
    fn apart(&self, b: &[TS], line: &mut u32) -> Res<()> {
        for s in b {
            let (e, b) = crate::safe::unfold::inside(s);
            e.into_iter().try_for_each(|e| self.apart_ex(e, line))?;
            b.into_iter().try_for_each(|b| self.apart(b, line))?
        }
        Ok(())
    }
    fn apart_ex(&self, e: &TE, line: &mut u32) -> Res<()> {
        if e.line > 0 {
            *line = e.line
        }
        let by = |f: &usize| if self.cx.interrupt.contains(f) { Ok(()) } else {
            let n = self.cx.fn_name(*f);
            err(*line, if e.line == 0 { format!("'{n}' drops what ends here, and an interrupt fn only calls others; write interrupt fn {n}") } else if n.starts_with("arena.take") {
                "an interrupt fn cannot make a node: it could come while another one is made".into()
            } else { format!("an interrupt fn only calls others, and '{n}' is none; write interrupt fn {n}, if it uses no var but atomic ones") })
        };
        match &e.k {
            TEK::Global(g) if self.cx.globals[*g].2 && !self.cx.atomic.contains(g) => {
                return err(*line, format!("an interrupt fn uses no var but atomic ones: '{}' may be in use when the interrupt comes", self.cx.globals[*g].0))
            }
            TEK::Call(f, _) | TEK::Func(f) => by(f)?,
            TEK::CallP(f, _) if matches!(self.res(&f.ty), Ty::Fn(_)) => return err(*line, "an interrupt fn calls by name, or what it gets as &fn(...): nobody knows what this one uses"),
            TEK::Plain(f) if !matches!(f.k, TEK::Func(_)) => return err(*line, "an interrupt fn lends only what it names: nobody knows what this one uses"),
            TEK::Show(..) => return err(*line, "print and format use variables of their own, so an interrupt fn has neither"),
            TEK::Do(b, _) => self.apart(b, line)?,
            _ => (),
        }
        crate::safe::unfold::parts(e).into_iter().try_for_each(|e| self.apart_ex(e, line))
    }
    /// From here on a `usize` is the word that it is, and turning one into the other is nothing.
    fn plain_words(&mut self, body: &mut [TS]) {
        fn ty(t: &Ty) -> Ty {
            match t {
                Ty::Usize => Ty::U16,
                Ty::Ptr(p) => Ty::Ptr(Rc::new(ty(p))),
                Ty::Lent(p, m) => Ty::Lent(Rc::new(ty(p)), *m),
                Ty::Arr(n, p) => Ty::Arr(*n, Rc::new(ty(p))),
                Ty::Slice(p, m) => Ty::Slice(Rc::new(ty(p)), *m),
                Ty::List(n, p) => Ty::List(*n, Rc::new(ty(p))),
                Ty::Fn(f) => Ty::Fn(Rc::new(FnTy { params: f.params.iter().map(ty).collect(), ret: ty(&f.ret) })),
                Ty::Clo(f) => Ty::Clo(Rc::new(FnTy { params: f.params.iter().map(ty).collect(), ret: ty(&f.ret) })),
                Ty::Struct(i, a) if !a.is_empty() => Ty::Struct(*i, Rc::new(a.iter().map(ty).collect())),
                Ty::Enum(i, a) if !a.is_empty() => Ty::Enum(*i, Rc::new(a.iter().map(ty).collect())),
                _ => t.clone(),
            }
        }
        fn ex(c: &FnCx, e: &mut TE) {
            let was = c.res(&e.ty);
            let from = if let TEK::Cast(a) = &e.k { c.res(&a.ty) } else { was.clone() };
            if let TEK::Do(b, _) = &mut e.k {
                block(c, b)
            }
            crate::moves::parts_of(e).into_iter().for_each(|e| ex(c, e));
            if let TEK::Cast(a) = &mut e.k
                && (was == Ty::Usize) != (from == Ty::Usize)
                && ty(&was) == ty(&from)
            {
                let line = e.line;
                let a = std::mem::replace(&mut **a, TE { k: TEK::Empty, ty: Ty::Void, line });
                *e = TE { line, ..a };
            }
        }
        fn block(c: &FnCx, b: &mut [TS]) {
            for s in b {
                let (e, b) = crate::moves::inside_of(s);
                e.into_iter().for_each(|e| ex(c, e));
                b.into_iter().for_each(|b| block(c, b))
            }
        }
        fn all(c: &FnCx, b: &mut [TS]) {
            fn ex(c: &FnCx, e: &mut TE) {
                if let TEK::Do(b, _) = &mut e.k {
                    all(c, b)
                }
                e.ty = ty(&c.res(&e.ty));
                crate::moves::parts_of(e).into_iter().for_each(|e| ex(c, e))
            }
            for s in b {
                let (e, b) = crate::moves::inside_of(s);
                e.into_iter().for_each(|e| ex(c, e));
                b.into_iter().for_each(|b| all(c, b))
            }
        }
        let mut clos = std::mem::take(&mut self.clos);
        for b in clos.iter_mut().map(|k| &mut k.body[..]).chain([body]) {
            block(self, b);
            all(self, b)
        }
        self.clos = clos;
        for v in 0..self.vars.len() {
            self.vars[v].ty = ty(&self.res(&self.vars[v].ty))
        }
    }
    /// What `ir` has of it. `reach`: what is known of all calls.
    fn finish(&mut self, f: &ast::Func, mut body: Vec<TS>, reach: &crate::bounds::Reach) -> Res<ir::Func> {
        let c = self;
        let id = c.cx.fn_ids[&f.name];
        let sig = c.cx.sigs[id].clone();
        let mut clos = std::mem::take(&mut c.clos);
        for k in &mut clos {
            crate::bounds::clear(c, &mut k.body, c.cx.range, &[])
        }
        crate::bounds::clear(c, &mut body, c.cx.range, reach.of(id));
        c.clos = clos;
        // Caught variables of each level share one block.
        let mut size = vec![0; c.clos.len() + 1];
        for v in 0..c.vars.len() {
            c.caught.push(None);
            if c.vars[v].caught {
                let l = c.vars[v].level;
                let t = c.res(&c.vars[v].ty);
                c.caught[v] = Some(size[l]);
                size[l] += if c.vars[v].param && c.agg(&t) && !t.pair() { 2 } else { c.cx.size(&t, f.line)? }
            }
        }
        let clos = std::mem::take(&mut c.clos);
        c.envs = clos.iter().map(|k| k.env).collect();
        c.used = clos.iter().map(|k| !k.caught.is_empty()).collect();
        c.up = clos.iter().map(|k| k.parent).collect();
        let first = c.cx.funcs + c.cx.closures.len();
        let me = c.function(f.name.clone(), 0, (0..sig.params.len()).collect(), &sig.ret, None, size[0], &body, first)?;
        for (n, k) in clos.iter().enumerate() {
            let g = c.function(format!("{}.{}fn", f.name, n + 1), n + 1, k.params.clone(), &k.ty.ret, Some(k.env), size[n + 1], &k.body, first)?;
            c.cx.closures.push(g)
        }
        Ok(me)
    }
    /// Types and checks for what is still unknown at the end.
    fn defaults(&mut self) -> Res<()> {
        for (t, _, hi, _) in self.ranges.clone() {
            if let Ty::Var(v) = self.res(&t)
                && hi > 32768
            {
                self.slots[v] = Slot::Is(Ty::U16)
            }
        }
        for (from, to, ty) in [(65536, i64::MAX, Ty::U32), (i64::MIN, -32769, Ty::I32), (32768, 65535, Ty::U16)] {
            for (v, t, _) in self.lits.clone() {
                if let Ty::Var(s) = self.res(&t)
                    && (from..=to).contains(&v)
                {
                    self.slots[s] = Slot::Is(ty.clone())
                }
            }
        }
        for i in 0..self.slots.len() {
            if matches!(self.slots[i], Slot::Int) {
                self.slots[i] = Slot::Is(Ty::I16)
            }
        }
        for (v, t, line) in &self.lits {
            let t = self.res(t);
            if t.int() && !(t.range().0..=t.range().1).contains(v) {
                return err(*line, format!("{v} does not fit in {}", self.cx.show(&t)));
            }
        }
        for (t, lo, hi, line) in &self.ranges {
            let t = self.res(t);
            if !(t.range().0..=t.range().1).contains(lo) || *hi - 1 > t.range().1 {
                return err(*line, format!("range {lo}..{hi} does not fit in {}", self.cx.show(&t)));
            }
        }
        Ok(())
    }
    /// Lower one level: the function itself or one of its closures.
    #[allow(clippy::too_many_arguments)]
    fn function(&mut self, name: String, level: usize, params: Vec<V>, ret: &Ty, env: Option<V>, block: u32, body: &[TS], first: usize) -> Res<ir::Func> {
        self.level = level;
        self.first = first;
        self.ivars.clear();
        self.boxed.clear();
        self.split.clear();
        self.pairs.clear();
        let mut list = Vec::new();
        let mut wide = Vec::new();
        for i in 0..self.vars.len() {
            let ty = self.res(&self.vars[i].ty);
            let v = &self.vars[i];
            let w = if matches!(ty, Ty::Clo(_)) { 2 } else { self.cx.w(&ty) };
            let scalar = matches!(w, 1 | 2);
            // An argument in memory comes as the address of the caller's copy.
            let boxed = v.param && !scalar && !ty.pair();
            let agg = if scalar || boxed || v.caught { 0 } else { self.cx.size(&ty, v.line)? };
            self.boxed.push(boxed);
            self.ivars.push(ir::Var {
                name: v.name.clone(), w: if boxed { 2 } else if scalar { w } else { 0 }, ptr: boxed || self.cx.pointer(&ty), agg,
                addr_taken: !boxed && !v.caught && (v.addr_taken || !scalar), range: None, ty: self.cx.show(&ty),
            });
            self.split.push(None)
        }
        for &v in &params {
            if self.vars[v].ty.pair() {
                // Low word, high word.
                let (l, h) = (self.temp(2, false), self.temp(2, !self.vars[v].ty.wide()));
                list.extend([l, h]);
                if self.vars[v].addr_taken || self.vars[v].caught {
                    wide.push((v, l, h))
                } else {
                    self.ivars[v].agg = 0;
                    self.split[v] = Some((l, h))
                }
                continue;
            }
            list.push(v);
            if matches!(self.vars[v].ty, Ty::Clo(_)) {
                let e = self.temp(2, true);
                self.pairs.insert(v, (v, e));
                list.push(e)
            }
        }
        // A small enum with values lives in two variables as long as nobody needs its address.
        for i in 0..self.vars.len() {
            let ty = self.res(&self.vars[i].ty);
            let small = self.cx.w(&ty) == 3;
            if (small || ty.pair()) && !self.vars[i].addr_taken && !self.vars[i].caught && !self.vars[i].param && self.vars[i].level == level {
                self.ivars[i].agg = 0;
                self.split[i] = Some((self.temp(if small { 1 } else { 2 }, false), self.temp(2, matches!(ty, Ty::Slice(..)))))
            }
        }
        let rw = if ret.pair() { 4 } else { self.cx.w(ret) };
        self.out = None;
        if rw == 0 && *ret != Ty::Void {
            // The caller passes the place for the result as a last argument.
            self.out = Some(self.temp(2, true))
        }
        list.extend(self.out);
        list.extend(env);
        self.block_var = None;
        let mut start = Vec::new();
        if block != 0 {
            let b = self.temp(0, false);
            self.ivars[b].agg = block;
            self.ivars[b].addr_taken = true;
            self.block_var = Some(b);
            for v in params.iter().copied().chain(env) {
                if self.vars[v].caught && !self.vars[v].ty.pair() {
                    start.push(self.keep(v));
                    if let Some((_, e)) = self.pairs.get(&v) {
                        start.push(S::Store(opt::add_const(self.home(v), 2), Ex::local(2, *e)))
                    }
                }
            }
        }
        for (v, l, h) in wide {
            start.extend([S::Store(self.home(v), Ex::local(2, h)), S::Store(opt::add_const(self.home(v), 2), Ex::local(2, l))])
        }
        start.extend(self.low_block(body)?);
        let mut f = ir::Func {
            name, params: list, vars: std::mem::take(&mut self.ivars), ret_w: rw, ret_ptr: self.cx.pointer(ret), env: env.is_some(), body: start, text: None,
        };
        ir::tidy(&mut f);
        Ok(f)
    }
    /// Copy a variable that arrives in a register to its place in the block.
    fn keep(&self, v: V) -> S {
        S::Store(self.home(v), Ex::local(self.ivars[v].w, v))
    }
    /// The address of a variable that lives in memory.
    fn home(&self, v: V) -> Ex {
        match self.caught[v] {
            None => Ex::new(2, K::Addr(Base::Local(v), 0)),
            Some(o) => opt::add_const(self.shared(self.vars[v].level), o as i32),
        }
    }
    /// The block of an enclosing level, or of this one.
    fn shared(&self, level: usize) -> Ex {
        if level == self.level {
            return Ex::new(2, K::Addr(Base::Local(self.block_var.unwrap()), 0));
        }
        let mut m = self.level;
        let mut e = Ex::local(2, self.envs[m - 1]);
        while self.up[m - 1] != level {
            m = self.up[m - 1];
            e = Ex::load(2, opt::add_const(e, self.caught[self.envs[m - 1]].unwrap() as i32))
        }
        e
    }
    /// In a variable of its own, not in memory.
    fn loose_var(&self, v: V) -> bool {
        !self.ivars[v].addr_taken && self.caught[v].is_none()
    }
    /// Whether this name of a pattern takes what it stands for out of there.
    pub(crate) fn takes(&self, v: V) -> bool {
        self.vars[v].lent == Lend::No && self.cx.moves(&self.res(&self.vars[v].ty))
    }
    // ---- inference ----
    fn fresh(&mut self, s: Slot) -> Ty {
        self.slots.push(s);
        Ty::Var(self.slots.len() - 1)
    }
    /// Follow bindings; inner pointer and array types too.
    pub fn res(&self, t: &Ty) -> Ty {
        match t {
            Ty::Var(v) => match &self.slots[*v] {
                Slot::Is(t) => self.res(t),
                _ => t.clone(),
            },
            Ty::Ptr(p) => Ty::Ptr(Rc::new(self.res(p))),
            Ty::Lent(p, m) => Ty::Lent(Rc::new(self.res(p)), *m),
            // A node has no type parameters.
            Ty::Ref(_) => t.clone(),
            Ty::Arr(n, p) => Ty::Arr(*n, Rc::new(self.res(p))),
            Ty::Slice(p, m) => Ty::Slice(Rc::new(self.res(p)), *m),
            Ty::List(n, p) => Ty::List(*n, Rc::new(self.res(p))),
            Ty::Fn(f) => Ty::Fn(Rc::new(FnTy { params: f.params.iter().map(|t| self.res(t)).collect(), ret: self.res(&f.ret) })),
            Ty::Struct(i, a) if !a.is_empty() => Ty::Struct(*i, Rc::new(a.iter().map(|t| self.res(t)).collect())),
            Ty::Enum(i, a) if !a.is_empty() => Ty::Enum(*i, Rc::new(a.iter().map(|t| self.res(t)).collect())),
            _ => t.clone(),
        }
    }
    pub(crate) fn unify(&mut self, a: &Ty, b: &Ty) -> bool {
        let (a, b) = (self.res(a), self.res(b));
        match (&a, &b) {
            (Ty::Var(x), Ty::Var(y)) => {
                if x != y {
                    if matches!(self.slots[*x], Slot::Any) {
                        self.slots[*x] = Slot::Is(b.clone())
                    } else {
                        self.slots[*y] = Slot::Is(a.clone())
                    }
                }
                true
            }
            (Ty::Var(x), t) | (t, Ty::Var(x)) => {
                if matches!(self.slots[*x], Slot::Int) && !t.int() || *t == Ty::Void {
                    return false;
                }
                self.slots[*x] = Slot::Is((*t).clone());
                true
            }
            (Ty::Ptr(x), Ty::Ptr(y)) | (Ty::Slice(x, _), Ty::Slice(y, _)) | (Ty::Lent(x, _), Ty::Lent(y, _)) => self.alike(x, y),
            (Ty::List(n, x), Ty::List(m, y)) => n == m && self.alike(x, y),
            (Ty::Arr(n, x), Ty::Arr(m, y)) => n == m && self.alike(x, y),
            (Ty::Fn(x), Ty::Fn(y)) => {
                x.params.len() == y.params.len() && x.params.iter().zip(&y.params).all(|(x, y)| self.alike(x, y)) && (x.ret == y.ret || self.alike(&x.ret, &y.ret))
            }
            (Ty::Struct(i, x), Ty::Struct(j, y)) | (Ty::Enum(i, x), Ty::Enum(j, y)) => {
                std::mem::discriminant(&a) == std::mem::discriminant(&b) && i == j && x.iter().zip(y.iter()).all(|(x, y)| self.alike(x, y))
            }
            _ => a == b,
        }
    }
    /// The same inside another type, where a slice to write through and one to read are not.
    fn alike(&mut self, a: &Ty, b: &Ty) -> bool {
        !matches!((self.res(a), self.res(b)), (Ty::Slice(_, x), Ty::Slice(_, y)) | (Ty::Lent(_, x), Ty::Lent(_, y)) if x != y) && self.unify(a, b)
    }
    pub(crate) fn agg(&self, t: &Ty) -> bool {
        self.cx.agg(&self.res(t))
    }
    fn is_int(&self, t: &Ty) -> bool {
        match self.res(t) {
            Ty::Var(v) => matches!(self.slots[v], Slot::Int),
            t => t.int(),
        }
    }
    pub(crate) fn need_int(&mut self, e: &TE) -> Res<()> {
        let t = self.res(&e.ty);
        if let Ty::Var(v) = t
            && matches!(self.slots[v], Slot::Any)
        {
            self.slots[v] = Slot::Int;
        }
        if self.is_int(&e.ty) { Ok(()) } else { err(e.line, format!("expected an integer, found {}", self.cx.show(&t))) }
    }
    /// `e` used where `want` is expected. &array passes as a pointer to its first element.
    pub(crate) fn fit(&mut self, e: TE, want: &Ty) -> Res<TE> {
        let (have, w) = (self.res(&e.ty), self.res(want));
        if let (Ty::Ptr(a), Ty::Ptr(b)) = (&have, &w)
            && let Ty::Arr(_, t) = &**a
            && !matches!(**b, Ty::Arr(..))
            && self.unify(t, b)
        {
            return Ok(TE { ty: w, ..e });
        }
        if let (Ty::Lent(a, _), Ty::Ptr(b)) = (&have, &w) {
            // From there on nobody knows more of it than of any pointer.
            let fits = self.alike(a, b) || matches!(&**a, Ty::Arr(_, t) if self.unify(t, b));
            return if fits { err(e.line, format!("expected {0}, found {1}; write `as {0}` behind it", self.cx.show(&w), self.cx.show(&have))) } else { self.differ(e, &have, &w) };
        }
        if let (Ty::Lent(a, n), Ty::Lent(b, m)) = (&have, &w) {
            if !self.alike(a, b) {
                return self.differ(e, &have, &w);
            }
            if matches!(e.k, TEK::Addr(..)) && n != m {
                return err(e.line, if *m { "what gets this may change it; write &mut in front" } else { "this is only read; write & alone in front" });
            }
            if *m && !n {
                self.cx.view(e.line, "this is only a view to read; to write through it takes a &mut")
            }
            return Ok(TE { ty: w, ..e });
        }
        if let Ty::Slice(t, m) = &w {
            if let TEK::Addr(_, change) = &e.k
                && change != m
            {
                return err(e.line, if *m { "what gets this may change it; write &mut in front" } else { "this is only read; write & alone in front" });
            }
            // Nothing can be written into nothing.
            let none = matches!(&e.k, TEK::Slice(p, _) if matches!(p.k, TEK::Str(n) if self.cx.strs[n].is_empty()));
            if *m && !none && matches!(e.k, TEK::Slice(..) | TEK::Do(..)) && matches!(have, Ty::Slice(_, false)) {
                return err(e.line, "what gets this may change it; write &mut in front");
            }
            let x = match self.as_slice(&e, t)? {
                Some(x) => x,
                None if self.unify(&have, &w) => e,
                None => return self.differ(e, &have, &w),
            };
            if *m && !self.may_change(&x) {
                self.cx.view(x.line, "this is only a view to read; to write through it takes a []mut")
            }
            return Ok(TE { ty: w, ..x });
        }
        if self.unify(&have, &w) {
            return Ok(e);
        }
        // What is made here can be made for what is wanted, one value at a time.
        let (k, args, line) = match (e, &have, &w) {
            (TE { k: TEK::Make(k, args), line, .. }, Ty::Struct(a, _), Ty::Struct(b, _)) if a == b => (k, args, line),
            (TE { k: TEK::Make(k, args), line, .. }, Ty::Enum(a, _), Ty::Enum(b, _)) if a == b => (k, args, line),
            (e, ..) => return self.differ(e, &have, &w),
        };
        let f = match (&w, k) {
            (Ty::Enum(id, a), Some(t)) => self.cx.enums[*id].variants[t].1.iter().map(|t| subst(t, a)).collect(),
            (Ty::Struct(id, a), _) => self.cx.structs[*id].fields.iter().map(|f| subst(&f.1, a)).collect(),
            _ => vec![],
        };
        let args = args.into_iter().zip(&f).map(|(x, t)| self.fit(x, t)).collect::<Res<Vec<TE>>>()?;
        Ok(TE { k: TEK::Make(k, args), ty: w, line })
    }
    /// The elements of this are gone over to change them.
    pub(crate) fn all_change(&self, a: &TE) -> Res<()> {
        if a.place() && !matches!(self.res(&a.ty), Ty::Slice(..)) {
            return self.writable(a);
        }
        if !self.may_change(a) {
            self.cx.view(a.line, "this is only a view to read; to write through it takes a []mut")
        }
        Ok(())
    }
    /// Whether what this slice shows may be written through it.
    pub(crate) fn may_change(&self, e: &TE) -> bool {
        fn from(c: &FnCx, e: &TE, b: &[TS]) -> bool {
            match &e.k {
                TEK::Do(b, x) => from(c, x, b),
                TEK::Slice(p, _) | TEK::Bin(_, p, _) | TEK::Half(p, _) => from(c, p, b),
                // Nothing can be written into nothing.
                TEK::Str(n) => c.cx.strs[*n].is_empty(),
                TEK::Addr(a, _) => c.is_open(a),
                // Of one that is set later nobody knows what it shows then.
                TEK::Local(v) if b.iter().all(|s| matches!(s, TS::Init(..) | TS::Expr(_) | TS::Decl(_) | TS::End(_) | TS::Point(_))) || !matches!(c.res(&e.ty), Ty::Slice(..)) => {
                    if let Some(x) = b.iter().find_map(|s| match s { TS::Init(TE { k: TEK::Local(x), .. }, e) if x == v => Some(e), _ => None }) {
                        return from(c, x, b);
                    }
                    !matches!(c.res(&e.ty), Ty::Slice(_, false))
                }
                _ => !matches!(c.res(&e.ty), Ty::Slice(_, false)),
            }
        }
        matches!(self.res(&e.ty), Ty::Slice(_, true)) || from(self, e, &[])
    }
    fn differ(&self, e: TE, have: &Ty, w: &Ty) -> Res<TE> {
        let show = |t: &Ty| if matches!(t, Ty::Var(_)) && self.is_int(t) { "an integer".into() } else { self.cx.show(t) };
        let (h, w2) = (show(&self.res(have)), show(&self.res(w)));
        // One to write through goes where one to read is wanted, but not inside of something.
        let inner = |t: &Ty| if let Ty::Struct(_, a) | Ty::Enum(_, a) = self.res(t) { a.first().map(|t| self.res(t)) } else { None };
        let hint = if have.int() && w.int() {
            format!("; write {w2}(...) to convert")
        } else if let (Some(Ty::Slice(_, true)), Some(Ty::Slice(_, false))) = (inner(have), inner(w)) {
            "; that is another type, so take the value out and make a new one here, like Some(s)".into()
        } else {
            String::new()
        };
        err(e.line, format!("expected {w2}, found {h}{hint}"))
    }
    pub(crate) fn declare(&mut self, name: &str, ty: Ty, mutable: bool, line: u32) -> V {
        let kind = if name == ".m" { Kind::Kept } else if name.starts_with('.') { Kind::Made } else if name.ends_with("$p") { Kind::Walks } else { Kind::Named };
        self.vars.push(LVar { name: name.into(), kind, ty, mutable, addr_taken: false, line, lent: Lend::No, level: self.level, param: false, caught: false, number: None });
        let v = self.vars.len() - 1;
        self.scope.last_mut().unwrap().push((name.into(), v));
        v
    }
    fn lookup(&self, n: &str) -> Option<V> {
        if n == "_" {
            return None;
        }
        self.scope.iter().rev().flat_map(|s| s.iter().rev()).find(|(m, _)| m == n).map(|x| x.1)
    }
    fn block(&mut self, b: &[Stmt]) -> Res<Vec<TS>> {
        self.scope.push(vec![]);
        let mut out = Vec::new();
        let want = self.sink.take();
        for (n, s) in b.iter().enumerate() {
            if n + 1 == b.len() {
                self.sink = want.clone()
            }
            self.stmt(s, &mut out)?
        }
        self.end_scope(&mut out);
        Ok(out)
    }
    /// A block whose last statement gives a value, if one is wanted.
    fn arm(&mut self, b: &[Stmt], want: &Option<Ty>) -> Res<Vec<TS>> {
        self.sink = want.clone();
        let r = self.block(b);
        self.sink = None;
        r
    }
    fn give(&mut self, e: TE, out: &mut Vec<TS>) {
        out.push(match self.goal {
            Some(v) => TS::Set(TE { k: TEK::Local(v), ty: self.vars[v].ty.clone(), line: e.line }, e),
            None => TS::Return(Some(e)),
        })
    }
    /// An if, a match, a block or a loop that is a value.
    fn value(&mut self, s: &Stmt, want: Ty) -> Res<TE> {
        let v = self.declare(".v", want.clone(), true, s.line);
        let goal = self.goal.replace(v);
        self.sink = Some(want.clone());
        let mut b = vec![TS::Decl(v)];
        self.stmt(s, &mut b)?;
        self.goal = goal;
        if !leaves(&b, Some(v)) {
            return err(s.line, "this gives nothing");
        }
        Ok(TE { k: TEK::Do(b, Box::new(TE { k: TEK::Local(v), ty: want.clone(), line: s.line })), ty: want, line: s.line })
    }
    pub(crate) fn end_scope(&mut self, out: &mut Vec<TS>) {
        let v = self.scope.pop().unwrap();
        if !v.is_empty() {
            out.push(TS::End(v.into_iter().map(|v| v.1).collect()))
        }
    }
    pub(crate) fn loop_block(&mut self, b: &[Stmt]) -> Res<Vec<TS>> {
        self.in_loop(|c| c.block(b))
    }
    /// In `unsafe { }`.
    fn open<T>(&mut self, line: u32, f: impl FnOnce(&mut Self) -> Res<T>) -> Res<T> {
        self.cx.open += 1;
        let was = self.cx.used.replace(false);
        let r = f(self);
        self.cx.open -= 1;
        if !self.cx.used.replace(was) && r.is_ok() {
            return err(line, "nothing in here needs unsafe { }");
        }
        r
    }
    /// Where `break` and `continue` are those of another loop.
    fn in_loop<T>(&mut self, f: impl FnOnce(&mut Self) -> Res<T>) -> Res<T> {
        let (out, left) = (self.outlet.take(), self.left);
        self.loops += 1;
        let r = f(self);
        self.loops -= 1;
        (self.outlet, self.left) = (out, left);
        r
    }
    /// The ends of a range and the type of its values.
    pub(crate) fn range(&mut self, lo: &Expr, hi: &Expr, line: u32) -> Res<(TE, TE, Ty)> {
        let (a, b) = (self.expr(lo)?, self.expr(hi)?);
        let t = self.fresh(Slot::Int);
        // The end of a constant range is not a value of the variable.
        let (a, b) = if let (TEK::Int(x), TEK::Int(y)) = (&a.k, &b.k) {
            let (x, y) = (*x, *y);
            for e in [&a, &b] {
                if !matches!(self.res(&e.ty), Ty::Var(_)) && !self.unify(&t, &e.ty) {
                    return err(line, "the ends of the range have different types");
                }
            }
            self.ranges.push((t.clone(), x, y, line));
            (TE { ty: t.clone(), ..a }, TE { ty: t.clone(), ..b })
        } else {
            let a = self.fit(a, &t)?;
            (a, self.fit(b, &t)?)
        };
        Ok((a, b, t))
    }
    /// What gives the next value of a struct that says so.
    pub(crate) fn next_of(&self, id: usize) -> Option<usize> {
        self.cx.structs[id].next
    }
    fn cond(&mut self, e: &Expr) -> Res<TE> {
        let c = self.expr(e)?;
        if !self.unify(&c.ty, &Ty::Bool) {
            return err(e.line, format!("a condition must be bool, found {}; compare it, like x != 0", self.cx.show(&self.res(&c.ty))));
        }
        Ok(c)
    }
    /// The value of a pattern: an enum, or a node of one.
    fn looked(&mut self, e: &Expr) -> Res<TE> {
        let line = e.line;
        let mut e = self.expr(e)?;
        self.no_ref(&e)?;
        if let Ty::Ref(t) = self.res(&e.ty)
            && let Ty::Enum(..) = *t
        {
            e = self.behind(e, &t, line)
        }
        if !matches!(self.res(&e.ty), Ty::Enum(..)) {
            return err(line, format!("only an enum has variants to look for, found {}", self.cx.show(&self.res(&e.ty))));
        }
        self.mark_place(&e);
        Ok(e)
    }
    /// The number in an Error: e, or 0.
    fn number(&mut self, e: Option<TE>, line: u32) -> TE {
        match e {
            Some(e) if self.res(&e.ty) == Ty::U16 => e,
            Some(e) => TE { k: TEK::Cast(Box::new(e)), ty: Ty::U16, line },
            None => TE { k: TEK::Int(0), ty: Ty::U16, line },
        }
    }
    /// `e?`: the value of Some or Ok; None and Err go back to the caller at once. With a text
    /// they become an Error with it, and so do numbers without one where an Error is wanted.
    fn pass_on(&mut self, e: &Expr, text: Option<&Vec<u8>>, line: u32) -> Res<TE> {
        let te = |k, ty| TE { k, ty, line };
        if self.chained {
            return err(line, "in a chain a closure returns only at its end");
        }
        let x = self.looked(e)?;
        let Ty::Enum(id, targs) = self.res(&x.ty) else { unreachable!() };
        let (option, result) = (self.cx.enum_ids.get("Option").copied(), self.cx.enum_ids.get("Result").copied());
        let opt = option == Some(id);
        if !opt && result != Some(id) {
            return err(line, format!("? is for an Option or a Result, found {}", self.cx.show(&self.res(&x.ty))));
        }
        let ret = self.res(&self.ret.clone());
        // Whether the function gives an Error back.
        let error = self.cx.error().map(|i| Ty::Struct(i, Rc::new(vec![])));
        let fails = matches!(&ret, Ty::Enum(r, a) if Some(*r) == result && Some(self.res(&a[1])) == error);
        if text.is_some() && !fails {
            return err(line, format!("a text behind ? needs a function that returns a Result<..., Error>, but this one returns {}", self.cx.show(&ret)));
        }
        let same = match &ret {
            Ty::Enum(r, a) => *r == id && (opt || self.alike(&a[1], &targs[1])),
            _ => false,
        };
        if opt && fails && text.is_none() {
            return err(line, "None says nothing about what is wrong; write a text behind the ?");
        }
        if !same && !fails {
            return err(line, format!("? returns {}, but this function returns {}", if opt { "None".into() } else { format!("Err({})", self.cx.show(&self.res(&targs[1]))) }, self.cx.show(&ret)));
        }
        let (good, bad) = if opt { ("Some", "None") } else { ("Ok", "Err") };
        let (good, bad) = (self.cx.variant(id, good, line)?, self.cx.variant(id, bad, line)?);
        let v = self.declare(".t", targs[0].clone(), true, line);
        let mut arms = vec![(vec![good as i64], vec![(v, 0)], vec![])];
        let mut other = vec![];
        // What happens when it is not there, and the value that goes back.
        let mut first = vec![];
        let mut what = vec![];
        let mut code = self.number(None, line);
        if !opt {
            let ty = self.res(&targs[1]);
            let plain = same && text.is_none();
            let number = ty.int() || ty == Ty::Bool || self.is_int(&ty) || matches!(ty, Ty::Enum(..)) && self.cx.size(&ty, line)? == 1;
            if !plain && !same && text.is_none() && !number {
                return err(line, format!("a {} does not become an Error by itself; write a text behind the ?", self.cx.show(&ty)));
            }
            if plain || same || number {
                let w = self.declare(".t", targs[1].clone(), true, line);
                arms.push((vec![bad as i64], vec![(w, 0)], vec![]));
                let t = te(TEK::Local(w), targs[1].clone());
                if plain {
                    what.push(t)
                } else if same {
                    code = te(TEK::Field(Box::new(t), 1), Ty::U16)
                } else {
                    code = self.number(Some(t), line)
                }
            }
        }
        if fails && what.is_empty() {
            let t = self.expr(&Expr { k: EK::Str(text.cloned().unwrap_or_else(|| b"error".to_vec())), line })?;
            let t = self.fit(t, &Ty::Slice(Rc::new(Ty::U8), false))?;
            what.push(te(TEK::Make(None, vec![t, code]), error.unwrap()))
        }
        let n = if what.is_empty() { bad } else { self.cx.variant(result.unwrap(), "Err", line)? };
        first.push(TS::Return(Some(te(TEK::Make(Some(n), what), ret))));
        let full = arms.len() == 2;
        if full { arms[1].2 = first } else { other = first }
        Ok(te(TEK::Do(vec![TS::MatchE(x, arms, other, full)], Box::new(te(TEK::Local(v), targs[0].clone()))), targs[0].clone()))
    }
    /// The condition of an if or a while; what it names is declared.
    fn test(&mut self, e: &Expr) -> Res<Test> {
        if let EK::Let(p, v) = &e.k {
            let x = self.looked(v)?;
            if self.cx.niche(&self.res(&x.ty)).is_none() || p.lends() {
                let (k, binds) = self.pattern(p, &x, false)?;
                self.none_left(&x, k, &binds)?;
                return Ok(Test::Find(x, k, binds));
            }
            return Ok(Test::Is(self.found(p, x, e.line)?));
        }
        let mut all = vec![];
        self.links(e, &mut all)?;
        if all.iter().any(|l| matches!(l, Link::Take(..))) {
            return Ok(Test::Owned(self.taking(all, e.line)));
        }
        let all = all.into_iter().map(|l| if let Link::Is(c) = l { c } else { unreachable!() });
        Ok(Test::Is(all.reduce(|a, b| both(a, b, e.line)).unwrap()))
    }
    /// Whether `&&` joins a `let` that looks at a tag to something, and none that takes an owner.
    fn finds(&mut self, e: &Expr) -> bool {
        fn lets<'a>(e: &'a Expr, out: &mut Vec<(&'a Expr, &'a Expr)>) {
            match &e.k {
                EK::Bin(BinOp::LAnd, a, b) => {
                    lets(a, out);
                    lets(b, out)
                }
                EK::Let(p, v) => out.push((p, v)),
                _ => (),
            }
        }
        fn plain(e: &Expr) -> bool {
            matches!(e.k, EK::Name(_)) || matches!(&e.k, EK::Field(a, _) if plain(a))
        }
        let mut all = vec![];
        lets(e, &mut all);
        let mut tag = false;
        for (p, v) in all {
            let n = match &p.k {
                EK::Name(n) | EK::Call(n, _) | EK::Variant(_, n, _) | EK::Field(_, n) => n.as_str(),
                _ => return false,
            };
            if matches!(n, "Some" | "None" | "Ok" | "Err") {
                // What is in it shows only where the value is a plain one.
                if !plain(v) {
                    return false;
                }
                let Ok(x) = self.expr(v) else { return false };
                let t = self.res(&x.ty);
                if self.cx.moves(&t) || contains_var(&t) {
                    return false;
                }
                continue;
            }
            tag = true;
            // Which enum it is, the name of the variant says well enough.
            for i in 0..self.cx.enums.len() {
                if self.cx.enums[i].variants.iter().any(|v| v.0 == n) && (!self.cx.enums[i].params.is_empty() || self.cx.moves(&Ty::Enum(i, Rc::default()))) {
                    return false;
                }
            }
        }
        tag
    }
    /// Those conditions, in their order.
    fn steps(&mut self, e: &Expr, all: &mut Vec<Link>) -> Res<()> {
        match &e.k {
            EK::Bin(BinOp::LAnd, a, b) => {
                self.steps(a, all)?;
                self.steps(b, all)?
            }
            EK::Let(p, v) => {
                let x = self.looked(v)?;
                if self.cx.moves(&self.res(&x.ty)) {
                    return err(e.line, "internal: an owner in steps");
                }
                let (k, binds) = self.pattern(p, &x, false)?;
                self.none_left(&x, k, &binds)?;
                all.push(Link::Take(x, k, binds))
            }
            _ => {
                let c = self.cond(e)?;
                match all.last_mut() {
                    Some(Link::Is(d)) => *d = both(d.clone(), c, e.line),
                    _ => all.push(Link::Is(c)),
                }
            }
        }
        Ok(())
    }
    /// The conditions that `&&` joins, if there is a `let` among them.
    fn links(&mut self, e: &Expr, all: &mut Vec<Link>) -> Res<()> {
        fn any(e: &Expr) -> bool {
            matches!(e.k, EK::Let(..)) || matches!(&e.k, EK::Bin(BinOp::LAnd, a, b) if any(a) || any(b))
        }
        match &e.k {
            EK::Bin(BinOp::LAnd, a, b) if any(e) => {
                self.links(a, all)?;
                self.links(b, all)?
            }
            EK::Let(p, v) => {
                let x = self.looked(v)?;
                if self.cx.moves(&self.res(&x.ty)) {
                    let (k, binds) = self.pattern(p, &x, false)?;
                    self.none_left(&x, k, &binds)?;
                    all.push(Link::Take(x, k, binds))
                } else {
                    let c = self.found(p, x, e.line)?;
                    all.push(Link::Is(c))
                }
            }
            _ => {
                let c = self.cond(e)?;
                all.push(Link::Is(c))
            }
        }
        Ok(())
    }
    /// A condition that takes values with an owner. Where a part of it does not hold, `Fail` says
    /// that those taken so far end: ok = false; if a { match x { P => if b { ok = true } else
    /// { Fail }, _ => Fail } } else { Fail }
    fn taking(&mut self, all: Vec<Link>, line: u32) -> TE {
        let ok = self.declare(".t", Ty::Bool, true, line);
        let ok = TE { k: TEK::Local(ok), ty: Ty::Bool, line };
        let is = |n| TS::Set(ok.clone(), TE { k: TEK::Int(n), ty: Ty::Bool, line });
        let TEK::Local(v) = ok.k else { unreachable!() };
        let mut then = vec![is(1)];
        for l in all.into_iter().rev() {
            then = vec![match l {
                Link::Is(c) => TS::If(c, then, vec![TS::Fail]),
                Link::Take(x, k, binds) => TS::MatchE(x, vec![(vec![k as i64], binds, then)], vec![TS::Fail], false),
            }]
        }
        let mut first = vec![TS::Decl(v), is(0)];
        first.append(&mut then);
        TE { k: TEK::Do(first, Box::new(ok)), ty: Ty::Bool, line }
    }
    /// Whether the variant is there, as a value; then its names have their values.
    fn found(&mut self, p: &Expr, x: TE, line: u32) -> Res<TE> {
        let te = |k, ty| TE { k, ty, line };
        let some = self.cx.niche(&self.res(&x.ty)).filter(|_| !p.lends());
        let (k, binds) = self.pattern(p, &x, false)?;
        self.none_left(&x, k, &binds)?;
        if let Some(n) = some {
            // The pointer may be 0 in the variable, as long as nothing asks for it.
            let rel = if k == n { BinOp::Ne } else { BinOp::Eq };
            let zero = |t: Ty| Box::new(te(TEK::Int(0), t));
            let [(v, _)] = binds[..] else {
                return Ok(te(TEK::Bin(rel, Box::new(te(TEK::Cast(Box::new(x)), Ty::U16)), zero(Ty::U16)), Ty::Bool));
            };
            let t = self.vars[v].ty.clone();
            let me = te(TEK::Local(v), t.clone());
            let set = TS::Init(me.clone(), te(TEK::Cast(Box::new(x)), t.clone()));
            return Ok(te(TEK::Do(vec![set], Box::new(te(TEK::Bin(rel, Box::new(me), zero(t)), Ty::Bool))), Ty::Bool));
        }
        let mut first = Vec::new();
        let ok = self.fresh_var(te(TEK::Int(0), Ty::Bool), Ty::Bool, line, &mut first);
        // In a loop, what they had the last time is over, also when the pattern does not fit now.
        first.push(TS::End(binds.iter().map(|b| b.0).collect()));
        first.push(TS::MatchE(x, vec![(vec![k as i64], binds, vec![TS::Set(ok.clone(), te(TEK::Int(1), Ty::Bool))])], vec![], false));
        Ok(te(TEK::Do(first, Box::new(ok)), Ty::Bool))
    }
    /// The number of the variant, and the variables that take its values.
    fn pattern(&mut self, k: &Expr, e: &TE, mutable: bool) -> Res<(usize, Vec<(V, usize)>)> {
        let Ty::Enum(id, targs) = self.res(&e.ty) else { unreachable!() };
        // Variant, Variant(names) or Enum.Variant
        let (n, args): (&str, &[Expr]) = match &k.k {
            EK::Name(n) => {
                self.cx.no_const(id, n, k.line)?;
                (n, &[])
            }
            EK::Call(n, a) => {
                self.cx.no_const(id, n, k.line)?;
                (n, a)
            }
            EK::Variant(_, n, a) => (n, a),
            EK::Field(_, n) => (n, &[]),
            _ => return err(k.line, format!("expected a variant of {}", self.cx.enums[id].name)),
        };
        if let EK::Variant(en, ..) = &k.k
            && *en != self.cx.enums[id].name
        {
            return err(k.line, format!("expected a variant of {}", self.cx.enums[id].name));
        }
        if let EK::Field(b, _) = &k.k
            && !matches!(&b.k, EK::Name(en) if *en == self.cx.enums[id].name)
        {
            return err(k.line, format!("expected a variant of {}", self.cx.enums[id].name));
        }
        let t = self.cx.variant(id, n, k.line)?;
        let mut binds = Vec::new();
        if !args.is_empty() {
            // What all variants have is read by name.
            let skip = self.cx.enums[id].common.len();
            let f: Vec<Ty> = self.cx.enums[id].variants[t].1[skip..].iter().map(|x| subst(x, &targs)).collect();
            if f.len() != args.len() {
                return err(k.line, format!("'{n}' carries {} values, not {}", f.len(), args.len()));
            }
            for (at, (a, t)) in args.iter().zip(f).enumerate().map(|(n, x)| (n + skip, x)) {
                let Some((x, lent, change)) = a.named() else {
                    if let EK::Addr(x) | EK::AddrMut(x) = &a.k
                        && let EK::Name(x) = &x.k
                    {
                        let how = if matches!(a.k, EK::Addr(_)) { "ref" } else { "ref mut" };
                        return err(a.line, format!("expected {how}: & in a pattern would take a copy of what a pointer leads to, as in Rust; to have '{x}' stand for what is there, write {how} {x}"));
                    }
                    return err(a.line, "expected a name for the value");
                };
                if lent != Lend::No {
                    self.lend_part(e, x, lent, a.line)?;
                    let v = self.declare(x, Ty::Lent(Rc::new(t), lent == Lend::Write), mutable, a.line);
                    self.vars[v].lent = lent;
                    binds.push((v, at))
                } else if x != "_" {
                    let t = self.found_in(e, t);
                    binds.push((self.declare(x, t, mutable || change, a.line), at))
                }
            }
            if k.lends()
                && let Some(b) = binds.iter().find(|b| self.takes(b.0))
            {
                return err(k.line, format!("'{}' would be moved out of what the other names are lent from; write ref {0} for it too", self.vars[b.0].name));
            }
        }
        if binds.iter().any(|b| self.takes(b.0)) {
            self.all_named(k.line, &e.ty, t, &binds)?
        }
        Ok((t, binds))
    }
    /// Who takes a value apart says who gets each part with an owner: when it would go is not guessed.
    fn all_named(&self, line: u32, ty: &Ty, variant: usize, binds: &[(V, usize)]) -> Res<()> {
        let (first, parts): (usize, Vec<Ty>) = match self.res(ty) {
            Ty::Enum(id, a) => {
                let first = self.cx.enums[id].common.len();
                (first, self.cx.enums[id].variants[variant].1[first..].iter().map(|t| subst(t, &a)).collect())
            }
            Ty::Struct(id, a) => (0, self.cx.structs[id].fields.iter().map(|f| subst(&f.1, &a)).collect()),
            t => unreachable!("{t:?} is not taken apart"),
        };
        if (first..).zip(&parts).any(|(n, t)| self.cx.own(&self.res(t)) && !binds.iter().any(|b| b.1 == n)) {
            return err(line, "a part with an owner has no name here; give it one, and it goes at the end of the block");
        }
        Ok(())
    }
    /// The same for what a condition looks at and leaves.
    fn none_left(&self, x: &TE, k: usize, binds: &[(V, usize)]) -> Res<()> {
        let Ty::Enum(id, a) = self.res(&x.ty) else { return Ok(()) };
        let mut parts = self.cx.enums[id].variants.iter().enumerate().flat_map(|(n, v)| v.1.iter().enumerate().map(move |(m, t)| (n, m, t)));
        if !x.place() && parts.any(|(n, m, t)| self.cx.own(&self.res(&subst(t, &a))) && !(n == k && binds.iter().any(|b| b.1 == m))) {
            return err(x.line, "this has an owner, and a condition leaves it without a name; give it one, use match, or take it with let on the line before");
        }
        Ok(())
    }
    /// Whether a part of `e` can be lent to the name `x` of a pattern.
    fn lend_part(&mut self, e: &TE, x: &str, lent: Lend, line: u32) -> Res<()> {
        fn stays(e: &TE) -> bool {
            match &e.k {
                TEK::Local(_) | TEK::Global(_) | TEK::Deref(_) | TEK::Index(_, _, false) => true,
                TEK::Field(b, _) | TEK::Index(b, _, true) => stays(b),
                _ => false,
            }
        }
        if x == "_" {
            return err(line, "expected a name behind ref; '_' alone takes nothing");
        }
        if !stays(e) {
            return err(line, format!("'{x}' cannot be lent from a value that has no place of its own; put it in a variable first, or write {x} without ref"));
        }
        if lent == Lend::Write {
            self.writable(e).map_err(|e| crate::Error { line, ..e })?
        }
        self.mark_addr(e);
        Ok(())
    }
    pub(crate) fn stmt(&mut self, s: &Stmt, out: &mut Vec<TS>) -> Res<()> {
        let line = s.line;
        let want = self.sink.take();
        match &s.k {
            SK::Var { name, mutable, ty, init } => {
                let t = match ty {
                    Some(t) => self.cx.ty(t)?,
                    None => self.fresh(Slot::Any),
                };
                let init = match init {
                    Some(e) => {
                        let e = self.wanted(e, &t)?;
                        let r = self.res(&e.ty);
                        if r == Ty::Void {
                            return err(line, "this call returns nothing");
                        }
                        Some(self.fit(e, &t)?)
                    }
                    None if !*mutable => return err(line, "let needs a value"),
                    None if self.cx.points(&t) => return err(line, self.cx.unset(name, &t)),
                    None => None,
                };
                // Nobody has the value.
                let init = match init {
                    Some(e) if name == "_" && e.place() && self.cx.own(&self.res(&e.ty)) => {
                        return err(line, "let _ = lets go of what a call gives, not of a variable; call the function that takes it, like close(f)");
                    }
                    Some(e) if name == "_" => {
                        // Not the same as a call whose result nobody wants: see safe::marks.
                        let (ty, line) = (e.ty.clone(), e.line);
                        out.push(TS::Expr(if self.cx.own(&self.res(&ty)) { TE { k: TEK::Do(vec![], Box::new(e)), ty, line } } else { e }));
                        return Ok(());
                    }
                    e => e,
                };
                let v = self.declare(name, t.clone(), *mutable, line);
                out.push(match init {
                    Some(e) => TS::Init(TE { k: TEK::Local(v), ty: t, line }, e),
                    None => TS::Decl(v),
                })
            }
            SK::Take { mutable, name, parts, init } => {
                let e = self.expr(init)?;
                let Ty::Struct(id, targs) = self.res(&e.ty) else {
                    return err(line, format!("only a struct or a tuple is taken apart like this, found {}; with an enum write an else {{ ... }} behind it, or use match", self.cx.show(&self.res(&e.ty))));
                };
                self.cx.inside(id, line, "take one apart")?;
                let d = &self.cx.structs[id];
                if d.name != *name || d.fields.len() != parts.len() {
                    let what = if d.name.starts_with('(') { self.cx.show(&self.res(&e.ty)) } else { d.name.clone() };
                    return err(line, format!("expected {what} with {} names", d.fields.len()));
                }
                let f: Vec<Ty> = d.fields.iter().map(|f| subst(&f.1, &targs)).collect();
                self.mark_place(&e);
                let mut binds = Vec::new();
                for (n, (p, t)) in parts.iter().zip(f).enumerate() {
                    let Some((x, Lend::No, change)) = p.named() else { return err(p.line, "expected a name for the field") };
                    if x != "_" {
                        let t = self.found_in(&e, t);
                        binds.push((self.declare(x, t, *mutable || change, p.line), n))
                    }
                }
                self.all_named(line, &e.ty, 0, &binds)?;
                out.push(TS::Take(e, binds))
            }
            SK::LetElse { mutable, pat, init, other } => {
                let e = self.looked(init)?;
                let other = self.block(other)?;
                if !leaves(&other, None) {
                    return err(line, "the block after else must leave: return, break, continue, or a call that never comes back");
                }
                let (k, binds) = self.pattern(pat, &e, *mutable)?;
                out.push(TS::MatchE(e, vec![(vec![k as i64], binds, vec![])], other, false))
            }
            SK::Assign(l, op, r) => {
                let l = self.expr(l)?;
                self.writable(&l)?;
                self.mark_place(&l);
                let mut r = self.wanted(r, &l.ty)?;
                let l = if op.is_some() && checked(&l) {
                    // The value first, then the index, once.
                    if l.acts() && !matches!(r.k, TEK::Int(_)) {
                        let t = r.ty.clone();
                        r = self.fresh_var(r, t, line, out)
                    } else if r.calls() {
                        r = self.once(r, out)
                    }
                    let l = self.steady(l, out);
                    if l.calls() && !level(&l) { self.place_once(l, out) } else { l }
                } else { l };
                let v = match op {
                    None => self.fit(r, &l.ty)?,
                    Some(op) => self.bin(*op, l.clone(), r, line)?,
                };
                out.push(if op.is_some() { TS::Update(l, v) } else { TS::Set(l, v) })
            }
            SK::Expr(e) => {
                let x = match &want {
                    Some(t) => self.wanted(e, t)?,
                    None => self.expr(e)?,
                };
                if let Some(t) = want
                    && self.res(&x.ty) != Ty::Void
                {
                    let x = self.fit(x, &t)?;
                    self.give(x, out);
                    return Ok(());
                }
                if !matches!(x.k, TEK::Call(..) | TEK::CallP(..) | TEK::Replace(..) | TEK::Do(..) | TEK::Panic(_)) {
                    return err(line, "this expression has no effect");
                }
                if matches!(self.res(&x.ty), Ty::Enum(o, _) if self.cx.enum_ids.get("Result") == Some(&o)) {
                    return err(line, "this may have failed; use what it gives, or write let _ = in front to let it go");
                }
                if let Some(line) = s.on
                    && self.res(&x.ty) != Ty::Void
                {
                    return err(line, GOES_ON);
                }
                let never = matches!(x.k, TEK::Call(f, _) if self.cx.never.contains(&f));
                out.push(TS::Expr(x));
                if never {
                    out.push(TS::Never)
                }
            }
            SK::If(c, t, e) if want.is_none() && matches!(c.k, EK::Bin(BinOp::LAnd, ..)) && (e.is_empty() || leaves_at_end(t)) && self.finds(c) => {
                // One question after the other, each inside of the one before it: no flag says how
                // they came out. What stands behind `else` can come behind all of it.
                self.scope.push(vec![]);
                let mut all = vec![];
                self.steps(c, &mut all)?;
                let mut t = self.arm(t, &want)?;
                self.end_scope(&mut t);
                for l in all.into_iter().rev() {
                    t = vec![match l {
                        Link::Is(c) => TS::If(c, t, vec![]),
                        Link::Take(x, k, binds) => TS::MatchE(x, vec![(vec![k as i64], binds, t)], vec![], false),
                    }]
                }
                out.append(&mut t);
                let b = self.arm(e, &want)?;
                out.extend(b)
            }
            SK::If(c, t, e) => {
                self.scope.push(vec![]);
                let s = match self.test(c)? {
                    Test::Is(c) | Test::Owned(c) => {
                        let mut t = self.arm(t, &want)?;
                        self.end_scope(&mut t);
                        TS::If(c, t, self.arm(e, &want)?)
                    }
                    Test::Find(x, k, binds) => {
                        let mut t = self.arm(t, &want)?;
                        self.end_scope(&mut t);
                        TS::MatchE(x, vec![(vec![k as i64], binds, t)], self.arm(e, &want)?, false)
                    }
                };
                out.push(s)
            }
            SK::While(c, b) => {
                self.scope.push(vec![]);
                let c = self.in_loop(|x| x.test(c))?;
                let mut b = self.loop_block(b)?;
                self.end_scope(&mut b);
                out.push(match c {
                    Test::Is(c) => TS::While(c, b),
                    Test::Owned(c) => TS::Loop(vec![TS::If(c, b, vec![TS::Break])], false),
                    Test::Find(x, k, binds) => TS::Loop(vec![TS::MatchE(x, vec![(vec![k as i64], binds, b)], vec![TS::Break], false)], false),
                })
            }
            SK::Loop(b) => {
                let goal = self.goal;
                let (b, stays) = self.in_loop(|c| {
                    c.outlet = want.map(|t| (t, goal));
                    c.left = false;
                    Ok((c.block(b)?, !c.left))
                })?;
                out.push(TS::Loop(b, stays))
            }
            SK::For { var, lo, hi, body } => {
                let (a, b, t) = self.range(lo, hi, line)?;
                self.scope.push(vec![]);
                let v = self.declare(var, t, false, line);
                let body = self.loop_block(body)?;
                self.scope.pop();
                out.push(TS::For(v, a, b, body))
            }
            SK::Chain { pat, over, body } => self.for_chain(pat, over, body, line, out)?,
            SK::Each { var, by_ref: Lend::No, arr, body } if matches!(arr.k, EK::Range(..)) || {
                let (base, steps) = crate::chain::steps(arr);
                if steps.is_empty() { matches!(arr.k, EK::Addr(_) | EK::AddrMut(_)) && self.is_source(&base) } else { self.starts(&base, steps[0].0) }
            } => self.for_chain(&ast::Pat::Name(var.clone()), arr, body, line, out)?,
            SK::Each { var, by_ref, arr, body } => {
                let a = self.expr(arr)?;
                let mut a = self.text(a)?;
                let (n, t) = match self.res(&a.ty) {
                    Ty::Arr(n, t) => (n, t),
                    Ty::Slice(t, _) => (0, t),
                    Ty::List(_, t) => {
                        a = self.items(&a, false)?;
                        (0, t)
                    }
                    Ty::Struct(id, _) => return self.iterate(id, var, *by_ref, arr, a.place(), body, line, out),
                    t => return err(line, format!("'for' goes over a range, an array, a slice, a list or a struct with a 'next', found {}", self.cx.show(&t))),
                };
                self.scope.push(vec![]);
                let (p, v) = if *by_ref != Lend::No {
                    if *by_ref == Lend::Write {
                        self.all_change(&a)?
                    }
                    (self.declare(var, Ty::Lent(t.clone(), *by_ref == Lend::Write), false, line), None)
                } else {
                    let x = self.res(&t);
                    if self.cx.own(&x) || self.cx.solo(&x) {
                        return err(line, format!("the elements have owners and are not copied; write 'for {var} in &...'"));
                    }
                    let p = self.declare(&format!("{var}$p"), Ty::Ptr(t.clone()), false, line);
                    (p, Some(self.declare(var, (*t).clone(), false, line)))
                };
                // Of a slice only its value is read.
                if !matches!((&a.k, self.res(&a.ty)), (TEK::Local(_), Ty::Slice(..))) {
                    self.mark_addr(&a)
                }
                let body = self.loop_block(body)?;
                self.scope.pop();
                out.push(TS::Each(p, v, a, n, body))
            }
            SK::Match(e, arms, other) => {
                let mut e = self.expr(e)?;
                self.no_ref(&e)?;
                if let Ty::Ref(t) = self.res(&e.ty)
                    && let Ty::Enum(..) = *t
                {
                    e = self.behind(e, &t, line)
                }
                if let Ty::Enum(id, _) = self.res(&e.ty) {
                    self.mark_place(&e);
                    return self.match_enum(e, id, arms, other, line, &want, out);
                }
                if self.res(&e.ty) != Ty::Bool {
                    self.need_int(&e)?
                }
                let mut v = Vec::new();
                let mut seen = Vec::new();
                for (keys, b) in arms {
                    let mut ks = Vec::new();
                    for k in keys {
                        let mut c = self.cx.cval(k)?;
                        if let Some(t) = &c.ty
                            && !self.unify(t, &e.ty)
                        {
                            return err(k.line, "the key has another type");
                        }
                        if c.any {
                            c.v = self.res(&e.ty).cut(c.v)
                        }
                        if c.ty.is_none() && self.res(&e.ty) == Ty::Bool {
                            return err(k.line, "expected bool, found an integer");
                        }
                        if seen.contains(&c.v) {
                            return err(k.line, format!("{} is matched twice", c.v));
                        }
                        seen.push(c.v);
                        if self.res(&e.ty) != Ty::Bool {
                            self.lits.push((c.v, e.ty.clone(), k.line))
                        }
                        ks.push(c.v)
                    }
                    v.push((ks, self.arm(b, &want)?))
                }
                let all = match self.res(&e.ty) {
                    Ty::Bool => 2,
                    Ty::U8 | Ty::I8 => 256,
                    _ => usize::MAX,
                };
                let full = seen.len() == all;
                let o = match other {
                    Some(b) => self.arm(b, &want)?,
                    None if full => vec![],
                    None => return err(line, "match does not cover every value; add '_ => ...' ('_ => {}' to do nothing)"),
                };
                out.push(TS::Match(e, v, o, full))
            }
            SK::Break(_) | SK::Continue => {
                if self.loops == 0 {
                    return err(line, "break and continue belong in a loop");
                }
                if let SK::Break(Some(e)) = &s.k {
                    let Some((t, to)) = self.outlet.clone() else { return err(line, "this loop is no value, so break stands alone") };
                    let x = self.wanted(e, &t)?;
                    if self.res(&x.ty) == Ty::Void {
                        return err(line, "this gives nothing");
                    }
                    let x = self.fit(x, &t)?;
                    let goal = std::mem::replace(&mut self.goal, to);
                    self.give(x, out);
                    self.goal = goal;
                    if to.is_none() {
                        return Ok(());
                    }
                } else if let SK::Break(None) = s.k {
                    self.left = true
                }
                out.push(if matches!(s.k, SK::Continue) { TS::Continue } else { TS::Break })
            }
            SK::Return(e) => {
                if self.chained {
                    return err(line, "in a chain a closure returns only at its end");
                }
                let ret = self.ret.clone();
                let e = match (e, &ret) {
                    (None, Ty::Void) => None,
                    (None, _) => return err(line, format!("return needs a value of type {}", self.cx.show(&ret))),
                    (Some(_), Ty::Void) => return err(line, "this function returns nothing"),
                    (Some(e), _) => {
                        let e = self.wanted(e, &ret)?;
                        Some(self.fit(e, &ret)?)
                    }
                };
                out.push(TS::Return(e))
            }
            SK::Block(b) => {
                let b = self.arm(b, &want)?;
                out.extend(b)
            }
            SK::Atomic(b) if self.held.is_some() => {
                let b = self.arm(b, &want)?;
                out.extend(b)
            }
            SK::Atomic(b) => {
                self.scope.push(vec![]);
                if self.cx.handlers.is_empty() { out.push(self.off(line)) } else {
                    let ty = Ty::Struct(self.cx.struct_ids[&format!("{}.Off", crate::modules::ATOMIC)], Rc::default());
                    let f = self.cx.fn_ids[&format!("{}.off", crate::modules::ATOMIC)];
                    let v = self.declare(HELD, ty.clone(), false, line);
                    self.held = Some(v);
                    out.push(TS::Init(TE { k: TEK::Local(v), ty: ty.clone(), line }, TE { k: TEK::Call(f, vec![]), ty, line }))
                }
                let b = self.arm(b, &want);
                self.held = None;
                out.extend(b?);
                self.end_scope(out)
            }
            SK::Unsafe(b) => {
                let b = self.open(line, |c| c.arm(b, &want))?;
                out.extend(b)
            }
        }
        Ok(())
    }
    fn match_enum(&mut self, e: TE, id: usize, arms: &[(Vec<Expr>, ast::Block)], other: &Option<ast::Block>, line: u32, want: &Option<Ty>, out: &mut Vec<TS>) -> Res<()> {
        let mut v = Vec::new();
        let mut seen: Vec<usize> = Vec::new();
        for (keys, b) in arms {
            let mut tags = Vec::new();
            self.scope.push(vec![]);
            let (mut binds, mut first) = (Vec::new(), 0);
            for k in keys {
                let (t, found) = self.pattern(k, &e, false)?;
                if seen.contains(&t) {
                    return err(k.line, format!("'{}' is matched twice", self.cx.enums[id].variants[t].0));
                }
                seen.push(t);
                tags.push(t as i64);
                if tags.len() == 1 {
                    binds = found;
                    first = t;
                    continue;
                }
                // Alternatives give the same names to values that lie in the same place.
                let off = |n: usize| self.cx.layout(&self.res(&e.ty), Some(n), k.line).map(|l| l.0);
                let (x, y) = (off(first)?, off(t)?);
                let same = binds.len() == found.len() && found.iter().all(|(v, n)| binds.iter().any(|(w, m)| {
                    let (a, b) = (&self.vars[*v], &self.vars[*w]);
                    a.name == b.name && a.lent == b.lent && self.res(&a.ty) == self.res(&b.ty) && x[*m] == y[*n]
                }));
                if !same {
                    return err(k.line, "alternatives with '|' can only name the same values, of the same type and in the same place");
                }
                let names = self.scope.last_mut().unwrap();
                names.truncate(names.len() - found.len())
            }
            let mut b = self.arm(b, want)?;
            self.end_scope(&mut b);
            v.push((tags, binds, b))
        }
        let d = &self.cx.enums[id];
        let missing: Vec<&str> = d.variants.iter().enumerate().filter(|(i, _)| !seen.contains(i)).map(|x| x.1.0.as_str()).collect();
        let full = missing.is_empty();
        let o = match other {
            Some(_) if full => return err(line, "every variant is matched, so '_' is never used"),
            Some(b) => self.arm(b, want)?,
            None if full => vec![],
            None => return err(line, format!("match on {} misses {}", d.name, missing.join(", "))),
        };
        out.push(TS::MatchE(e, v, o, full));
        Ok(())
    }
    /// Whether it may be written to. Nothing is said when not.
    pub(crate) fn is_open(&self, l: &TE) -> bool {
        let n = self.cx.found.borrow().len();
        let r = self.writable(l).is_ok();
        let said = self.cx.found.borrow_mut().drain(n..).count();
        r && said == 0
    }
    pub(crate) fn writable(&self, l: &TE) -> Res<()> {
        match &l.k {
            TEK::Local(v) if !self.vars[*v].mutable => {
                err(l.line, format!("'{}' does not change; declare it with var (let mut), or write mut in front of its name in a pattern or a parameter", self.vars[*v].name))
            }
            TEK::Global(g) if !self.cx.globals[*g].2 => {
                err(l.line, format!("'{}' does not change; declare it with let mut, or var for short", self.cx.globals[*g].0))
            }
            TEK::Deref(p) if matches!(p.k, TEK::Local(v) if self.vars[v].lent == Lend::Read) => {
                let TEK::Local(v) = p.k else { unreachable!() };
                let to_read = |msg| Err(crate::Error { line: l.line, msg, file: None, more: vec![], rule: Some(2) });
                if !self.vars[v].param {
                    return to_read(format!("'{0}' is only lent for reading; to change it, write ref mut {0} in the pattern", self.vars[v].name));
                }
                to_read(format!("'{0}' is only lent for reading; to change it, take it as '{0}: &mut {1}'", self.vars[v].name, self.cx.show(&self.res(&l.ty))))
            }
            TEK::Deref(p) if matches!(self.res(&p.ty), Ty::Lent(_, false)) && !matches!(p.k, TEK::Addr(..)) => {
                self.cx.view(l.line, "this is only a view to read; to write through it takes &mut where it is made");
                Ok(())
            }
            TEK::Deref(p) | TEK::Index(p, _, false) if matches!(p.k, TEK::Str(_)) => {
                self.cx.view(l.line, "this is only a view to read; to write through it takes a []mut");
                Ok(())
            }
            TEK::Deref(p) if let TEK::Addr(a, _) = &p.k => self.writable(a),
            TEK::Local(_) | TEK::Global(_) | TEK::Deref(_) => Ok(()),
            TEK::Index(b, _, true) | TEK::Field(b, _) => self.writable(b),
            TEK::Index(b, ..) => {
                if let TEK::Half(a, _) = &b.k
                    && !self.may_change(a)
                {
                    self.cx.view(l.line, "this is only a view to read; to write through it takes a []mut")
                }
                Ok(())
            }
            _ => err(l.line, "this cannot be assigned to"),
        }
    }
    /// A place inside something else needs that something in memory.
    fn mark_place(&mut self, e: &TE) {
        if matches!(e.k, TEK::Index(..) | TEK::Field(..)) {
            self.mark_addr(e)
        }
    }
    pub(crate) fn mark_addr(&mut self, e: &TE) {
        match &e.k {
            TEK::Local(v) => self.vars[*v].addr_taken = true,
            TEK::Index(b, _, true) | TEK::Field(b, _) => self.mark_addr(b),
            _ => (),
        }
    }
    /// Whether this place is reached only for reading. Then a slice there is one to read, whatever it was
    /// made for.
    fn is_read(&self, e: &TE) -> bool {
        match &e.k {
            TEK::Field(b, _) | TEK::Index(b, _, true) | TEK::Do(_, b) => self.is_read(b),
            TEK::Deref(p) | TEK::Index(p, _, false) => self.leads_to_read(p),
            _ => false,
        }
    }
    fn leads_to_read(&self, p: &TE) -> bool {
        match &p.k {
            _ if let Ty::Slice(_, m) | Ty::Lent(_, m) = self.res(&p.ty) => !m,
            TEK::Half(a, _) | TEK::Slice(a, _) | TEK::Bin(_, a, _) | TEK::Do(_, a) | TEK::Cast(a) => self.leads_to_read(a),
            TEK::Addr(a, _) => self.is_read(a),
            TEK::Local(v) => self.to_read.contains(v),
            _ => false,
        }
    }
    /// The type that what is in this place has for who gets it from there.
    fn found_in(&self, e: &TE, t: Ty) -> Ty {
        match self.res(&t) {
            Ty::Slice(x, true) if self.is_read(e) => Ty::Slice(x, false),
            Ty::Lent(x, true) if self.is_read(e) => Ty::Lent(x, false),
            _ => t,
        }
    }
    /// The type of what lies in this place: who only lends it does not get it from there.
    fn stored(&self, e: &TE) -> Ty {
        match &e.k {
            TEK::Field(b, n) if let Ty::Struct(i, a) = self.res(&b.ty) => subst(&self.cx.structs[i].fields[*n].1, &a),
            TEK::Index(b, _, true) if let Ty::Arr(_, t) | Ty::List(_, t) = self.res(&b.ty) => (*t).clone(),
            TEK::Deref(p) | TEK::Index(p, _, false) if let Ty::Lent(t, _) = self.res(&p.ty) => (*t).clone(),
            _ => e.ty.clone(),
        }
    }
    pub(crate) fn expr(&mut self, e: &Expr) -> Res<TE> {
        let mut x = self.expr_(e)?;
        if x.place() && matches!(self.res(&x.ty), Ty::Slice(_, true) | Ty::Lent(_, true)) {
            x.ty = self.found_in(&x, x.ty.clone())
        }
        Ok(x)
    }
    fn expr_(&mut self, e: &Expr) -> Res<TE> {
        let line = e.line;
        let te = |k, ty| Ok(TE { k, ty, line });
        match &e.k {
            EK::Int(v) => {
                let t = self.fresh(Slot::Int);
                self.lits.push((*v, t.clone(), line));
                te(TEK::Int(*v), t)
            }
            EK::Bool(b) => te(TEK::Int(*b as i64), Ty::Bool),
            EK::Print(b, v) => return self.print(b.as_deref(), v, line),
            EK::Try(a, text) => return self.pass_on(a, text.as_ref(), line),
            EK::Mut(_) => err(line, "expected an expression: mut stands in front of a name that is new here"),
            EK::Ref(..) => err(line, "expected & or &mut: ref stands in front of a name in a pattern"),
            EK::Let(..) => err(line, "let ... = ... stands in the condition of an if or a while, alone or joined with &&"),
            EK::Str(s) => {
                let i = match self.cx.strs.iter().position(|x| x == s) {
                    Some(i) => i,
                    None => {
                        self.cx.strs.push(s.clone());
                        self.cx.strs.len() - 1
                    }
                };
                let p = TE { k: TEK::Str(i), ty: Ty::Ptr(Rc::new(Ty::U8)), line };
                let n = TE { k: TEK::Int(s.len() as i64), ty: Ty::U16, line };
                te(TEK::Slice(Box::new(p), Box::new(n)), Ty::Slice(Rc::new(Ty::U8), false))
            }
            EK::Name(n) => {
                if let Some(v) = self.find(n, line) {
                    let ty = self.vars[v].ty.clone();
                    if matches!(ty, Ty::Clo(_)) {
                        return err(line, format!("'{n}' is only lent here: call it, or lend it on with &{n}"));
                    }
                    return te(TEK::Local(v), ty);
                }
                if let Some(Some(c)) = self.cx.consts.get(n).cloned() {
                    let t = match c.ty {
                        Some(t) => t,
                        None => {
                            let t = self.fresh(Slot::Int);
                            self.lits.push((c.v, t.clone(), line));
                            t
                        }
                    };
                    return te(TEK::Int(c.v), t);
                }
                if let Some(&g) = self.cx.global_ids.get(n) {
                    if self.cx.atomic.contains(&g) && self.held.is_none() {
                        return err(line, format!("'{n}' is an atomic var: write atomic {{ }} around what uses it"));
                    }
                    return te(TEK::Global(g), self.cx.globals[g].1.clone());
                }
                if let Some(&f) = self.cx.fn_ids.get(n) {
                    self.cx.usable(f, line)?;
                    return te(TEK::Func(f), Ty::Fn(self.cx.sigs[f].clone()));
                }
                if let Some(id) = self.cx.owner(n) {
                    return self.build(id, n, &[], line);
                }
                err(line, format!("'{n}' is not defined"))
            }
            EK::SizeOf(t) => {
                let v = self.cx.size(&self.cx.ty(t)?, line)? as i64;
                let t = self.fresh(Slot::Int);
                self.lits.push((v, t.clone(), line));
                te(TEK::Int(v), t)
            }
            EK::Un(op, a) => {
                let a = self.expr(a)?;
                if let (UnOp::Neg, &TEK::Int(v), Ty::Var(_)) = (op, &a.k, self.res(&a.ty)) {
                    self.unlit(v, &a.ty);
                    self.lits.push((-v, a.ty.clone(), line));
                    return te(TEK::Int(-v), a.ty);
                }
                // -~5 is 6 in every type.
                if let (UnOp::Neg, TEK::Un(UnOp::Not, n), Ty::Var(_)) = (op, &a.k, self.res(&a.ty))
                    && let TEK::Int(v) = n.k
                {
                    self.unlit(v, &a.ty);
                    self.lits.push((v + 1, a.ty.clone(), line));
                    return te(TEK::Int(v + 1), a.ty);
                }
                // Of one below zero, ~ gives one that is not: any type can have that.
                if let (UnOp::Not, &TEK::Int(v @ ..0), Ty::Var(_)) = (op, &a.k, self.res(&a.ty)) {
                    self.unlit(v, &a.ty);
                    self.lits.push((!v, a.ty.clone(), line));
                    return te(TEK::Int(!v), a.ty);
                }
                if *op == UnOp::LNot {
                    if !self.unify(&a.ty, &Ty::Bool) {
                        return err(line, "'!' works on bool; use ~ for bits");
                    }
                } else {
                    self.need_int(&a)?
                }
                let t = a.ty.clone();
                if let (TEK::Int(v), r) = (&a.k, self.res(&t))
                    && r.int()
                {
                    return te(TEK::Int(r.cut(if *op == UnOp::Neg { -v } else { !v })), t);
                }
                te(TEK::Un(*op, Box::new(a)), t)
            }
            EK::New(a) => return self.new_node(a, line),
            EK::Bin(op, a, b) => {
                let two = matches!(op, BinOp::Eq | BinOp::Ne);
                let lent = |e: &Expr| matches!(e.k, EK::Addr(_) | EK::AddrMut(_));
                if two && lent(a) && lent(b) {
                    return err(line, "this compares where the two are, not what they hold; leave out the &, or write `as usize` behind both");
                }
                let (a, b) = (self.expr(a)?, self.expr(b)?);
                let e = self.bin(*op, a, b, line)?;
                if two
                    && let TEK::Bin(_, a, b) = &e.k
                    && let t = self.res(&a.ty)
                    && let none = [a, b].iter().any(|x| matches!(&x.k, TEK::Make(_, v) if v.is_empty()))
                    && let t = if let (Ty::Enum(i, v), Some(n), false) = (&t, self.cx.niche(&t), none) { subst(&self.cx.enums[*i].variants[n].1[0], v) } else { t }
                    && matches!(self.res(&t), Ty::Ptr(t) if self.res(&t) == Ty::U8)
                {
                    return err(line, "this compares addresses, not texts; str.eq(a, b) looks at the bytes, and `as usize` behind both compares where they are");
                }
                Ok(e)
            }
            EK::Unsafe(a) => self.open(line, |c| c.expr(a)),
            EK::Stmt(s) => {
                let t = self.fresh(Slot::Any);
                return self.value(s, t);
            }
            EK::Range(..) => err(line, "a range belongs in a 'for' or at the start of a chain"),
            EK::Closure(..) => err(line, "a closure needs a place that says its type: a parameter of type &fn(...), or fn(...) if it uses no outer variables"),
            EK::CallP(f, args) => {
                if let EK::Field(r, n) = &f.k
                    && let Some(x) = self.method(r, n, args, line)?
                {
                    return Ok(x);
                }
                let f = self.expr(f)?;
                self.call_value(f, args, line)
            }
            EK::Call(n, args) if self.lookup(n).is_some() => {
                let v = self.find(n, line).unwrap();
                let ty = self.vars[v].ty.clone();
                let f = if matches!(ty, Ty::Clo(_)) { TE { k: TEK::Local(v), ty, line } } else { self.expr(&Expr { k: EK::Name(n.clone()), line })? };
                self.call_value(f, args, line)
            }
            EK::Call(n, args) if self.cx.to_usize(n, args) => self.expr(&as_usize(&args[0], line)),
            EK::Call(n, args) => {
                // What `for` asks was named by the struct, not here.
                let (n, named) = n.strip_prefix(NEXT).map_or((&**n, true), |n| (n, false));
                if !self.cx.fn_ids.contains_key(n) {
                    if let Some(&id) = self.cx.struct_ids.get(n) {
                        return self.make_struct(id, args, line);
                    }
                    if let Some(id) = self.cx.owner(n) {
                        self.cx.no_const(id, n, line)?;
                        return self.build(id, n, args, line);
                    }
                    if let Some(x) = self.builtin(n, args, line)? {
                        return Ok(x);
                    }
                    if n == "replace" {
                        let [p, v] = &args[..] else { return err(line, "replace takes a place and its new value") };
                        let p = if let EK::AddrMut(p) = &p.k { self.expr(p)? } else {
                            let at = self.expr(p)?;
                            if !matches!(self.res(&at.ty), Ty::Lent(_, true)) {
                                return err(p.line, "replace changes this; write &mut in front");
                            }
                            self.there(at)
                        };
                        self.writable(&p)?;
                        self.mark_place(&p);
                        let v = self.expr(v)?;
                        let (v, t) = (self.fit(v, &p.ty)?, p.ty.clone());
                        return te(TEK::Replace(Box::new(p), Box::new(v)), t);
                    }
                }
                let Some(&f) = self.cx.fn_ids.get(n) else {
                    if self.cx.global_ids.contains_key(n) {
                        let f = self.expr(&Expr { k: EK::Name(n.into()), line })?;
                        return self.call_value(f, args, line);
                    }
                    return err(line, format!("function '{n}' is not defined"));
                };
                if named {
                    self.cx.usable(f, line)?;
                }
                let sig = self.cx.sigs[f].clone();
                let v = self.arguments(n, args, &sig, line)?;
                te(TEK::Call(f, v), sig.ret.clone())
            }
            EK::Index(a, i) => {
                let (a, i) = (self.expr(a)?, self.expr(i)?);
                self.need_int(&i)?;
                let a = match self.there(a) {
                    // Of a text in the source the length is known.
                    TE { k: TEK::Slice(p, _), .. } if matches!(p.k, TEK::Str(_)) => *p,
                    a => a,
                };
                match self.res(&a.ty) {
                    Ty::Arr(n, t) => {
                        if let Some(v) = self.sure(&i)
                            && !(0..n as i64).contains(&v)
                        {
                            return err(line, format!("index {v} is outside the array of {n}"));
                        }
                        let i = below(i, made(TEK::Int(n as i64), Ty::U16, line), false);
                        te(TEK::Index(Box::new(a), Box::new(i), true), (*t).clone())
                    }
                    Ty::Ptr(_) if let (TEK::Str(n), TEK::Int(v)) = (&a.k, &i.k)
                        && !(0..self.cx.strs[*n].len() as i64).contains(v) =>
                    {
                        err(line, format!("index {v} is outside the text of {}", self.cx.strs[*n].len()))
                    }
                    Ty::Ptr(t) if let TEK::Str(n) = a.k => {
                        let i = below(i, made(TEK::Int(self.cx.strs[n].len() as i64), Ty::U16, line), false);
                        te(TEK::Index(Box::new(a), Box::new(i), false), (*t).clone())
                    }
                    Ty::Ptr(t) => match (self.raw_into(&a, &t), &*t).1 {
                        Ty::Arr(n, e) => {
                            let ety = (**e).clone();
                            if let Some(v) = self.sure(&i)
                                && !(0..*n as i64).contains(&v)
                            {
                                return err(line, format!("index {v} is outside the array of {n}"));
                            }
                            let i = below(i, made(TEK::Int(*n as i64), Ty::U16, line), false);
                            let d = TE { k: TEK::Deref(Box::new(a)), ty: (*t).clone(), line };
                            te(TEK::Index(Box::new(d), Box::new(i), true), ety)
                        }
                        Ty::List(..) => {
                            let d = TE { k: TEK::Deref(Box::new(a)), ty: (*t).clone(), line };
                            self.item(d, i)
                        }
                        _ => te(TEK::Index(Box::new(a), Box::new(i), false), (*t).clone()),
                    },
                    Ty::List(..) => self.item(a, i),
                    Ty::Slice(t, m) => {
                        if let Some(v) = self.sure(&i)
                            && !(0..65535).contains(&if matches!(i.k, TEK::Int(_)) { v } else { Ty::U16.cut(v) })
                        {
                            return err(line, format!("index {v} is outside the slice"));
                        }
                        // Its address and its length belong together, whatever the index does.
                        let (a, again) = if !a.calls() && !i.calls() || matches!(a.k, TEK::Local(v) if !self.moves_on(v, &[&i])) { (a.clone(), a) } else {
                            let mut first = vec![];
                            let v = self.fresh_var(a, Ty::Slice(t.clone(), m), line, &mut first);
                            (after(first, v.clone()), v)
                        };
                        let i = below(i, made(TEK::Half(Box::new(again), false), Ty::U16, line), false);
                        let p = TE { k: TEK::Half(Box::new(a), true), ty: Ty::Ptr(t.clone()), line };
                        te(TEK::Index(Box::new(p), Box::new(i), false), (*t).clone())
                    }
                    t => err(line, format!("[ ] works on arrays, slices, lists and pointers, found {}", self.cx.show(&t))),
                }
            }
            EK::Slice(a, lo, hi) => {
                let a = self.expr(a)?;
                let a = self.there(a);
                let a = self.text(a)?;
                self.slice(a, lo.as_deref(), hi.as_deref(), line)
            }
            EK::Field(a, n) if self.enum_name(a).is_some() => {
                let id = self.enum_name(a).unwrap();
                self.build(id, n, &[], line)
            }
            // A function kept in a field.
            EK::Variant(en, n, args) if self.lookup(en).is_some() || !self.cx.enum_ids.contains_key(en) && self.cx.global_ids.contains_key(en) => {
                let r = Expr { k: EK::Name(en.clone()), line };
                if let Some(x) = self.method(&r, n, args, line)? {
                    return Ok(x);
                }
                let f = self.expr(&Expr { k: EK::Field(Box::new(r), n.clone()), line })?;
                self.call_value(f, args, line)
            }
            EK::Variant(en, n, args) => match self.cx.enum_ids.get(en) {
                Some(id) => self.build(*id, n, args, line),
                None if en.starts_with(|c: char| c.is_ascii_lowercase()) => err(line, format!("'{en}' is neither a variable nor a file used here; for a file, write 'use {en}' at the top")),
                None => err(line, format!("'{en}' is not an enum")),
            },
            EK::Field(a, n) => {
                let seen = (n == "len").then(|| (self.vars.iter().map(|v| v.caught).collect::<Vec<_>>(), self.clos.iter().map(|c| c.caught.len()).collect::<Vec<_>>()));
                let a = self.expr(a)?;
                let mut a = self.there(a);
                if n == "len" {
                    a = self.text(a)?
                }
                if let Ty::Ref(t) = self.res(&a.ty) {
                    a = TE { k: TEK::Deref(Box::new(a)), ty: (*t).clone(), line };
                    if let Ty::Enum(id, _) = &*t {
                        let d = &self.cx.enums[*id];
                        let Some(at) = d.common.iter().position(|f| f == n) else {
                            return err(line, format!("not every {} has a field '{n}'; look which one it is, with match or if let", d.name));
                        };
                        let t = d.variants[0].1[at].clone();
                        return te(TEK::Field(Box::new(a), at), t);
                    }
                }
                if let Ty::Ptr(t) = self.res(&a.ty) {
                    // How long an array is stands in its type: nothing is read.
                    if n != "len" || !matches!(*t, Ty::Arr(..)) {
                        self.raw_at(&a)
                    }
                    a = TE { k: TEK::Deref(Box::new(a)), ty: (*t).clone(), line }
                }
                if n == "len" {
                    match self.res(&a.ty) {
                        Ty::Arr(n, _) => {
                            // A closure that only asks for that uses nothing from outside.
                            let (vars, clos) = seen.unwrap();
                            self.vars.iter_mut().zip(vars).for_each(|(v, was)| v.caught = was);
                            self.clos.iter_mut().zip(clos).for_each(|(c, was)| c.caught.truncate(was));
                            return self.expr(&Expr { k: EK::Int(n as i64), line });
                        }
                        Ty::Slice(..) => return te(TEK::Half(Box::new(a), false), Ty::Usize),
                        Ty::List(..) => return te(TEK::Cast(Box::new(self.count(&a))), Ty::Usize),
                        _ => (),
                    }
                }
                let Ty::Struct(s, targs) = self.res(&a.ty) else {
                    return err(line, format!("{} has no field '{n}'", self.cx.show(&self.res(&a.ty))));
                };
                self.cx.inside(s, line, "look into one")?;
                let Some(at) = self.cx.structs[s].fields.iter().position(|f| f.0 == *n) else {
                    return err(line, format!("{} has no field '{n}'", self.cx.show(&self.res(&a.ty))));
                };
                let t = subst(&self.cx.structs[s].fields[at].1, &targs);
                te(TEK::Field(Box::new(a), at), t)
            }
            EK::Deref(a) => {
                let a = self.expr(a)?;
                let (Ty::Ptr(t) | Ty::Lent(t, _)) = self.res(&a.ty) else {
                    return err(line, format!(".* works on pointers, found {}", self.cx.show(&self.res(&a.ty))));
                };
                Ok(self.behind(a, &t, line))
            }
            EK::Addr(a) | EK::AddrMut(a) => {
                let change = matches!(e.k, EK::AddrMut(_));
                let mut a = self.expr(a)?;
                if change
                    && !a.place()
                    && let Ty::Slice(t, _) = self.res(&a.ty)
                {
                    // &mut x[a..b]: a part to write through; without it, it is one to read.
                    self.all_change(&a)?;
                    let mut x = &mut a;
                    loop {
                        x.ty = Ty::Slice(t.clone(), true);
                        let TEK::Do(_, y) = &mut x.k else { break };
                        x = y
                    }
                    return Ok(a);
                }
                if !a.lasts() {
                    return err(line, "& needs something in memory");
                }
                if change {
                    self.writable(&a)?
                }
                a.ty = self.stored(&a);
                self.mark_addr(&a);
                let t = Ty::Lent(Rc::new(a.ty.clone()), change);
                te(TEK::Addr(Box::new(a), change), t)
            }
            EK::As(a, t) => {
                let (mut a, t) = (self.expr(a)?, self.cx.ty(t)?);
                if let Ty::Lent(x, _) = self.res(&a.ty) {
                    a.ty = Ty::Ptr(x);
                    // Where a text starts.
                    if let TEK::Addr(p, _) = &a.k
                        && let TEK::Index(s, i, _) = &p.k
                        && let (TEK::Str(n), TEK::Int(0)) = (&s.k, &i.k)
                    {
                        a.k = TEK::Str(*n)
                    }
                }
                let from = self.res(&a.ty);
                // What is there at the most, of what may be missing.
                let inner = |t: &Ty| match t {
                    Ty::Enum(i, a) => self.cx.niche(t).map(|n| subst(&self.cx.enums[*i].variants[n].1[0], a)),
                    t => Some(t.clone()),
                };
                if [&from, &t].iter().any(|t| matches!(inner(t), Some(Ty::Ref(_)))) {
                    return err(line, "a Shared comes from new and from nowhere else, and is nothing but that; 'as' does not make or change one");
                }
                if [&from, &t].iter().any(|t| matches!(inner(t), Some(Ty::Lent(..)))) {
                    return err(line, "a & comes from & in front of something in memory, not from 'as'");
                }
                let width = |t: &Ty| if t.wide() { 2 } else { self.cx.w(t) };
                let fw = if matches!(from, Ty::Var(_)) { 2 } else { width(&from) };
                let some = |t: &Ty| self.cx.niche(t).is_some();
                let plain = |t: &Ty, w: u8| !matches!(t, Ty::Struct(..)) && (!matches!(t, Ty::Enum(..)) || w == 1 || some(t));
                if !matches!(width(&t), 1 | 2) || !matches!(fw, 1 | 2) || !plain(&from, fw) || matches!(t, Ty::Enum(..) | Ty::Struct(..)) && t != from && !some(&t) {
                    return err(line, "only integers, bool, pointers and enums without values convert with 'as'");
                }
                if some(&from) && matches!(t, Ty::Ptr(_) | Ty::Fn(_)) {
                    return err(line, "it may be None; look with if let Some(p) = ..., or match");
                }
                if matches!(t, Ty::Ptr(_) | Ty::Fn(_)) && matches!(a.k, TEK::Int(0)) {
                    return err(line, "nothing is at address 0; what may be missing is an Option<*T>");
                }
                if let Ty::Var(v) = from
                    && matches!(self.slots[v], Slot::Any)
                {
                    self.slots[v] = Slot::Int
                }
                if t == Ty::Bool && from != Ty::Bool {
                    return err(line, "to get a bool, compare: x != 0");
                }
                let far = |t: &Ty| matches!(t, Ty::Ptr(_) | Ty::Fn(_)) || self.cx.niche(t).is_some();
                if far(&t) != far(&from) {
                    // Addresses are 16 bits.
                    let int = if far(&from) { &t } else { &from };
                    if !matches!(int, Ty::Usize | Ty::Var(_)) {
                        return err(line, "pointers convert to and from usize only");
                    }
                }
                // Nobody sees where it is called that it was a number.
                if let Some(Ty::Fn(_)) = inner(&t) {
                    self.cx.raw(line, "a function made with `as`")
                }
                if let TEK::Int(v) = a.k {
                    // The literal itself takes the new type.
                    let fits = matches!(from, Ty::Var(_));
                    if fits {
                        let target = if t.int() { t.clone() } else { Ty::U16 };
                        // u8(-1) and u8(0x1234) keep the low bits, as at run time.
                        self.unlit(v, &a.ty);
                        let any = if v < 0 { Ty::I32 } else { Ty::U32 };
                        self.unify(&from, if t.wide() { &t } else { &any });
                        let v = match target {
                            Ty::U32 => v as u32 as i64,
                            Ty::I32 => v as i32 as i64,
                            Ty::U8 => v as u8 as i64,
                            Ty::I8 => v as i8 as i64,
                            Ty::I16 => v as i16 as i64,
                            _ => v as u16 as i64,
                        };
                        return te(TEK::Int(v), t);
                    }
                    if from.int() && t.int() {
                        return te(TEK::Int(t.cut(v)), t);
                    }
                }
                if let (Some(v), true) = (self.sure(&a), t.int()) {
                    return te(TEK::Int(t.cut(v)), t);
                }
                te(TEK::Cast(Box::new(a)), t)
            }
            EK::List(_) => err(line, "a list belongs in the definition of a global"),
        }
    }
    /// What this pointer leads to is looked at or changed.
    fn raw_at(&self, p: &TE) {
        // A text in the source is there for ever, and `index` knows its length.
        if !matches!(self.res(&p.ty), Ty::Ref(_) | Ty::Lent(..)) && !matches!(p.k, TEK::Str(_)) {
            self.cx.raw(p.line, "what a pointer leads to")
        }
    }
    /// The same with an index, or of a part. A pointer to one thing does not know what is beside it.
    fn raw_into(&self, p: &TE, to: &Ty) {
        if matches!(to, Ty::Arr(..) | Ty::List(..)) { self.raw_at(p) } else { self.cx.raw(p.line, "what a pointer leads to") }
    }
    /// What this pointer leads to, as a place. One that is a `*T` is raw.
    fn behind(&self, p: TE, t: &Ty, line: u32) -> TE {
        self.raw_at(&p);
        let ty = self.found_in(&TE { k: TEK::Deref(Box::new(p.clone())), ty: t.clone(), line }, t.clone());
        TE { k: TEK::Deref(Box::new(p)), ty, line }
    }
    /// The place itself, when this is a `&T` that leads there.
    pub(crate) fn there(&self, mut e: TE) -> TE {
        while let Ty::Lent(t, _) = self.res(&e.ty) {
            let line = e.line;
            e = self.behind(e, &t, line)
        }
        e
    }
    /// What is asked about here is a value, not where one is.
    fn no_ref(&self, e: &TE) -> Res<()> {
        let t = self.res(&e.ty);
        if !matches!(t, Ty::Lent(..) | Ty::Ptr(_)) {
            return Ok(());
        }
        err(e.line, format!("this is a {}, which only says where the value is; write .* behind it for the value", self.cx.show(&t)))
    }
    fn arguments(&mut self, n: &str, args: &[Expr], sig: &FnTy, line: u32) -> Res<Vec<TE>> {
        if sig.params.len() != args.len() {
            return err(line, format!("'{n}' takes {} arguments, not {}", sig.params.len(), args.len()));
        }
        let mut v = Vec::new();
        for (a, t) in args.iter().zip(&sig.params) {
            if let Ty::Clo(f) = t {
                v.push(self.lend_fn(n, a, f)?);
                continue;
            }
            let Ty::Lent(want, write) = t else {
                let a = self.wanted(a, t)?;
                v.push(self.fit(a, t)?);
                continue;
            };
            let write = *write;
            let x = match &a.k {
                EK::Addr(x) if !write => x,
                EK::AddrMut(x) if write => x,
                // One that was made before goes on.
                k if !matches!(k, EK::Addr(_) | EK::AddrMut(_)) && let Some(x) = self.lent_on(a)? => {
                    let x = self.fit(x, t)?;
                    // It is only lent: what it leads to is, when the call begins.
                    v.push(if x.place() {
                        let to = self.behind(x, want, a.line);
                        TE { k: TEK::Addr(Box::new(to), write), ty: t.clone(), line: a.line }
                    } else { x });
                    continue;
                }
                _ => return err(a.line, if write {
                    format!("'{n}' takes this as &mut {} and may change it; write &mut and the variable", self.cx.show(want))
                } else {
                    format!("'{n}' takes this as &{} and only reads it; write & and the variable", self.cx.show(want))
                }),
            };
            let mut x = self.expr(x)?;
            x.ty = self.stored(&x);
            if !self.alike(&x.ty, want) {
                let have = x.ty.clone();
                return self.differ(TE { line: a.line, ..x }, &have, want).map(|_| vec![]);
            }
            if !x.lasts() {
                return err(a.line, "& needs something in memory");
            }
            if write {
                self.writable(&x)?
            }
            self.mark_addr(&x);
            v.push(TE { k: TEK::Addr(Box::new(x), write), ty: t.clone(), line: a.line })
        }
        Ok(v)
    }
    /// The value of this, if it is a `&T`.
    fn lent_on(&mut self, a: &Expr) -> Res<Option<TE>> {
        let x = self.expr(a)?;
        Ok(if matches!(self.res(&x.ty), Ty::Lent(..)) { Some(x) } else { None })
    }
    // ---- slices, lists, iterators ----
    /// How many elements a list has, as it is kept, and the room for them.
    fn count(&self, l: &TE) -> TE {
        let Ty::List(n, _) = self.res(&l.ty) else { unreachable!() };
        TE { k: TEK::Field(Box::new(l.clone()), 0), ty: if n < 256 { Ty::U8 } else { Ty::U16 }, line: l.line }
    }
    fn room(&self, l: &TE) -> TE {
        let Ty::List(n, t) = self.res(&l.ty) else { unreachable!() };
        TE { k: TEK::Field(Box::new(l.clone()), 1), ty: Ty::Arr(n, t), line: l.line }
    }
    fn item(&mut self, l: TE, i: TE) -> Res<TE> {
        let Ty::List(n, t) = self.res(&l.ty) else { unreachable!() };
        if let Some(v) = self.sure(&i)
            && !(0..n as i64).contains(&v)
        {
            return err(l.line, format!("index {v} is outside the list of up to {n}"));
        }
        self.mark_addr(&l);
        let line = l.line;
        let mut first = vec![];
        let l = if l.calls() { self.place_once(l, &mut first) } else { l };
        let n = made(TEK::Cast(Box::new(self.count(&l))), Ty::U16, line);
        // Statements in front go with the index, which comes behind the address.
        let i = below(i, n, false);
        if first.is_empty() {
            return Ok(made(TEK::Index(Box::new(self.room(&l)), Box::new(i), true), (*t).clone(), line));
        }
        let p = made(TEK::Addr(Box::new(self.room(&l)), false), Ty::Ptr(Rc::new(self.room(&l).ty)), line);
        let all = made(TEK::Deref(Box::new(after(first, p))), self.room(&l).ty, line);
        Ok(made(TEK::Index(Box::new(all), Box::new(i), true), (*t).clone(), line))
    }
    /// All elements of a list, or of an array, as a slice. `a` is the place itself.
    pub(crate) fn items(&mut self, a: &TE, write: bool) -> Res<TE> {
        let line = a.line;
        if !a.lasts() {
            return err(line, "this has no place of its own yet; put it in a variable first");
        }
        self.mark_addr(a);
        let (from, len, t) = match self.res(&a.ty) {
            Ty::Arr(n, t) => (a.clone(), TE { k: TEK::Int(n as i64), ty: Ty::U16, line }, t),
            Ty::List(_, t) => (self.room(a), TE { k: TEK::Cast(Box::new(self.count(a))), ty: Ty::U16, line }, t),
            _ => unreachable!(),
        };
        let p = TE { k: TEK::Addr(Box::new(from), write), ty: Ty::Ptr(t.clone()), line };
        Ok(TE { k: TEK::Slice(Box::new(p), Box::new(len)), ty: Ty::Slice(t, write), line })
    }
    /// Where a slice of `t` is wanted: a text, or the address of an array or a list.
    fn as_slice(&mut self, e: &TE, t: &Rc<Ty>) -> Res<Option<TE>> {
        let line = e.line;
        if let TEK::Str(n) = e.k
            && self.unify(t, &Ty::U8)
        {
            let len = TE { k: TEK::Int(self.cx.strs[n].len() as i64), ty: Ty::U16, line };
            return Ok(Some(TE { k: TEK::Slice(Box::new(e.clone()), Box::new(len)), ty: Ty::Slice(t.clone(), false), line }));
        }
        let (Ty::Ptr(to) | Ty::Lent(to, _)) = self.res(&e.ty) else { return Ok(None) };
        let (Ty::Arr(_, x) | Ty::List(_, x)) = &*to else { return Ok(None) };
        if !self.unify(x, t) {
            return Ok(None);
        }
        if let TEK::Addr(a, _) = &e.k {
            return self.items(a, false).map(Some);
        }
        self.raw_at(e);
        let mut first = Vec::new();
        let read = self.leads_to_read(e);
        // Only the compiler has this one.
        let p = self.once(TE { ty: Ty::Ptr(to.clone()), ..e.clone() }, &mut first);
        if let (TEK::Local(v), true) = (&p.k, read) {
            self.to_read.push(*v)
        }
        let x = self.items(&TE { k: TEK::Deref(Box::new(p)), ty: (*to).clone(), line }, false)?;
        Ok(Some(after(first, x)))
    }
    /// A text where its length counts.
    pub(crate) fn text(&mut self, e: TE) -> Res<TE> {
        Ok(if let TEK::Str(_) = e.k { self.as_slice(&e, &Rc::new(Ty::U8))?.unwrap() } else { e })
    }
    /// A value to use more than once.
    pub(crate) fn once(&mut self, e: TE, first: &mut Vec<TS>) -> TE {
        if matches!(e.k, TEK::Int(_) | TEK::Local(_)) {
            return e;
        }
        let (ty, line) = (e.ty.clone(), e.line);
        self.fresh_var(e, ty, line, first)
    }
    /// The same, and nothing changes it later on.
    pub(crate) fn still_once(&mut self, e: TE, first: &mut Vec<TS>) -> TE {
        match e.k {
            TEK::Local(v) if self.vars[v].mutable => {
                let (ty, line) = (e.ty.clone(), e.line);
                self.fresh_var(e, ty, line, first)
            }
            _ => self.once(e, first),
        }
    }
    pub(crate) fn fresh_var(&mut self, e: TE, ty: Ty, line: u32, first: &mut Vec<TS>) -> TE {
        let v = self.declare(".t", ty.clone(), true, line);
        if matches!(self.res(&ty), Ty::Ptr(_)) && self.leads_to_read(&e) {
            self.to_read.push(v)
        }
        let me = TE { k: TEK::Local(v), ty, line };
        first.push(TS::Init(me.clone(), e));
        me
    }
    /// A place whose indexes are plain values, worked out before.
    fn steady(&mut self, mut e: TE, first: &mut Vec<TS>) -> TE {
        match e.k {
            // The slice comes before its index.
            TEK::Half(a, h) => {
                let a = match a.k {
                    TEK::Do(b, x) => {
                        first.extend(b);
                        x
                    }
                    _ => a,
                };
                e.k = TEK::Half(a, h)
            }
            TEK::Index(b, i, place) => {
                let b = Box::new(self.steady(*b, first));
                let i = match i.k {
                    TEK::Check(v, n, le) => TE { k: TEK::Check(Box::new(self.once(*v, first)), n, le), ..*i },
                    _ if i.calls() => self.once(*i, first),
                    _ => *i,
                };
                e.k = TEK::Index(b, Box::new(i), place)
            }
            TEK::Field(b, n) => e.k = TEK::Field(Box::new(self.steady(*b, first)), n),
            _ => (),
        }
        e
    }
    /// A list or other place to use more than once.
    fn place_once(&mut self, e: TE, first: &mut Vec<TS>) -> TE {
        fn fixed(e: &TE) -> bool {
            match &e.k {
                TEK::Local(_) | TEK::Global(_) => true,
                TEK::Field(a, _) => fixed(a),
                TEK::Deref(p) => matches!(p.k, TEK::Local(_)),
                _ => false,
            }
        }
        self.mark_addr(&e);
        if fixed(&e) {
            return e;
        }
        let (ty, line) = (e.ty.clone(), e.line);
        let p = TE { k: TEK::Addr(Box::new(e), false), ty: Ty::Ptr(Rc::new(ty.clone())), line };
        let p = self.once(p, first);
        TE { k: TEK::Deref(Box::new(p)), ty, line }
    }
    /// A place in a slice, a u16.
    fn end(&mut self, e: &Expr) -> Res<TE> {
        let line = e.line;
        let e = self.expr(e)?;
        self.need_int(&e)?;
        if self.res(&e.ty).wide() {
            return err(line, "a 32-bit value cannot be used here (index, range, match, pointer step); convert it, like u16(x)");
        }
        if let (&TEK::Int(v), Ty::Var(_)) = (&e.k, self.res(&e.ty)) {
            if !(0..=65535).contains(&v) {
                return err(line, format!("{v} is not a place in a slice"));
            }
            self.unlit(v, &e.ty);
            self.unify(&e.ty, &Ty::U16);
            return Ok(TE { k: TEK::Int(v), ty: Ty::U16, line });
        }
        if let Some(v) = self.sure(&e) {
            return Ok(TE { k: TEK::Int(Ty::U16.cut(v)), ty: Ty::U16, line });
        }
        Ok(if matches!(self.res(&e.ty), Ty::U16 | Ty::Usize) { e } else { TE { k: TEK::Cast(Box::new(e)), ty: Ty::U16, line } })
    }
    /// Whether this variable may have another value once those are worked out.
    fn moves_on(&self, v: V, then: &[&TE]) -> bool {
        (self.vars[v].addr_taken || self.vars[v].caught) && then.iter().any(|e| e.calls()) || then.iter().any(|e| crate::safe::uses::changed(self, e).contains(&v))
    }
    fn slice(&mut self, a: TE, lo: Option<&Expr>, hi: Option<&Expr>, line: u32) -> Res<TE> {
        let lo = lo.map(|e| self.end(e)).transpose()?;
        let hi = hi.map(|e| self.end(e)).transpose()?;
        let mut first = Vec::new();
        let te = |k, ty| TE { k, ty, line };
        // The whole: an address and, unless it is a bare pointer, a length.
        let (p, len, t) = match self.res(&a.ty) {
            Ty::Slice(t, _) => {
                // Its address and its length belong together, whatever both ends do.
                let then: Vec<&TE> = lo.iter().chain(&hi).collect();
                let a = if matches!(a.k, TEK::Local(v) if self.moves_on(v, &then)) {
                    let t = a.ty.clone();
                    self.fresh_var(a, t, line, &mut first)
                } else {
                    self.once(a, &mut first)
                };
                (te(TEK::Half(Box::new(a.clone()), true), Ty::Ptr(t.clone())), Some(te(TEK::Half(Box::new(a), false), Ty::U16)), t)
            }
            Ty::Ptr(t) if !matches!(*t, Ty::Arr(..) | Ty::List(..)) => (self.raw_into(&a, &t), (a, None, t)).1,
            Ty::Arr(..) | Ty::List(..) | Ty::Ptr(_) => {
                let a = if let Ty::Ptr(t) = self.res(&a.ty) {
                    self.raw_at(&a);
                    let p = self.once(a, &mut first);
                    te(TEK::Deref(Box::new(p)), (*t).clone())
                } else {
                    a
                };
                if !a.lasts() {
                    return err(line, "this has no place of its own yet; put it in a variable first");
                }
                let a = self.place_once(a, &mut first);
                let TE { k: TEK::Slice(p, n), ty: Ty::Slice(t, _), .. } = self.items(&a, false)? else { unreachable!() };
                (*p, Some(*n), t)
            }
            t => return err(line, format!("[ .. ] takes a part of an array, a slice, a list or what a pointer points to, found {}", self.cx.show(&t))),
        };
        let lo = match lo {
            Some(e) if matches!(e.k, TEK::Local(v) if hi.as_ref().is_some_and(|h| self.moves_on(v, &[h]))) => Some(self.fresh_var(e, Ty::U16, line, &mut first)),
            Some(e) => Some(self.once(e, &mut first)),
            None => None,
        };
        let whole = len.clone();
        let hi = match (hi, len) {
            (Some(e), Some(n)) if whole.is_some() => {
                if let (TEK::Int(x), TEK::Int(n)) = (&e.k, &n.k)
                    && x > n
                {
                    return err(line, format!("a part up to {x} is more than the {n} there are"));
                }
                below(e, n, true)
            }
            (Some(e), _) => e,
            (None, Some(n)) => n,
            (None, None) => return err(line, "a pointer does not know where its data ends; write [a..b]"),
        };
        if let (Some(&TEK::Int(x)), &TEK::Int(y)) = (lo.as_ref().map(|l| &l.k), &hi.k)
            && x > y
        {
            return err(line, format!("{x}..{y} runs backwards"));
        }
        let (lo, hi) = match lo {
            Some(l) if !matches!(l.k, TEK::Int(0)) => {
                let l = self.once(l, &mut first);
                let hi = self.once(hi, &mut first);
                let l = below(l, hi.clone(), true);
                (Some(self.once(l, &mut first)), hi)
            }
            l => (l, hi),
        };
        let (p, n) = match lo {
            None | Some(TE { k: TEK::Int(0), .. }) => (p, hi),
            Some(l) => {
                let n = match (&hi.k, &l.k) {
                    (TEK::Int(y), TEK::Int(x)) => te(TEK::Int(y - x), Ty::U16),
                    _ => te(TEK::Bin(BinOp::Sub, Box::new(hi), Box::new(l.clone())), Ty::U16),
                };
                (te(TEK::Bin(BinOp::Add, Box::new(p), Box::new(l)), Ty::Ptr(t.clone())), n)
            }
        };
        Ok(after(first, te(TEK::Slice(Box::new(p), Box::new(n)), Ty::Slice(t, false))))
    }
    /// push, pop and clear of a list.
    fn method(&mut self, r: &Expr, n: &str, args: &[Expr], line: u32) -> Res<Option<TE>> {
        if crate::chain::STEPS.contains(&n) || crate::chain::ENDS.contains(&n) {
            return self.chain_value(r, n, args, line);
        }
        if !matches!(n, "push" | "pop" | "clear") {
            return Ok(None);
        }
        let mut l = self.expr(r)?;
        l = self.there(l);
        if let Ty::Ptr(t) = self.res(&l.ty) {
            l = self.behind(l, &t, line)
        }
        let Ty::List(room, t) = self.res(&l.ty) else { return Ok(None) };
        if args.len() != (n == "push") as usize {
            return err(line, format!("{n} takes {}", if n == "push" { "one value" } else { "nothing" }));
        }
        if !l.lasts() {
            return err(line, "this list has no place of its own; put it in a variable first");
        }
        self.writable(&l)?;
        let te = |k, ty| TE { k, ty, line };
        let mut b = Vec::new();
        let l = self.place_once(l, &mut b);
        let (count, all) = (self.count(&l), self.room(&l));
        let small = |v| te(TEK::Int(v), count.ty.clone());
        let step = |op| te(TEK::Bin(op, Box::new(count.clone()), Box::new(small(1))), count.ty.clone());
        let next = te(TEK::Index(Box::new(all), Box::new(count.clone()), true), (*t).clone());
        let has = |v| te(TEK::Bin(BinOp::Ne, Box::new(count.clone()), Box::new(small(v))), Ty::Bool);
        Ok(Some(match n {
            "clear" => {
                b.push(TS::Set(count.clone(), small(0)));
                te(TEK::Do(b, Box::new(te(TEK::Int(0), Ty::U8))), Ty::Void)
            }
            "push" => {
                let x = self.wanted(&args[0], &t)?;
                let x = self.fit(x, &t)?;
                let x = if self.cx.solo(&self.res(&t)) {
                    // It is given away in any case.
                    let v = self.declare(".m", (*t).clone(), true, line);
                    let me = te(TEK::Local(v), (*t).clone());
                    b.push(TS::Init(me.clone(), x));
                    me
                } else if x.calls() {
                    self.once(x, &mut b)
                } else {
                    x
                };
                let ok = self.fresh_var(te(TEK::Int(0), Ty::Bool), Ty::Bool, line, &mut b);
                b.push(TS::If(has(room as i64), vec![TS::Set(next, x), TS::Set(count.clone(), step(BinOp::Add)), TS::Set(ok.clone(), te(TEK::Int(1), Ty::Bool))], vec![]));
                te(TEK::Do(b, Box::new(ok)), Ty::Bool)
            }
            _ => {
                let Some(&id) = self.cx.enum_ids.get("Option") else { unreachable!() };
                let ty = Ty::Enum(id, Rc::new(vec![(*t).clone()]));
                let (none, some) = (self.cx.variant(id, "None", line)?, self.cx.variant(id, "Some", line)?);
                let r = self.fresh_var(te(TEK::Make(Some(none), vec![]), ty.clone()), ty.clone(), line, &mut b);
                let mut then = vec![TS::Set(count.clone(), step(BinOp::Sub))];
                // It is nobody else's from now on.
                let x = if self.cx.solo(&self.res(&t)) { self.fresh_var(next, (*t).clone(), line, &mut then) } else { next };
                then.push(TS::Set(r.clone(), te(TEK::Make(Some(some), vec![x]), ty.clone())));
                b.push(TS::If(has(0), then, vec![]));
                te(TEK::Do(b, Box::new(r)), ty)
            }
        }))
    }
    /// `for x in it`: call the 'next' of its file until it gives None.
    #[allow(clippy::too_many_arguments)]
    fn iterate(&mut self, id: usize, var: &str, by_ref: Lend, arr: &Expr, place: bool, body: &[Stmt], line: u32, out: &mut Vec<TS>) -> Res<()> {
        let name = self.cx.structs[id].name.clone();
        let own = Ty::Struct(id, Rc::default());
        let Some(f) = self.next_of(id) else {
            return err(line, format!("'for' over a {name} needs to know what gives the next one: struct {name} {{ ... }} next step"));
        };
        let next = self.cx.fn_ids.iter().find(|n| *n.1 == f).unwrap().0.clone();
        if by_ref != Lend::No {
            return err(line, format!("write 'for {var} in it'; a {name} gives its values one by one"));
        }
        if let Ty::Enum(_, args) = &self.cx.sigs[self.cx.fn_ids[&next]].ret
            && self.cx.own(&args[0])
        {
            return err(line, format!("its values have owners; write 'while let Some({var}) = {next}(&mut it)'"));
        }
        if !place && self.cx.own(&own) {
            return err(line, "this has an owner; put it in a variable first");
        }
        let ex = |k| Expr { k, line };
        let st = |k| Stmt { k, line, on: None };
        self.scope.push(vec![]);
        let it = if place {
            arr.clone()
        } else {
            self.stmt(&st(SK::Var { name: ".it".into(), mutable: true, ty: None, init: Some(arr.clone()) }), out)?;
            ex(EK::Name(".it".into()))
        };
        let call = ex(EK::Call(format!("{NEXT}{next}"), vec![ex(EK::AddrMut(Box::new(it)))]));
        let some = ex(EK::Call("Some".into(), vec![ex(EK::Name(var.into()))]));
        let none = ex(EK::Name("None".into()));
        self.stmt(&st(SK::Loop(vec![st(SK::Match(call, vec![(vec![some], body.to_vec()), (vec![none], vec![st(SK::Break(None))])], None))])), out)?;
        self.end_scope(out);
        Ok(())
    }
    /// print and format: a call for each text and each value.
    fn print(&mut self, buf: Option<&Expr>, parts: &[(Expr, Option<i64>)], line: u32) -> Res<TE> {
        let te = |k, ty| TE { k, ty, line };
        let mut b = Vec::new();
        let to = match buf {
            None => vec![],
            Some(e) => {
                let bytes = Ty::Slice(Rc::new(Ty::U8), true);
                let e = self.expr(e)?;
                let e = self.fit(e, &bytes)?;
                vec![self.fresh_var(e, bytes, line, &mut b), self.fresh_var(te(TEK::Int(0), Ty::Usize), Ty::Usize, line, &mut b)]
            }
        };
        for (x, how) in parts {
            let line = x.line;
            let x = self.expr(x)?;
            let x = self.there(x);
            if let Ty::Ptr(_) = self.res(&x.ty) {
                self.cx.raw(line, "the text that a pointer leads to")
            }
            let x = TE { k: TEK::Show(Box::new(x), *how, to.clone()), ty: if to.is_empty() { Ty::Void } else { Ty::Usize }, line };
            b.push(match to.get(1) {
                Some(at) => TS::Set(at.clone(), x),
                None => TS::Expr(x),
            })
        }
        if to.is_empty() {
            return Ok(te(TEK::Do(b, Box::new(te(TEK::Int(0), Ty::U8))), Ty::Void));
        }
        let end = self.cx.named("fmt.end", line)?;
        let r = self.cx.sigs[end].ret.clone();
        Ok(te(TEK::Do(b, Box::new(te(TEK::Call(end, to), r.clone()))), r))
    }
    /// The call that writes a value, now that its type is known.
    fn shown(&self, x: &TE, how: Option<i64>, to: &[TE]) -> Res<TE> {
        let line = x.line;
        let ty = self.res(&x.ty);
        let call = |n: &str, args: Vec<TE>| -> Res<TE> {
            let f = self.cx.named(n, line)?;
            Ok(TE { k: TEK::Call(f, args), ty: self.cx.sigs[f].ret.clone(), line })
        };
        let word = |v: i64| TE { k: TEK::Int(v), ty: Ty::U16, line };
        let bytes = matches!(&ty, Ty::Slice(t, _) if self.res(t) == Ty::U8);
        let text = matches!(&ty, Ty::Ptr(t) if self.res(t) == Ty::U8);
        let h = how.unwrap_or(0);
        let (mark, wide) = (h >> 8, h & 255);
        let int = self.is_int(&ty);
        if !int && (mark & !2) != 0 {
            return err(line, format!("x and c are for integers, found {}", self.cx.show(&ty)));
        }
        if let TEK::Str(n) = x.k {
            let s = TE { k: TEK::Slice(Box::new(x.clone()), Box::new(word(self.cx.strs[n].len() as i64))), ty: Ty::Slice(Rc::new(Ty::U8), false), line };
            return self.shown(&s, how, to);
        }
        let fill = |s: TE| if wide == 0 { Ok(s) } else { call("fmt.fill", vec![s, word(wide)]) };
        let s = if int {
            let long = ty.wide();
            let short = |x: &TE, t: Ty| if self.res(&x.ty) == t { x.clone() } else { TE { k: TEK::Cast(Box::new(x.clone())), ty: t, line } };
            if mark & 8 != 0 {
                let c = short(x, Ty::U8);
                if to.is_empty() && wide == 0 {
                    return call("con.putc", vec![c]);
                }
                call("fmt.one", vec![c, word(wide)])?
            } else if to.is_empty() && h == 0 && !long && !ty.signed() {
                return call("con.putn", vec![short(x, Ty::U16)]);
            } else {
                let h = word(h | if ty.signed() && mark & 1 == 0 { 4 << 8 } else { 0 });
                if long {
                    call("fmt.long", vec![short(x, Ty::U32), h])?
                } else {
                    // In hex a negative byte has two digits.
                    let x = if ty == Ty::I8 && mark & 1 != 0 { short(x, Ty::U8) } else { x.clone() };
                    call("fmt.digits", vec![short(&x, Ty::U16), h])?
                }
            }
        } else if ty == Ty::Bool {
            fill(call("fmt.yes", vec![x.clone()])?)?
        } else if bytes {
            fill(x.clone())?
        } else if text {
            fill(call("str.from", vec![x.clone()])?)?
        } else {
            return err(line, format!("a {} cannot be written in a text; integers, bool and texts can", self.cx.show(&ty)));
        };
        if to.is_empty() { call("con.write", vec![s]) } else { call("fmt.add", vec![to[0].clone(), to[1].clone(), s]) }
    }
    /// Functions that need no 'use'. A function of the program with the same name comes first.
    fn builtin(&mut self, n: &str, args: &[Expr], line: u32) -> Res<Option<TE>> {
        let te = |k, ty| TE { k, ty, line };
        let mut b = Vec::new();
        Ok(Some(match (n, args) {
            ("min" | "max", [x, y]) => {
                let (x, y) = (self.expr(x)?, self.expr(y)?);
                self.need_int(&x)?;
                self.need_int(&y)?;
                let y = self.fit(y, &x.ty)?;
                if let (&TEK::Int(p), &TEK::Int(q)) = (&x.k, &y.k) {
                    let (r, other) = if (p < q) == (n == "min") { (x, q) } else { (y, p) };
                    let other = if let TEK::Int(v) = r.k && v == other { if v == p { q } else { p } } else { other };
                    if matches!(self.res(&r.ty), Ty::Var(_)) { self.unlit(other, &r.ty) }
                    return Ok(Some(r));
                }
                let (t, op) = (x.ty.clone(), if n == "min" { BinOp::Lt } else { BinOp::Gt });
                let r = self.fresh_var(x, t.clone(), line, &mut b);
                let y = if y.calls() || !matches!(y.k, TEK::Int(_) | TEK::Local(_)) { self.fresh_var(y, t.clone(), line, &mut b) } else { y };
                b.push(TS::If(te(TEK::Bin(op, Box::new(y.clone()), Box::new(r.clone())), Ty::Bool), vec![TS::Set(r.clone(), y)], vec![]));
                te(TEK::Do(b, Box::new(r)), t)
            }
            ("abs", [x]) => {
                let x = self.expr(x)?;
                self.need_int(&x)?;
                let t = x.ty.clone();
                if let TEK::Int(v) = x.k {
                    if matches!(self.res(&t), Ty::Var(_)) {
                        self.unlit(v, &t);
                        self.lits.push((v.abs(), t.clone(), line))
                    }
                    return Ok(Some(te(TEK::Int(self.res(&t).cut(v.abs())), t)));
                }
                let r = self.fresh_var(x, t.clone(), line, &mut b);
                let c = te(TEK::Bin(BinOp::Lt, Box::new(r.clone()), Box::new(te(TEK::Int(0), t.clone()))), Ty::Bool);
                b.push(TS::If(c, vec![TS::Set(r.clone(), te(TEK::Un(UnOp::Neg, Box::new(r.clone())), t.clone()))], vec![]));
                te(TEK::Do(b, Box::new(r)), t)
            }
            ("panic", [x]) => {
                let x = self.expr(x)?;
                // The 0 behind it ends it.
                let TEK::Slice(x, _) = x.k else { return err(line, "panic takes a text in quotes") };
                if !matches!(x.k, TEK::Str(_)) {
                    return err(line, "panic takes a text in quotes");
                }
                te(TEK::Panic(x), Ty::Void)
            }
            ("assert", [c]) => {
                let c = self.cond(c)?;
                let file = self.cx.file.rsplit('/').next().unwrap();
                let s = self.expr(&Expr { k: EK::Str(format!("{file}:{line}").into_bytes()), line })?;
                let TEK::Slice(s, _) = s.k else { unreachable!() };
                b.push(TS::If(te(TEK::Un(UnOp::LNot, Box::new(c)), Ty::Bool), vec![TS::Expr(te(TEK::Panic(s), Ty::Void))], vec![]));
                te(TEK::Do(b, Box::new(te(TEK::Int(0), Ty::U8))), Ty::Void)
            }
            ("min" | "max", _) => return err(line, format!("{n} takes two integers")),
            ("abs", _) => return err(line, "abs takes one integer"),
            ("panic", _) => return err(line, "panic takes a text, like panic(\"out of memory\")"),
            ("assert", _) => return err(line, "assert takes one condition"),
            _ => return Ok(None),
        }))
    }
    fn call_value(&mut self, f: TE, args: &[Expr], line: u32) -> Res<TE> {
        let (Ty::Fn(sig) | Ty::Clo(sig)) = self.res(&f.ty) else {
            return err(line, format!("only functions can be called, this is {}", self.cx.show(&self.res(&f.ty))));
        };
        let v = self.arguments("this function", args, &sig, line)?;
        Ok(TE { k: TEK::CallP(Box::new(f), v), ty: sig.ret.clone(), line })
    }
    /// An argument for a parameter of type &fn(...).
    fn lend_fn(&mut self, n: &str, a: &Expr, f: &Rc<FnTy>) -> Res<TE> {
        let line = a.line;
        let ty = Ty::Clo(f.clone());
        let x = match &a.k {
            EK::Closure(..) => return Ok(TE { k: TEK::Closure(self.closure(a, f, true)?), ty, line }),
            EK::Addr(x) => x,
            _ => return err(line, format!("'{n}' takes a function here; write &name or |x| ...")),
        };
        if let EK::Name(x) = &x.k
            && let Some(v) = self.lookup(x)
            && let Ty::Clo(g) = self.vars[v].ty.clone()
        {
            if g != *f {
                return err(line, format!("expected {}, found {}", self.cx.show(&ty), self.cx.show(&Ty::Clo(g))));
            }
            self.find(x, line);
            return Ok(TE { k: TEK::Local(v), ty, line });
        }
        let x = self.expr(x)?;
        let x = self.fit(x, &Ty::Fn(f.clone()))?;
        Ok(TE { k: TEK::Plain(Box::new(x)), ty, line })
    }
    /// An expression where the type is known, so it may be a closure without outer variables.
    fn wanted(&mut self, e: &Expr, want: &Ty) -> Res<TE> {
        if let EK::Closure(..) = e.k
            && let Ty::Fn(f) = self.res(want)
        {
            let n = self.closure(e, &f, false)?;
            if let Some((v, l)) = &self.clos[n].names {
                return err(*l, format!("this closure uses '{}', so it can only be lent to a parameter of type &{}", self.vars[*v].name, self.cx.show(&Ty::Fn(f))));
            }
            return Ok(TE { k: TEK::Closure(n), ty: Ty::Fn(f), line: e.line });
        }
        if let EK::List(v) = &e.k
            && v.is_empty()
            && let t @ Ty::List(..) = self.res(want)
        {
            return Ok(TE { k: TEK::Empty, ty: t, line: e.line });
        }
        if let EK::Stmt(s) = &e.k {
            return self.value(s, want.clone());
        }
        if let EK::Unsafe(e) = &e.k {
            return self.open(e.line, |c| c.wanted(e, want));
        }
        self.expr(e)
    }
    /// `lent`: to a parameter of type &fn(...).
    fn closure(&mut self, e: &Expr, f: &Rc<FnTy>, lent: bool) -> Res<usize> {
        let EK::Closure(names, body, short) = &e.k else { unreachable!() };
        if names.len() != f.params.len() {
            return err(e.line, format!("{} takes {} values, this closure names {}", self.cx.show(&Ty::Fn(f.clone())), f.params.len(), names.len()));
        }
        let n = self.clos.len();
        let (parent, loops, ret) = (std::mem::replace(&mut self.level, n + 1), std::mem::take(&mut self.loops), std::mem::replace(&mut self.ret, f.ret.clone()));
        let (goal, chained) = (self.goal.take(), std::mem::take(&mut self.chained));
        // One that is only lent runs while the block does. Another one may be called at any time.
        let held = self.held.take().filter(|_| lent);
        self.scope.push(vec![]);
        let env = self.declare(".env", Ty::Ptr(Rc::new(Ty::U8)), false, e.line);
        self.vars[env].param = true;
        self.clos.push(Clo { parent, params: vec![], body: vec![], ty: f.clone(), env, caught: vec![], names: None });
        for (x, t) in names.iter().zip(&f.params) {
            let change = matches!(x, ast::Pat::Mut(_));
            let (ast::Pat::Name(x) | ast::Pat::Mut(x)) = x else { return err(e.line, "names for the parts of a value belong in a chain; take it apart with let") };
            let v = self.declare(x, t.clone(), change, e.line);
            self.vars[v].lent = if matches!(t, Ty::Clo(_)) { Lend::No } else { t.lent() };
            self.vars[v].param = true;
            self.clos[n].params.push(v)
        }
        let start = held.map(|_| self.off(e.line));
        let b = if *short && f.ret != Ty::Void {
            let SK::Expr(x) = &body[0].k else { unreachable!() };
            self.block(&[Stmt { k: SK::Return(Some(x.clone())), line: e.line, on: None }])?
        } else {
            self.arm(body, &Some(f.ret.clone()).filter(|t| *t != Ty::Void))?
        };
        if f.ret != Ty::Void && !returns(&b) {
            return err(e.line, format!("this closure can end without returning a {}", self.cx.show(&f.ret)));
        }
        self.clos[n].body = start.into_iter().chain(b).collect();
        self.held = held;
        self.scope.pop();
        (self.level, self.loops, self.ret, self.goal, self.chained) = (parent, loops, ret, goal, chained);
        Ok(n)
    }
    /// A variable by name. One of an enclosing function is caught by the closures in between.
    fn find(&mut self, n: &str, line: u32) -> Option<V> {
        let v = self.lookup(n)?;
        let home = self.vars[v].level;
        let mut l = self.level;
        while l != home {
            self.vars[v].caught = true;
            self.clos[l - 1].caught.push((v, line));
            self.clos[l - 1].names.get_or_insert((v, line));
            l = self.clos[l - 1].parent;
            if l != home {
                let e = self.clos[l - 1].env;
                self.vars[e].caught = true
            }
        }
        Some(v)
    }
    fn enum_name(&self, e: &Expr) -> Option<usize> {
        match &e.k {
            EK::Name(n) if self.lookup(n).is_none() => self.cx.enum_ids.get(n).copied(),
            _ => None,
        }
    }
    /// Whether what gives the memory can change nothing about this value.
    fn still(&self, e: &TE) -> bool {
        match &e.k {
            TEK::Int(_) | TEK::Str(_) => true,
            TEK::Local(v) => !self.vars[*v].addr_taken,
            TEK::Addr(a, _) => matches!(a.k, TEK::Local(_) | TEK::Global(_)),
            TEK::Make(_, a) => a.iter().all(|a| self.still(a)),
            _ => false,
        }
    }
    /// new Variant(values): the values, then the memory, then the ref.
    fn new_node(&mut self, a: &Expr, line: u32) -> Res<TE> {
        if !matches!(a.k, EK::Name(_) | EK::Call(..) | EK::Variant(..) | EK::Field(..)) {
            return err(line, "behind new stands a variant or a struct with its values");
        }
        self.making = true;
        let x = self.expr(a);
        self.making = false;
        let x = x?;
        let (k, args, ty) = match x {
            TE { k: TEK::Make(k, args), ty, .. } if self.cx.node(&ty) => (k, args, ty),
            x => return err(line, format!("new makes what is defined with new; {} is a plain value", self.cx.show(&self.res(&x.ty)))),
        };
        let room = match &ty {
            Ty::Enum(i, _) => self.cx.enums[*i].room,
            Ty::Struct(i, _) => self.cx.structs[*i].room,
            _ => unreachable!(),
        }.unwrap();
        let mut b = vec![];
        let calls = args.iter().any(|a| a.calls());
        let args = args.into_iter().map(|a| if !matches!(a.k, TEK::Int(_)) && (calls || !self.still(&a)) { let t = a.ty.clone(); self.fresh_var(a, t, line, &mut b) } else { a }).collect();
        let size = made(TEK::Int(self.cx.node_size(&ty, k, line)? as i64), Ty::Usize, line);
        let to = Ty::Ref(Rc::new(ty.clone()));
        let lent = |g: usize| {
            let t = self.cx.globals[g].1.clone();
            made(TEK::Addr(Box::new(made(TEK::Global(g), t.clone(), line)), true), Ty::Lent(Rc::new(t), true), line)
        };
        let (room, size) = match room {
            Giver::Fn(f) => (f, vec![size]),
            Giver::Arena(g) if self.cx.marks() => {
                let name = if let Ty::Enum(i, _) = ty { &self.cx.enums[i].name } else if let Ty::Struct(i, _) = ty { &self.cx.structs[i].name } else { unreachable!() };
                (self.cx.named("arena.take_of", line)?, vec![lent(g), lent(self.cx.global_ids[&kind_of(name, k.unwrap_or(0))]), size])
            }
            Giver::Arena(g) => (self.cx.named("arena.take", line)?, vec![lent(g), size]),
        };
        let p = made(TEK::Cast(Box::new(made(TEK::Call(room, size), Ty::Ptr(Rc::new(Ty::U8)), line))), to.clone(), line);
        let p = self.fresh_var(p, to.clone(), line, &mut b);
        b.push(TS::Init(made(TEK::Deref(Box::new(p.clone())), ty.clone(), line), made(TEK::Make(k, args), ty, line)));
        Ok(made(TEK::Do(b, Box::new(p)), to, line))
    }
    /// Whether a value of this type can be made here.
    fn may_make(&mut self, t: &Ty, line: u32) -> Res<()> {
        if self.cx.node(t) && !std::mem::take(&mut self.making) {
            return err(line, format!("a {} is made with new in front", self.cx.show(t)));
        }
        self.making = false;
        Ok(())
    }
    fn build(&mut self, id: usize, n: &str, args: &[Expr], line: u32) -> Res<TE> {
        self.may_make(&Ty::Enum(id, Rc::default()), line)?;
        let t = self.cx.variant(id, n, line)?;
        let targs: Vec<Ty> = (0..self.cx.enums[id].params.len()).map(|_| self.fresh(Slot::Any)).collect();
        let f = self.cx.enums[id].variants[t].1.clone();
        if f.len() != args.len() {
            return err(line, format!("'{n}' carries {} values, not {}", f.len(), args.len()));
        }
        let v = self.values(args, &f, &targs)?;
        Ok(TE { k: TEK::Make(Some(t), v), ty: Ty::Enum(id, Rc::new(targs)), line })
    }
    fn make_struct(&mut self, id: usize, args: &[Expr], line: u32) -> Res<TE> {
        self.cx.inside(id, line, "make one")?;
        self.may_make(&Ty::Struct(id, Rc::default()), line)?;
        let targs: Vec<Ty> = (0..self.cx.structs[id].params.len()).map(|_| self.fresh(Slot::Any)).collect();
        let f: Vec<Ty> = self.cx.structs[id].fields.iter().map(|f| f.1.clone()).collect();
        // An Error may have a number behind its text.
        let short = Some(id) == self.cx.error() && args.len() == 1;
        if f.len() != args.len() + short as usize {
            return err(line, format!("{} has {} fields, not {}", self.cx.structs[id].name, f.len(), args.len()));
        }
        let mut v = self.values(args, &f, &targs)?;
        if short {
            v.push(self.number(None, line))
        }
        Ok(TE { k: TEK::Make(None, v), ty: Ty::Struct(id, Rc::new(targs)), line })
    }
    fn values(&mut self, args: &[Expr], f: &[Ty], targs: &[Ty]) -> Res<Vec<TE>> {
        let mut v = Vec::new();
        for (a, want) in args.iter().zip(f) {
            let want = subst(want, targs);
            let a = self.wanted(a, &want)?;
            v.push(self.fit(a, &want)?)
        }
        Ok(v)
    }
    /// This literal became part of another constant, which must fit in its place.
    /// What it is, if there is nothing in it but numbers.
    fn sure(&self, e: &TE) -> Option<i64> {
        let t = self.res(&e.ty);
        Some(t.cut(match &e.k {
            TEK::Int(v) => *v,
            TEK::Un(UnOp::Neg, a) => -self.sure(a)?,
            TEK::Un(UnOp::Not, a) => !self.sure(a)?,
            TEK::Cast(a) if t.int() => self.sure(a)?,
            _ => return None,
        }))
    }
    fn unlit(&mut self, v: i64, ty: &Ty) {
        let t = self.res(ty);
        if let Some(n) = self.lits.iter().rposition(|l| l.0 == v && self.res(&l.1) == t) {
            self.lits.remove(n);
        }
    }
    /// Constants of an undecided type are worked out exactly, within what 32 bits hold.
    /// The result counts as a literal: it must fit the type in the end, and makes that
    /// type large enough. With a type, what is too much is cut off, as when it runs.
    fn fold(&mut self, op: BinOp, x: i64, y: i64, ty: Ty, line: u32) -> Res<TE> {
        let mut v = worked(op, x, y);
        if !matches!(self.res(&ty), Ty::Var(_)) {
            if op == BinOp::Mul {
                // The low bits are right, however large it gets.
                v = x.wrapping_mul(y)
            }
            return Ok(TE { k: TEK::Int(self.res(&ty).cut(v)), ty, line });
        }
        if !(i32::MIN as i64..=u32::MAX as i64).contains(&v) {
            return err(line, format!("constant {v} does not fit in 32 bits"));
        }
        self.unlit(y, &ty);
        self.unlit(x, &ty);
        self.lits.push((v, ty.clone(), line));
        Ok(TE { k: TEK::Int(v), ty, line })
    }
    pub(crate) fn bin(&mut self, op: BinOp, a: TE, b: TE, line: u32) -> Res<TE> {
        use BinOp::*;
        let mk = |a: TE, b: TE, ty| Ok(TE { k: TEK::Bin(op, Box::new(a), Box::new(b)), ty, line });
        match op {
            LAnd | LOr => {
                for x in [&a, &b] {
                    if !self.unify(&x.ty, &Ty::Bool) {
                        return err(x.line, "&& and || work on bool; use & and | for bits");
                    }
                }
                mk(a, b, Ty::Bool)
            }
            Shl | Shr => {
                self.need_int(&a)?;
                let t = a.ty.clone();
                if !matches!(b.k, TEK::Int(_))
                    && let Some(y) = self.sure(&b)
                    && !(0..32).contains(&Ty::U8.cut(y))
                {
                    return err(line, format!("a shift by {} leaves nothing", Ty::U8.cut(y)));
                }
                if let TEK::Int(y) = b.k {
                    if !(0..32).contains(&y) {
                        return err(line, format!("a shift by {y} leaves nothing"));
                    }
                }
                let far = self.unify(&b.ty, &Ty::U8);
                if far && let (TEK::Int(x), TEK::Int(y)) = (&a.k, &b.k) {
                    return self.fold(op, *x, *y, t, line);
                }
                if !far {
                    return err(line, format!("how far to shift is a u8, not {}; convert it, like u8(n)", self.cx.show(&self.res(&b.ty))));
                }
                mk(a, b, t)
            }
            _ => {
                let ta = self.res(&a.ty);
                if matches!(op, Add | Sub) && matches!(ta, Ty::Ptr(_)) {
                    self.need_int(&b)?;
                    return mk(a, b, ta);
                }
                if matches!(op, Div | Rem) && matches!(b.k, TEK::Int(0)) {
                    return err(line, "division by zero");
                }
                let cmp = matches!(op, Eq | Ne | Lt | Le | Gt | Ge);
                if !cmp {
                    self.need_int(&a)?;
                    self.need_int(&b)?;
                } else if let Ty::Slice(..) = ta {
                    return err(line, "slices are not compared with ==; 'use str' and str.eq(a, b) looks at the bytes");
                } else if self.agg(&ta) && !ta.wide() || matches!(ta, Ty::Struct(..)) || ta == Ty::Void || matches!(ta, Ty::Enum(..)) && self.cx.w(&ta) != 1 && self.cx.niche(&ta).is_none() {
                    return err(line, format!("{} cannot be compared; use match or compare the parts", self.cx.show(&ta)));
                }
                if cmp && let Ty::Lent(..) = ta {
                    return err(line, format!("a {} says where a value is; compare the values with .*, or the addresses with as", self.cx.show(&ta)));
                }
                if cmp && matches!(ta, Ty::Bool | Ty::Enum(..) | Ty::Fn(_) | Ty::Ref(_)) && !matches!(op, Eq | Ne) {
                    return err(line, "bool, enums, refs and functions have no order");
                }
                if !self.unify(&a.ty, &b.ty) {
                    let (x, y) = (self.res(&a.ty), self.res(&b.ty));
                    let wide = if self.cx.size(&x, line).unwrap_or(0) < self.cx.size(&y, line).unwrap_or(0) { &y } else { &x };
                    let hint = if x.int() && y.int() { format!("; convert one, like {}(x)", self.cx.show(wide)) } else { String::new() };
                    return err(line, format!("the two sides differ: {} and {}{hint}", self.cx.show(&x), self.cx.show(&y)));
                }
                let t = if cmp { Ty::Bool } else { a.ty.clone() };
                if !cmp && let (TEK::Int(x), TEK::Int(y)) = (&a.k, &b.k) {
                    return self.fold(op, *x, *y, t, line);
                }
                mk(a, b, t)
            }
        }
    }
    // ---- lowering ----
    fn low_block(&mut self, b: &[TS]) -> Res<Vec<S>> {
        let outer = std::mem::take(&mut self.pre);
        for s in b {
            self.low(s)?
        }
        Ok(std::mem::replace(&mut self.pre, outer))
    }
    /// The values `ys` came after `xs`, with statements from `mark` on: what of `xs` they could
    /// change goes into variables before them, so that everything is looked at from left to right.
    /// In what remains, calls are made first and memory is read then.
    fn hold(&mut self, mark: usize, xs: &mut [Ex], ys: &[&Ex]) {
        let more = self.pre.len() > mark;
        let mut set = Vec::new();
        let mut changes = ys.iter().any(|y| y.has_call());
        for s in &self.pre[mark..] {
            changes |= self.changes(s, &mut set)
        }
        let late = |x: &Ex| changes && self.reads(x) || !set.is_empty() && x.any(&mut |e| matches!(e.k, K::Local(v) if set.contains(&v)));
        let last = xs.iter().rposition(|x| more && x.has_call() || late(x));
        let Some(last) = last else { return };
        let which = xs[..=last].iter().map(|x| x.has_call() || late(x)).collect::<Vec<_>>();
        let mut at = mark;
        for (x, _) in xs.iter_mut().zip(which).filter(|x| x.1) {
            let t = self.temp(x.w, false);
            let old = std::mem::replace(x, Ex::local(x.w, t));
            self.pre.insert(at, S::Set(t, old));
            at += 1
        }
    }
    /// Reads memory that a call or a statement could change.
    fn reads(&self, x: &Ex) -> bool {
        // A constant.
        fn fixed(cx: &Cx, a: &Ex) -> bool {
            match &a.k {
                K::Addr(Base::Str(_), _) => true,
                K::Addr(Base::Global(g), _) => !cx.globals[*g].2,
                K::Elem { base, .. } => fixed(cx, base),
                K::Bin(Op::Add, a, _) => fixed(cx, a),
                _ => false,
            }
        }
        x.any(&mut |e| matches!(&e.k, K::Load(a) if !fixed(self.cx, a) && !self.own_temp(a)))
    }
    /// In memory that the compiler took for a value on its way.
    fn own_temp(&self, a: &Ex) -> bool {
        matches!(root(a), Some(v) if v >= self.vars.len() && Some(v) != self.block_var)
    }
    /// Whether a statement can change memory that has a name; the variables it sets are added.
    fn changes(&self, s: &S, set: &mut Vec<V>) -> bool {
        let call = |e: &Ex| e.has_call();
        let all = |b: &[S], set: &mut Vec<V>| b.iter().fold(false, |c, s| self.changes(s, set) || c);
        match s {
            S::Set(v, e) => {
                set.push(*v);
                call(e)
            }
            S::Store(a, e) => {
                !self.own_temp(a) || call(a) || call(e)
            }
            S::Expr(e) => call(e),
            S::If(c, a, b) => all(a, set) | all(b, set) | call(c),
            S::Loop(l) => all(&l.body, set) | all(&l.step, set) | l.top.iter().chain(&l.bot).any(call),
            S::Switch(e, a, o, _) => a.iter().fold(false, |c, a| all(&a.1, set) || c) | all(o, set) | call(e),
            S::Break | S::Continue => false,
            S::Ret(_) | S::RetE(..) => false,
            S::CallE(_, a, x, y) => {
                set.extend([*x, *y]);
                // A routine of the runtime changes nothing.
                a.iter().any(call) || !matches!(a.last(), Some(Ex { k: K::Addr(Base::Help(_), _), .. }))
            }
            S::Wide(_, x, y, a) => {
                set.extend([*x, *y]);
                a.iter().any(call)
            }
        }
    }
    /// Values of several expressions, their calls from left to right.
    fn vals(&mut self, es: &[&TE]) -> Res<Vec<Ex>> {
        let mut v = Vec::new();
        for e in es {
            let mark = self.pre.len();
            let x = self.val(e)?;
            self.hold(mark, &mut v, &[&x]);
            v.push(x)
        }
        Ok(v)
    }
    fn temp(&mut self, w: u8, ptr: bool) -> V {
        self.ivars.push(ir::Var {
            name: format!("t{}", self.ivars.len()), w, ptr, agg: 0, addr_taken: false, range: None, ty: String::new(),
        });
        self.ivars.len() - 1
    }
    fn low(&mut self, s: &TS) -> Res<()> {
        match s {
            TS::Init(l, e) | TS::Set(l, e) if self.agg(&e.ty) => {
                let new = matches!(s, TS::Init(..));
                let mark = self.pre.len();
                let mut at = self.place(l)?;
                if let Place::Mem(a) = &mut at
                    && (a.has_call() || (a.has_load() || self.pre.len() > mark) && e.calls() || self.pre.len() > mark && l.acts())
                {
                    // The value first, then the place, each once.
                    let place = self.pre.split_off(mark);
                    let v = self.temp_agg(&e.ty, e.line)?;
                    self.into(v.clone(), e, true)?;
                    self.pre.extend(place);
                    let p = self.temp(2, true);
                    self.pre.push(S::Set(p, a.clone()));
                    return self.copy(Place::Mem(Ex::local(2, p)), v, &self.res(&e.ty), e.line);
                }
                self.pin(&mut at);
                self.into(at, e, new)?
            }
            TS::Set(l, e) | TS::Init(l, e) => {
                let v = self.val(e)?;
                if let (TEK::Local(x), K::Int(n), TS::Init(..)) = (&l.k, &v.k, s)
                    && matches!(self.res(&l.ty), Ty::Ptr(_))
                {
                    let x = &mut self.vars[*x];
                    if !x.mutable && !x.addr_taken && x.name.starts_with(char::is_alphabetic) {
                        x.number = Some(*n as u16)
                    }
                }
                if let TEK::Local(x) = l.k
                    && self.loose_var(x)
                {
                    self.pre.push(S::Set(x, v))
                } else {
                    let (mark, mut v) = (self.pre.len(), [v]);
                    let a = self.addr(l)?;
                    self.hold(mark, &mut v, &[&a]);
                    let [v] = v;
                    self.pre.push(S::Store(a, v))
                }
            }
            // The value first, then the place and what it holds.
            TS::Update(l, e) if matches!(&e.k, TEK::Bin(_, _, r) if l.calls() && r.calls() || l.acts() && !matches!(r.k, TEK::Int(_) | TEK::Is(..))) => {
                let TEK::Bin(op, a, r) = &e.k else { unreachable!() };
                let v = if self.res(&r.ty).wide() {
                    let (h, l) = self.wide(r)?;
                    (self.simple(l), self.simple(h))
                } else {
                    let x = self.val(r)?;
                    let t = self.temp(x.w, false);
                    self.pre.push(S::Set(t, x.clone()));
                    (Ex::local(x.w, t), Ex::int(2, 0))
                };
                let r = Box::new(TE { k: TEK::Is(v.0, v.1), ..(**r).clone() });
                self.low(&TS::Update(l.clone(), TE { k: TEK::Bin(*op, a.clone(), r), ..e.clone() }))?
            }
            TS::Update(l, e) if self.res(&l.ty).wide() => {
                let TEK::Bin(op, a, r) = &e.k else { unreachable!() };
                // The place once, then as an address: the one that is read, where the checks are.
                let r = if r.calls() && !matches!(l.k, TEK::Local(_)) {
                    let (h, l) = self.wide(r)?;
                    let (l, h) = (self.simple(l), self.simple(h));
                    &Box::new(TE { k: TEK::Is(l, h), ..(**r).clone() })
                } else { r };
                let place = if let TEK::Local(_) = l.k { l.clone() } else {
                    let Place::Mem(a) = self.seen(a)? else { unreachable!() };
                    TE { k: TEK::At(a), ..l.clone() }
                };
                let v = TE { k: TEK::Bin(*op, Box::new(place.clone()), r.clone()), ..e.clone() };
                let to = self.place(&place)?;
                self.late = !matches!(op, BinOp::Shl | BinOp::Shr);
                self.into(to, &v, false)?
            }
            TS::Update(l, e) => {
                self.late = true;
                let v = self.val(e)?;
                self.late = false;
                if let TEK::Local(x) = l.k
                    && self.loose_var(x)
                {
                    self.pre.push(S::Set(x, v));
                    return Ok(());
                }
                let a = self.addr(l)?;
                if !a.has_call() {
                    self.pre.push(S::Store(a, v));
                    return Ok(());
                }
                let p = self.temp(2, true);
                self.pre.push(S::Set(p, a.clone()));
                fn swap(e: &Ex, a: &Ex, p: V) -> Ex {
                    if e == a {
                        return Ex::local(2, p);
                    }
                    let mut e = e.clone();
                    for k in e.kids_mut() {
                        *k = swap(k, a, p)
                    }
                    e
                }
                self.pre.push(S::Store(Ex::local(2, p), swap(&v, &a, p)))
            }
            TS::Expr(e) if self.agg(&e.ty) => {
                let t = self.temp_agg(&e.ty, e.line)?;
                self.into(t, e, true)?
            }
            TS::Expr(TE { k: TEK::Do(b, v), .. }) => {
                b.iter().try_for_each(|s| self.low(s))?;
                if v.calls() {
                    let v = self.val(v)?;
                    self.pre.push(S::Expr(v))
                }
            }
            TS::Expr(TE { k: TEK::Show(x, how, to), .. }) => {
                let e = self.shown(x, *how, to)?;
                self.low(&TS::Expr(e))?
            }
            TS::Expr(TE { k: TEK::Panic(t), .. }) => {
                let x = self.val(t)?;
                let n = self.cx.kind_of(ir::Sig { params: vec![(2, true)], ret_w: 0, ret_ptr: false, env: false });
                self.pre.push(S::Expr(Ex::new(0, K::Call(n, vec![x, Ex::new(2, K::Addr(Base::Help("panic."), 0))]))));
                // It does not come back.
                self.pre.push(S::Loop(ir::Loop { top: None, body: vec![], step: vec![], bot: None, trips: 1.0, guess: 0.0, count: None }))
            }
            TS::Expr(e) => {
                let v = self.val(e)?;
                self.pre.push(S::Expr(v))
            }
            TS::If(c, t, e) => {
                let c = self.val(c)?;
                let t = self.low_block(t)?;
                let e = self.low_block(e)?;
                self.pre.push(S::If(c, t, e))
            }
            TS::While(c, b) => {
                let mark = self.pre.len();
                let mut top = Some(self.val(c)?);
                // What the condition needs first is done on every turn.
                let mut first = self.pre.split_off(mark);
                let mut body = self.low_block(b)?;
                if !first.is_empty() {
                    first.push(S::If(top.take().unwrap(), vec![], vec![S::Break]));
                    first.append(&mut body);
                    body = first
                }
                self.pre.push(S::Loop(ir::Loop { top, body, step: vec![], bot: None, trips: 10.0, guess: 0.0, count: None }))
            }
            TS::Steps(c, first, b, step) => {
                let cond = match c {
                    Some(c) => Some(self.val(c)?),
                    None => None,
                };
                let body = self.low_block(b)?;
                let step = self.low_block(step)?;
                let (top, bot) = if *first { (cond, None) } else { (None, cond) };
                self.pre.push(S::Loop(ir::Loop { top, body, step, bot, trips: 10.0, guess: 0.0, count: None }))
            }
            TS::Loop(b, _) => {
                let body = self.low_block(b)?;
                self.pre.push(S::Loop(ir::Loop { top: None, body, step: vec![], bot: None, trips: 10.0, guess: 0.0, count: None }))
            }
            TS::For(v, lo, hi, b) => {
                let signed = self.res(&lo.ty).signed();
                let w = self.ivars[*v].w;
                let v2 = self.vals(&[lo, hi])?;
                let (mut l, h) = (v2[0].clone(), v2[1].clone());
                let me = Ex::local(w, *v);
                let known = if let (TEK::Int(a), TEK::Int(b)) = (&lo.k, &hi.k) { Some((*a as i32, *b as i32)) } else { None };
                if let Some((a, z)) = known {
                    if a >= z {
                        return Ok(());
                    }
                    self.ivars[*v].range = Some((a, z - 1))
                }
                let taken = self.ivars[*v].addr_taken;
                let held = self.caught[*v].map(|_| self.keep(*v));
                let set = |e| if taken { S::Store(Ex::new(2, K::Addr(Base::Local(*v), 0)), e) } else { S::Set(*v, e) };
                let me = if taken { Ex::load(w, Ex::new(2, K::Addr(Base::Local(*v), 0))) } else { me };
                // The end is worked out before the variable starts.
                let mut end = None;
                if known.is_none() {
                    let fixed = matches!(h.k, K::Int(_)) || matches!(&hi.k, TEK::Local(x) if !self.vars[*x].mutable && !self.vars[*x].addr_taken && !self.vars[*x].caught);
                    end = Some(if fixed {
                        h
                    } else {
                        if l.has_call() {
                            let t = self.temp(w, false);
                            self.pre.push(S::Set(t, l));
                            l = Ex::local(w, t)
                        }
                        let t = self.temp(w, false);
                        self.pre.push(S::Set(t, h));
                        Ex::local(w, t)
                    })
                }
                self.pre.push(set(l));
                let mut body = self.low_block(b)?;
                body.splice(0..0, held);
                let step = vec![set(Ex::bin(Op::Add, me.clone(), Ex::int(w, 1)))];
                let lp = match known {
                    Some((a, z)) => ir::Loop {
                        top: None, body, step, bot: Some(Ex::cmp(Rel::Ne, me, Ex::int(w, z))),
                        trips: (z - a) as f32, guess: 0.0, count: if taken { None } else { Some((*v, z - a)) },
                    },
                    None => {
                        let r = if signed { Rel::LtS } else { Rel::LtU };
                        ir::Loop { top: Some(Ex::cmp(r, me, end.unwrap())), body, step, bot: None, trips: 10.0, guess: 0.0, count: None }
                    }
                };
                self.pre.push(S::Loop(lp))
            }
            TS::Each(p, v, a, n, b) => {
                let (Ty::Arr(_, t) | Ty::Slice(t, _)) = self.res(&a.ty) else { unreachable!() };
                let size = self.cx.size(&t, a.line)? as i32;
                let tw = self.cx.w(&t);
                let some = matches!(self.res(&a.ty), Ty::Slice(..));
                let (base, len) = if some {
                    let (p, n) = self.wide(a)?;
                    (self.simple(p), Some(n))
                } else {
                    (self.addr(a)?, None)
                };
                // The end is fixed when the array has a fixed address.
                let end = match &base.k {
                    _ if some => {
                        let e = Ex::new(2, K::Elem { base: Box::new(base.clone()), idx: Box::new(len.unwrap()), signed: false, scale: size, len: 0 });
                        let t = self.temp(2, true);
                        self.pre.push(S::Set(t, e));
                        Ex::local(2, t)
                    }
                    K::Addr(b, o) => Ex::new(2, K::Addr(*b, o + *n as i32 * size)),
                    _ => {
                        let t = self.temp(2, true);
                        self.pre.push(S::Set(t, Ex::bin(Op::Add, base.clone(), Ex::int(2, *n as i32 * size))));
                        Ex::local(2, t)
                    }
                };
                self.pre.push(S::Set(*p, base));
                let me = Ex::local(2, *p);
                let mut body = Vec::new();
                if let Some(v) = v {
                    if t.pair() {
                        let start = self.pre.len();
                        self.part(*v, me.clone(), a.line)?;
                        body = self.pre.split_off(start)
                    } else if self.agg(&t) {
                        let te = |k, ty| TE { k, ty, line: a.line };
                        let from = te(TEK::Deref(Box::new(te(TEK::Local(*p), Ty::Ptr(t.clone())))), (*t).clone());
                        body = self.low_block(&[TS::Init(te(TEK::Local(*v), (*t).clone()), from)])?
                    } else {
                        body.push(S::Set(*v, Ex::load(tw, me.clone())))
                    }
                }
                for v in [Some(*p), *v].into_iter().flatten().filter(|v| self.caught[*v].is_some() && !self.agg(&self.vars[*v].ty)) {
                    body.push(self.keep(v))
                }
                body.extend(self.low_block(b)?);
                let step = vec![S::Set(*p, Ex::bin(Op::Add, me.clone(), Ex::int(2, size)))];
                let more = Ex::cmp(Rel::Ne, me, end);
                self.pre.push(S::Loop(if some {
                    ir::Loop { top: Some(more), body, step, bot: None, trips: 10.0, guess: 0.0, count: None }
                } else {
                    ir::Loop { top: None, body, step, bot: Some(more), trips: *n as f32, guess: 0.0, count: Some((*p, *n as i32)) }
                }))
            }
            TS::MatchE(e, arms, o, full) => {
                let ty = self.res(&e.ty);
                // Where the values are: nowhere, in a word, in two variables or in memory.
                let mut word = None;
                let mut at = None;
                let lent = |c: &Self, x: V| c.vars[x].lent != Lend::No;
                // Where it is, if a name is to lead there.
                let here = if arms.iter().any(|a| a.1.iter().any(|b| lent(self, b.0))) {
                    let Place::Mem(a) = self.seen(e)? else { unreachable!() };
                    Some(a)
                } else {
                    None
                };
                let tag = match self.cx.w(&ty) {
                    1 => self.val(e)?,
                    2 if let Some(n) = self.cx.niche(&ty) => {
                        // A pointer, or 0.
                        let mut v = if let Some(a) = &here { Ex::load(2, a.clone()) } else { self.val(e)? };
                        if !matches!(v.k, K::Local(_) | K::Int(_)) {
                            let t = self.temp(2, true);
                            self.pre.push(S::Set(t, v));
                            v = Ex::local(2, t)
                        }
                        let (mut some, mut none) = (None, None);
                        for (k, binds, b) in arms {
                            let start = self.pre.len();
                            for (x, _) in binds {
                                let v = if lent(self, *x) { here.clone().unwrap() } else { v.clone() };
                                self.pre.push(self.put(*x, v))
                            }
                            let mut body = self.pre.split_off(start);
                            body.extend(self.low_block(b)?);
                            for k in k {
                                *(if *k as usize == n { &mut some } else { &mut none }) = Some(body.clone())
                            }
                        }
                        let o = self.low_block(o)?;
                        self.pre.push(S::If(Ex::cmp(Rel::Ne, v, Ex::int(2, 0)), some.unwrap_or(o.clone()), none.unwrap_or(o)));
                        return Ok(());
                    }
                    2 => {
                        let v = if let Some(a) = &here { Ex::load(2, a.clone()) } else { self.val(e)? };
                        let v = if matches!(v.k, K::Local(_) | K::Int(_)) {
                            v
                        } else {
                            let t = self.temp(2, false);
                            self.pre.push(S::Set(t, v));
                            Ex::local(2, t)
                        };
                        let tag = opt::hi(v.clone());
                        word = Some((v, 1));
                        tag
                    }
                    _ => {
                        let p = if let Some(a) = &here { Place::Mem(a.clone()) } else { self.seen(e)? };
                        match p {
                            Place::Mem(a) => {
                                let tag = Ex::load(1, a.clone());
                                at = Some(a);
                                tag
                            }
                            Place::Split(t, v) => {
                                word = Some((Ex::local(2, v), 0));
                                Ex::local(1, t)
                            }
                        }
                    }
                };
                let mut v = Vec::new();
                for (k, binds, b) in arms {
                    let start = self.pre.len();
                    let off = self.cx.layout(&ty, Some(k[0] as usize), e.line)?.0;
                    for (x, n) in binds {
                        let xt = self.res(&self.vars[*x].ty);
                        if lent(self, *x) {
                            let a = opt::add_const(here.clone().unwrap(), off[*n] as i32);
                            self.pre.push(self.put(*x, a));
                            continue;
                        }
                        if let Some(a) = &at {
                            self.part(*x, opt::add_const(a.clone(), off[*n] as i32), e.line)?;
                            continue;
                        }
                        // Part of a word: `skip` bytes of tag are in it.
                        let (w, skip) = word.clone().unwrap();
                        let val = match (self.cx.w(&xt), off[*n] - 1 + skip) {
                            (2, _) => w,
                            (_, 0) => opt::hi(w),
                            _ => opt::lo(w),
                        };
                        self.pre.push(self.put(*x, val))
                    }
                    let mut body = self.pre.split_off(start);
                    body.extend(self.low_block(b)?);
                    v.push((k.iter().map(|k| *k as i32).collect(), body))
                }
                let o = self.low_block(o)?;
                self.pre.push(S::Switch(tag, v, o, *full))
            }
            TS::Match(e, arms, o, full) => {
                let e = self.val(e)?;
                let mut v = Vec::new();
                for (k, b) in arms {
                    v.push((k.iter().map(|k| ir::mask(*k as i32, e.w)).collect(), self.low_block(b)?))
                }
                let o = self.low_block(o)?;
                self.pre.push(S::Switch(e, v, o, *full))
            }
            TS::Take(e, binds) => {
                let ty = self.res(&e.ty);
                let off = self.cx.layout(&ty, None, e.line)?.0;
                if !self.agg(&ty) {
                    let mut v = self.val(e)?;
                    if !matches!(v.k, K::Local(_) | K::Int(_)) {
                        let t = self.temp(v.w, false);
                        self.pre.push(S::Set(t, v));
                        v = Ex::local(self.ivars[t].w, t)
                    }
                    for (x, n) in binds {
                        let w = self.cx.w(&self.res(&self.vars[*x].ty));
                        self.pre.push(self.put(*x, Self::cut(v.clone(), w, off[*n])))
                    }
                    return Ok(());
                }
                let Place::Mem(a) = self.seen(e)? else { unreachable!() };
                for (x, n) in binds {
                    self.part(*x, opt::add_const(a.clone(), off[*n] as i32), e.line)?
                }
            }
            TS::Decl(v) => {
                let t = self.res(&self.vars[*v].ty);
                let (place, l) = (self.place_of(*v), self.vars[*v].line);
                if let Place::Mem(a) = place {
                    let mark = self.pre.len();
                    self.none(a, &t, self.cx.has_array(&t) && !self.cx.own(&t), l)?;
                    if self.pre.len() > mark && self.loose_var(*v) && !self.agg(&t) {
                        // It has no place in memory.
                        self.pre.truncate(mark);
                        self.pre.push(S::Set(*v, Ex::int(self.cx.w(&t), 0)))
                    }
                }
            }
            TS::End(_) | TS::Never | TS::Fail | TS::Point(_) => (),
            TS::Break => self.pre.push(S::Break),
            TS::Continue => self.pre.push(S::Continue),
            TS::Return(None) => self.pre.push(S::Ret(None)),
            TS::Return(Some(e)) if self.out.is_some() => {
                let a = Ex::local(2, self.out.unwrap());
                self.into(Place::Mem(a), e, false)?;
                self.pre.push(S::Ret(None))
            }
            TS::Return(Some(e)) if self.res(&e.ty).pair() => {
                let (h, l) = self.wide(e)?;
                self.pre.push(S::RetE(l, Some(h)))
            }
            TS::Return(Some(e)) if self.agg(&e.ty) => {
                // Tag and value go back in B and X.
                if let TEK::Make(Some(t), args) = &e.k {
                    let off: Vec<u32> = self.cx.layout(&self.res(&e.ty), Some(*t), e.line)?.0.iter().map(|o| o - 1).collect();
                    let w = self.word(args, &off)?;
                    self.pre.push(S::RetE(Ex::int(1, *t as i32), w));
                    return Ok(());
                }
                let (t, v) = (self.temp(1, false), self.temp(2, false));
                self.into(Place::Split(t, v), e, true)?;
                self.pre.push(S::RetE(Ex::local(1, t), Some(Ex::local(2, v))))
            }
            TS::Return(Some(e)) => {
                let v = self.val(e)?;
                self.pre.push(S::Ret(Some(v)))
            }
        }
        Ok(())
    }
    /// Somewhere to build a value that is not a register.
    fn temp_agg(&mut self, t: &Ty, line: u32) -> Res<Place> {
        let t = self.res(t);
        if self.cx.w(&t) == 3 {
            return Ok(Place::Split(self.temp(1, false), self.temp(2, false)));
        }
        if t.pair() {
            return Ok(Place::Split(self.temp(2, false), self.temp(2, !t.wide())));
        }
        let agg = self.cx.size(&t, line)?;
        let v = self.temp(0, false);
        self.ivars[v].agg = agg;
        self.ivars[v].addr_taken = true;
        Ok(Place::Mem(Ex::new(2, K::Addr(Base::Local(v), 0))))
    }
    /// Lists in a new variable start with nothing in them. Next to an array, or in one, nobody looks
    /// whether something was put there before it is read (`unseen`). So that it is a value of its
    /// type all the same, slices, enums and bools start as in a global: empty, the first variant, false.
    fn none(&mut self, a: Ex, t: &Ty, unseen: bool, line: u32) -> Res<()> {
        match t {
            Ty::List(n, _) => self.pre.push(S::Store(a, Ex::int(if *n < 256 { 1 } else { 2 }, 0))),
            Ty::Enum(..) if self.cx.niche(t).is_some() => self.pre.push(S::Store(a, Ex::int(2, 0))),
            Ty::Slice(..) if unseen => self.pre.push(S::Store(opt::add_const(a, 2), Ex::int(2, 0))),
            Ty::Bool if unseen => self.pre.push(S::Store(a, Ex::int(1, 0))),
            Ty::Enum(i, args) if unseen => {
                let off = self.cx.layout(t, Some(0), line)?.0;
                self.pre.push(S::Store(a.clone(), Ex::int(1, 0)));
                for (n, o) in off.into_iter().enumerate() {
                    let f = subst(&self.cx.enums[*i].variants[0].1[n], args);
                    self.none(opt::add_const(a.clone(), o as i32), &f, unseen, line)?
                }
            }
            Ty::Struct(i, args) => {
                let off = self.cx.layout(t, None, line)?.0;
                for (n, o) in off.into_iter().enumerate() {
                    let f = subst(&self.cx.structs[*i].fields[n].1, args);
                    self.none(opt::add_const(a.clone(), o as i32), &f, unseen, line)?
                }
            }
            Ty::Arr(n, e) => {
                let size = self.cx.size(e, line)? as i32;
                let p = self.temp(2, true);
                let mark = self.pre.len();
                self.none(Ex::local(2, p), e, unseen, line)?;
                let body = self.pre.split_off(mark);
                if !body.is_empty() {
                    let end = opt::add_const(a.clone(), *n as i32 * size);
                    self.pre.extend([S::Set(p, a), S::Loop(ir::Loop {
                        top: None, body, step: vec![S::Set(p, Ex::bin(Op::Add, Ex::local(2, p), Ex::int(2, size)))],
                        bot: Some(Ex::cmp(Rel::Ne, Ex::local(2, p), end)), trips: *n as f32, guess: 0.0, count: Some((p, *n as i32)),
                    })])
                }
            }
            _ => (),
        }
        Ok(())
    }
    /// The place of a value to look at more than once.
    fn seen(&mut self, e: &TE) -> Res<Place> {
        if e.fresh() {
            let t = self.temp_agg(&e.ty, e.line)?;
            self.into(t.clone(), e, true)?;
            return Ok(t);
        }
        Ok(match self.place(e)? {
            Place::Mem(a) if !matches!(a.k, K::Addr(..) | K::Local(_)) => {
                let p = self.temp(2, true);
                self.pre.push(S::Set(p, a));
                Place::Mem(Ex::local(2, p))
            }
            p => p,
        })
    }
    /// Set a new variable from a part of something in memory.
    fn part(&mut self, x: V, from: Ex, line: u32) -> Res<()> {
        let t = self.res(&self.vars[x].ty);
        if self.cx.agg(&t) {
            return self.copy(self.place_of(x), Place::Mem(from), &t, line);
        }
        let val = Ex::load(self.cx.w(&t), from);
        self.pre.push(self.put(x, val));
        Ok(())
    }
    fn place_of(&self, v: V) -> Place {
        match self.split.get(v).copied().flatten() {
            Some((t, x)) => Place::Split(t, x),
            None => Place::Mem(self.local_addr(v)),
        }
    }
    fn place(&mut self, e: &TE) -> Res<Place> {
        if let TEK::Local(v) = e.k {
            return Ok(self.place_of(v));
        }
        Ok(Place::Mem(self.addr(e)?))
    }
    /// Set a scalar variable, wherever it lives.
    fn put(&self, v: V, e: Ex) -> S {
        if self.loose_var(v) { S::Set(v, e) } else { S::Store(self.home(v), e) }
    }
    /// The address of the value of a variable.
    fn local_addr(&self, v: V) -> Ex {
        match (self.boxed.get(v) == Some(&true), v < self.caught.len() && self.caught[v].is_some()) {
            (true, false) => Ex::local(2, v),
            (true, true) => Ex::load(2, self.home(v)),
            _ => self.home(v),
        }
    }
    /// A place to use more than once: what its address calls or reads is looked at once.
    fn pin(&mut self, p: &mut Place) {
        if let Place::Mem(a) = p
            && (a.has_call() || a.has_load())
        {
            let t = self.temp(2, true);
            self.pre.push(S::Set(t, a.clone()));
            *a = Ex::local(2, t)
        }
    }
    fn copy(&mut self, mut to: Place, mut from: Place, t: &Ty, line: u32) -> Res<()> {
        let n = self.cx.size(t, line)? as i32;
        if n > 2 || !matches!((&to, &from), (Place::Mem(_), Place::Mem(_))) {
            self.pin(&mut to);
            self.pin(&mut from)
        }
        let at = |a: &Ex, o: i32| opt::add_const(a.clone(), o);
        if t.pair() {
            // Low word and high word in variables; the high one first in memory.
            match (to, from) {
                (Place::Split(t, v), Place::Mem(a)) => self.pre.extend([S::Set(t, Ex::load(2, at(&a, 2))), S::Set(v, Ex::load(2, a.clone()))]),
                (Place::Mem(a), Place::Split(t, v)) => self.pre.extend([S::Store(at(&a, 2), Ex::local(2, t)), S::Store(a, Ex::local(2, v))]),
                (Place::Split(t, v), Place::Split(t2, v2)) => self.pre.extend([S::Set(t, Ex::local(2, t2)), S::Set(v, Ex::local(2, v2))]),
                (Place::Mem(a), Place::Mem(b)) => self.pre.extend([S::Store(a.clone(), Ex::load(2, b.clone())), S::Store(at(&a, 2), Ex::load(2, at(&b, 2)))]),
            }
            return Ok(());
        }
        match (to, from) {
            (Place::Split(t, v), Place::Split(t2, v2)) => self.pre.extend([S::Set(t, Ex::local(1, t2)), S::Set(v, Ex::local(2, v2))]),
            (Place::Split(t, v), Place::Mem(a)) => self.pre.extend([S::Set(t, Ex::load(1, a.clone())), S::Set(v, Ex::load(2, at(&a, 1)))]),
            (Place::Mem(a), Place::Split(t, v)) => self.pre.extend([S::Store(at(&a, 1), Ex::local(2, v)), S::Store(a, Ex::local(1, t))]),
            (Place::Mem(a), Place::Mem(b)) => {
                if n <= 8 {
                    let mut o = 0;
                    while o < n {
                        let w = if n - o >= 2 { 2 } else { 1 };
                        self.pre.push(S::Store(at(&a, o), Ex::load(w, at(&b, o))));
                        o += w as i32
                    }
                    return Ok(());
                }
                // A loop over words, the odd byte first.
                let (p, q, c) = (self.temp(2, true), self.temp(2, true), self.temp(if n / 2 > 256 { 2 } else { 1 }, false));
                let cw = self.ivars[c].w;
                if n & 1 != 0 {
                    self.pre.push(S::Store(a.clone(), Ex::load(1, b.clone())))
                }
                self.pre.extend([S::Set(p, at(&b, n & 1)), S::Set(q, at(&a, n & 1)), S::Set(c, Ex::int(cw, n / 2))]);
                let step = |v: V| S::Set(v, Ex::bin(Op::Add, Ex::local(2, v), Ex::int(2, 2)));
                self.pre.push(S::Loop(ir::Loop {
                    top: None,
                    body: vec![S::Store(Ex::local(2, q), Ex::load(2, Ex::local(2, p))), step(p), step(q)],
                    step: vec![S::Set(c, Ex::bin(Op::Add, Ex::local(cw, c), Ex::int(cw, -1)))],
                    bot: Some(Ex::cmp(Rel::Ne, Ex::local(cw, c), Ex::int(cw, 0))),
                    trips: (n / 2) as f32, guess: 0.0,
                    count: None,
                }))
            }
        }
        Ok(())
    }
    /// Values at bytes 0 and 1 of a word.
    fn word(&mut self, args: &[TE], off: &[u32]) -> Res<Option<Ex>> {
        let mut w: Option<Ex> = None;
        let v = self.vals(&args.iter().collect::<Vec<_>>())?;
        for (x, o) in v.into_iter().zip(off) {
            let x = match (x.w, o) {
                (2, _) => x,
                (_, 0) => Ex::bin(Op::Shl, opt::zext(x), Ex::int(1, 8)),
                _ => opt::zext(x),
            };
            w = Some(match w {
                None => x,
                Some(h) => Ex::bin(Op::Or, h, x),
            })
        }
        Ok(w)
    }
    /// Build, receive or copy a value that is not a register.
    fn into(&mut self, to: Place, e: &TE, new: bool) -> Res<()> {
        let ty = self.res(&e.ty);
        match &e.k {
            TEK::Do(b, v) => {
                b.iter().try_for_each(|s| self.low(s))?;
                self.into(to, v, new)?
            }
            TEK::Empty => {
                let Place::Mem(a) = to else { unreachable!() };
                self.none(a, &ty, false, e.line)?
            }
            TEK::Int(_) | TEK::Bin(..) | TEK::Un(..) | TEK::Cast(_) | TEK::Slice(..) if ty.pair() => {
                let (h, l) = self.wide(e)?;
                let mut h = [h];
                // The first half that is written may still be read by the other.
                match to {
                    Place::Split(t, v) => {
                        if h[0].uses(t) {
                            let x = self.temp(2, false);
                            self.pre.push(S::Set(x, h[0].clone()));
                            h[0] = Ex::local(2, x)
                        }
                        let [h] = h;
                        self.pre.extend([S::Set(t, l), S::Set(v, h)])
                    }
                    Place::Mem(a) => {
                        if h[0].has_load() && !new {
                            let x = self.temp(2, false);
                            self.pre.push(S::Set(x, h[0].clone()));
                            h[0] = Ex::local(2, x)
                        }
                        let [h] = h;
                        self.pre.extend([S::Store(opt::add_const(a.clone(), 2), l), S::Store(a, h)])
                    }
                }
            }
            TEK::Make(tag, args) => {
                let off = self.cx.layout(&ty, *tag, e.line)?.0;
                let at = match &to {
                    Place::Mem(a) => a.clone(),
                    Place::Split(t, v) => {
                        let off: Vec<u32> = off.iter().map(|o| o - 1).collect();
                        if let Some(w) = self.word(args, &off)? {
                            self.pre.push(S::Set(*v, w))
                        }
                        self.pre.push(S::Set(*t, Ex::int(1, tag.unwrap() as i32)));
                        return Ok(());
                    }
                };
                // Values taken from the place that changes: go through a copy.
                if !new && args.iter().any(|a| self.agg(&a.ty) && !a.still()) {
                    let t = self.temp_agg(&ty, e.line)?;
                    self.into(t.clone(), e, true)?;
                    return self.copy(to, t, &ty, e.line);
                }
                let mut vals = Vec::new();
                for (a, o) in args.iter().zip(off) {
                    let p = opt::add_const(at.clone(), o as i32);
                    if self.agg(&a.ty) {
                        self.into(Place::Mem(p), a, new)?;
                        continue;
                    }
                    let mark = self.pre.len();
                    let v = self.val(a)?;
                    let mut old = vals.iter().map(|v: &(Ex, Ex)| v.1.clone()).collect::<Vec<_>>();
                    self.hold(mark, &mut old, &[&v]);
                    vals.iter_mut().zip(old).for_each(|(v, x)| v.1 = x);
                    if new || args.len() == 1 || matches!(v.k, K::Int(_) | K::Local(_)) {
                        vals.push((p, v))
                    } else {
                        let t = self.temp(v.w, false);
                        vals.push((p, Ex::local(v.w, t)));
                        self.pre.push(S::Set(t, v))
                    }
                    if new {
                        let (p, v) = vals.pop().unwrap();
                        self.pre.push(S::Store(p, v))
                    }
                }
                self.pre.extend(vals.into_iter().map(|(p, v)| S::Store(p, v)));
                if let Some(t) = tag {
                    self.pre.push(S::Store(at, Ex::int(1, *t as i32)))
                }
            }
            TEK::Call(..) | TEK::CallP(..) => {
                let small = self.cx.w(&ty) == 3 || ty.pair();
                let out = match &to {
                    Place::Mem(a) if !small => Some(a.clone()),
                    _ => None,
                };
                let (f, v) = match &e.k {
                    TEK::Call(f, args) => {
                        let mut v = self.args(args)?;
                        v.extend(out);
                        (*f, v)
                    }
                    TEK::CallP(f, args) => self.through(f, args, out)?,
                    _ => unreachable!(),
                };
                if small {
                    let (t, x) = match to {
                        Place::Split(t, x) => (t, x),
                        Place::Mem(_) => (self.temp(if ty.pair() { 2 } else { 1 }, false), self.temp(2, matches!(ty, Ty::Slice(..)))),
                    };
                    self.pre.push(S::CallE(f, v, t, x));
                    if let Place::Mem(_) = to {
                        self.copy(to, Place::Split(t, x), &ty, e.line)?
                    }
                    return Ok(());
                }
                self.pre.push(S::Expr(Ex::new(0, K::Call(f, v))))
            }
            TEK::Replace(p, v) => {
                let old = if new { to.clone() } else { self.temp_agg(&ty, e.line)? };
                if v.calls() {
                    let t = self.temp_agg(&ty, e.line)?;
                    self.into(t.clone(), v, true)?;
                    let at = self.seen(p)?;
                    self.copy(old.clone(), at.clone(), &ty, e.line)?;
                    self.copy(at, t, &ty, e.line)?
                } else {
                    let at = self.seen(p)?;
                    self.copy(old.clone(), at.clone(), &ty, e.line)?;
                    self.into(at, v, false)?
                }
                if !new {
                    self.copy(to, old, &ty, e.line)?
                }
            }
            _ => {
                let from = self.place(e)?;
                self.copy(to, from, &ty, e.line)?
            }
        }
        Ok(())
    }
    /// Arguments; those in memory are passed as the address of a copy.
    fn args(&mut self, args: &[TE]) -> Res<Vec<Ex>> {
        let mut v = Vec::new();
        for a in args {
            let mark = self.pre.len();
            if let Ty::Clo(_) = a.ty {
                let (f, e) = self.lent_fn(a)?;
                self.hold(mark, &mut v, &[&f, &e]);
                v.extend([f, e]);
                continue;
            }
            if self.res(&a.ty).pair() {
                let (h, l) = self.wide(a)?;
                self.hold(mark, &mut v, &[&h, &l]);
                v.extend([l, h]);
                continue;
            }
            if !self.agg(&a.ty) {
                let x = self.val(a)?;
                self.hold(mark, &mut v, &[&x]);
                v.push(x);
                continue;
            }
            let ty = self.res(&a.ty);
            // An owned variable is given away, so its own place can go along.
            if let TEK::Local(x) = a.k
                && self.cx.own(&ty)
                && let Place::Mem(p) = self.place_of(x)
            {
                v.push(p);
                continue;
            }
            let p = self.placed(a)?;
            self.hold(mark, &mut v, &[]);
            v.push(p)
        }
        Ok(v)
    }
    /// The address of a place that gets this value.
    fn placed(&mut self, e: &TE) -> Res<Ex> {
        let t = self.temp(0, false);
        self.ivars[t].agg = self.cx.size(&self.res(&e.ty), e.line)?;
        self.ivars[t].addr_taken = true;
        let p = Ex::new(2, K::Addr(Base::Local(t), 0));
        self.into(Place::Mem(p.clone()), e, true)?;
        Ok(p)
    }
    /// Target and place of outer variables of a lent function.
    fn lent_fn(&mut self, a: &TE) -> Res<(Ex, Ex)> {
        Ok(match &a.k {
            TEK::Closure(n) => {
                let place = if self.used[*n] { self.shared(self.level) } else { Ex::int(2, 0) };
                (self.val(a)?, place)
            }
            TEK::Plain(f) => (self.val(f)?, Ex::int(2, 0)),
            TEK::Local(v) => match self.pairs.get(v) {
                Some((f, e)) if self.caught[*v].is_none() => (Ex::local(2, *f), Ex::local(2, *e)),
                _ => (Ex::load(2, self.home(*v)), Ex::load(2, opt::add_const(self.home(*v), 2))),
            },
            _ => unreachable!(),
        })
    }
    /// Function number and arguments of a call through a value.
    fn through(&mut self, f: &TE, args: &[TE], out: Option<Ex>) -> Res<(usize, Vec<Ex>)> {
        let (t, e) = match self.res(&f.ty) {
            Ty::Clo(_) => {
                let (t, e) = self.lent_fn(f)?;
                (t, Some(e))
            }
            _ => (self.val(f)?, None),
        };
        let (Ty::Fn(ty) | Ty::Clo(ty)) = self.res(&f.ty) else { unreachable!() };
        let aside = |s: &mut Self, x: Ex| {
            if matches!(x.k, K::Local(_)) {
                return x;
            }
            let t = s.temp(2, false);
            s.pre.push(S::Set(t, x));
            Ex::local(2, t)
        };
        let t = if t.has_call() { aside(self, t) } else { t };
        let e = e.map(|e| aside(self, e));
        let mark = self.pre.len();
        let mut v = self.args(args)?;
        let mut t = [t];
        self.hold(mark, &mut t, &v.iter().collect::<Vec<_>>());
        let [t] = t;
        v.extend(out);
        v.push(t);
        let kind = self.cx.kind(&ty, e.is_some());
        v.extend(e);
        Ok((kind, v))
    }
    /// A word that can be read twice.
    fn simple(&mut self, x: Ex) -> Ex {
        if matches!(x.k, K::Int(_) | K::Local(_)) {
            return x;
        }
        let t = self.temp(2, false);
        self.pre.push(S::Set(t, x));
        Ex::local(2, t)
    }
    /// High and low word of a 32-bit value, address and length of a slice.
    fn wide(&mut self, e: &TE) -> Res<(Ex, Ex)> {
        let ty = self.res(&e.ty);
        debug_assert!(ty.pair());
        let signed = ty.signed();
        Ok(match &e.k {
            TEK::Int(v) => (Ex::int(2, (*v >> 16) as i32), Ex::int(2, *v as i32)),
            TEK::Is(l, h) => (h.clone(), l.clone()),
            TEK::Do(b, v) => {
                b.iter().try_for_each(|s| self.low(s))?;
                return self.wide(v);
            }
            TEK::Slice(p, n) => {
                let v = self.vals(&[p, n])?;
                (v[0].clone(), v[1].clone())
            }
            TEK::Cast(a) => {
                let from = self.res(&a.ty);
                if from.wide() {
                    return self.wide(a);
                }
                let x = self.val(a)?;
                if !from.signed() {
                    return Ok((Ex::int(2, 0), if x.w == 2 { x } else { opt::zext(x) }));
                }
                if x.w == 1 {
                    let x = Ex::new(2, K::Sext(Box::new(x)));
                    let x = self.simple(x);
                    let h = opt::hi(x.clone());
                    return Ok((Ex::new(2, K::Sext(Box::new(h))), x));
                }
                let x = self.simple(x);
                (Ex::bin(Op::ShrS, x.clone(), Ex::int(1, 15)), x)
            }
            TEK::Un(op, a) => {
                let (h, l) = self.wide(a)?;
                match op {
                    UnOp::Neg => self.carry(ir::W::Sub, [Ex::int(2, 0), Ex::int(2, 0), h, l]),
                    _ => (Ex::new(2, K::Com(Box::new(h))), Ex::new(2, K::Com(Box::new(l)))),
                }
            }
            TEK::Bin(op, a, b) => {
                let (op, line) = (*op, e.line);
                if matches!(op, BinOp::Shl | BinOp::Shr) {
                    return self.wide_shift(op, a, b, signed);
                }
                // 16-bit operands made longer: one multiplication.
                if op == BinOp::Mul
                    && let (Some(x), Some(y)) = (self.short(a), self.short(b))
                    && x.1 == y.1
                {
                    let v = self.vals(&[x.0, y.0])?;
                    let ext = |x: Ex, s: bool| if x.w == 2 { x } else if s { Ex::new(2, K::Sext(Box::new(x))) } else { opt::zext(x) };
                    let (s, t) = (self.res(&x.0.ty).signed(), self.res(&y.0.ty).signed());
                    let [p, q] = [ext(v[0].clone(), s), ext(v[1].clone(), t)];
                    return Ok(self.routine(if x.1 { "__smul32" } else { "__umul32" }, vec![p, q]));
                }
                let mark = self.pre.len();
                let late = std::mem::take(&mut self.late);
                let (ah, al) = self.wide(a)?;
                let mid = self.pre.len();
                let (bh, bl) = self.wide(b)?;
                let mut x = [ah, al];
                if !late { self.hold(mid.max(mark), &mut x, &[&bh, &bl]) }
                let [ah, al] = x;
                match op {
                    BinOp::Add => self.carry(ir::W::Add, [ah, al, bh, bl]),
                    BinOp::Sub => self.carry(ir::W::Sub, [ah, al, bh, bl]),
                    BinOp::And => (Ex::bin(Op::And, ah, bh), Ex::bin(Op::And, al, bl)),
                    BinOp::Or => (Ex::bin(Op::Or, ah, bh), Ex::bin(Op::Or, al, bl)),
                    BinOp::Xor => (Ex::bin(Op::Xor, ah, bh), Ex::bin(Op::Xor, al, bl)),
                    BinOp::Mul => {
                        let [ah, al, bh, bl] = [ah, al, bh, bl].map(|x| self.simple(x));
                        let (mut h, l) = self.routine("__umul32", vec![al.clone(), bl.clone()]);
                        for (p, q) in [(ah, bl), (al, bh)] {
                            if p.as_int() != Some(0) && q.as_int() != Some(0) {
                                h = Ex::bin(Op::Add, h, Ex::bin(Op::Mul, p, q))
                            }
                        }
                        (h, l)
                    }
                    BinOp::Div | BinOp::Rem => {
                        let f = match (op == BinOp::Div, signed) {
                            (true, false) => "__udiv32",
                            (true, true) => "__sdiv32",
                            (false, false) => "__urem32",
                            (false, true) => "__srem32",
                        };
                        self.routine(f, vec![al, ah, bl, bh])
                    }
                    _ => return err(line, "this has no 32-bit result"),
                }
            }
            TEK::Call(..) | TEK::CallP(..) | TEK::Replace(..) => {
                let (l, h) = (self.temp(2, false), self.temp(2, !ty.wide()));
                self.into(Place::Split(l, h), e, true)?;
                (Ex::local(2, h), Ex::local(2, l))
            }
            _ => match self.seen(e)? {
                Place::Split(l, h) => (Ex::local(2, h), Ex::local(2, l)),
                Place::Mem(a) => (Ex::load(2, a.clone()), Ex::load(2, opt::add_const(a, 2))),
            },
        })
    }
    /// The 16-bit value that this 32-bit one was made from, and whether it is signed.
    fn short<'e>(&self, e: &'e TE) -> Option<(&'e TE, bool)> {
        let TEK::Cast(a) = &e.k else { return None };
        let from = self.res(&a.ty);
        // A u8 fits both kinds.
        if from.wide() { None } else { Some((a, from.signed() || from == Ty::U8 && self.res(&e.ty).signed())) }
    }
    fn carry(&mut self, op: ir::W, a: [Ex; 4]) -> (Ex, Ex) {
        let (h, l) = (self.temp(2, false), self.temp(2, false));
        self.pre.push(S::Wide(op, h, l, Box::new(a)));
        (Ex::local(2, h), Ex::local(2, l))
    }
    /// Call a routine of the runtime that gives 32 bits.
    fn routine(&mut self, f: &'static str, mut args: Vec<Ex>) -> (Ex, Ex) {
        let s = ir::Sig { params: vec![(2, false); args.len()], ret_w: 4, ret_ptr: false, env: false };
        let n = self.cx.kind_of(s);
        args.push(Ex::new(2, K::Addr(Base::Help(f), 0)));
        let (l, h) = (self.temp(2, false), self.temp(2, false));
        self.pre.push(S::CallE(n, args, l, h));
        (Ex::local(2, h), Ex::local(2, l))
    }
    fn wide_shift(&mut self, op: BinOp, a: &TE, b: &TE, signed: bool) -> Res<(Ex, Ex)> {
        let left = op == BinOp::Shl;
        let mid = self.pre.len();
        let (h, l) = self.wide(a)?;
        let by = |n: u8| if left { ir::W::Shl(n) } else if signed { ir::W::ShrS(n) } else { ir::W::ShrU(n) };
        let sign = |h: &Ex| if signed { Ex::bin(Op::ShrS, h.clone(), Ex::int(1, 15)) } else { Ex::int(2, 0) };
        if let TEK::Int(n) = b.k {
            let n = n.clamp(0, 32) as i32;
            let (h, l) = (self.simple(h), self.simple(l));
            // Whole words and bytes first.
            let (h, l) = match (n / 8, left) {
                (0, _) => (h, l),
                (1, true) => (Ex::bin(Op::Or, Ex::bin(Op::Shl, h, Ex::int(1, 8)), opt::zext(opt::hi(l.clone()))), Ex::bin(Op::Shl, l, Ex::int(1, 8))),
                (1, false) => {
                    let low = Ex::bin(Op::Or, Ex::bin(Op::Shl, h.clone(), Ex::int(1, 8)), opt::zext(opt::hi(l)));
                    (Ex::bin(if signed { Op::ShrS } else { Op::ShrU }, h, Ex::int(1, 8)), low)
                }
                (2 | 3, true) => return Ok((Ex::bin(Op::Shl, l, Ex::int(1, n - 16)), Ex::int(2, 0))),
                (2 | 3, false) => return Ok((sign(&h), Ex::bin(if signed { Op::ShrS } else { Op::ShrU }, h, Ex::int(1, n - 16)))),
                (_, true) => return Ok((Ex::int(2, 0), Ex::int(2, 0))),
                (_, false) => return Ok((sign(&h), sign(&h))),
            };
            if n % 8 == 0 {
                return Ok((h, l));
            }
            let (x, y) = (self.temp(2, false), self.temp(2, false));
            let zero = Box::new([0; 4].map(|_| Ex::int(2, 0)));
            self.pre.extend([S::Set(x, h), S::Set(y, l), S::Wide(by((n % 8) as u8), x, y, zero)]);
            return Ok((Ex::local(2, x), Ex::local(2, y)));
        }
        let mark = self.pre.len();
        let n = self.val(b)?;
        let mut v = [h, l];
        self.hold(mark.max(mid), &mut v, &[&n]);
        let [h, l] = v;
        let (x, y, c) = (self.temp(2, false), self.temp(2, false), self.temp(1, false));
        let zero = Box::new([0; 4].map(|_| Ex::int(2, 0)));
        self.pre.extend([S::Set(c, n), S::Set(x, h), S::Set(y, l), S::Loop(ir::Loop {
            top: Some(Ex::cmp(Rel::Ne, Ex::local(1, c), Ex::int(1, 0))),
            body: vec![S::Wide(by(1), x, y, zero)],
            step: vec![S::Set(c, Ex::bin(Op::Add, Ex::local(1, c), Ex::int(1, -1)))],
            bot: None, trips: 8.0, guess: 0.0, count: None,
        })]);
        Ok((Ex::local(2, x), Ex::local(2, y)))
    }
    /// Compare two 32-bit values: the high words decide unless they are equal.
    fn wide_cmp(&mut self, op: BinOp, a: &TE, b: &TE, signed: bool) -> Res<Ex> {
        let (ah, al) = self.wide(a)?;
        let mid = self.pre.len();
        let (bh, bl) = self.wide(b)?;
        let mut x = [ah, al];
        self.hold(mid, &mut x, &[&bh, &bl]);
        let [ah, al] = x;
        let and = |a: Ex, b: Ex| Ex::new(1, K::And(Box::new(a), Box::new(b)));
        let or = |a: Ex, b: Ex| Ex::new(1, K::Or(Box::new(a), Box::new(b)));
        let (strict, low) = match op {
            BinOp::Eq => return Ok(and(Ex::cmp(Rel::Eq, al, bl), Ex::cmp(Rel::Eq, ah, bh))),
            BinOp::Ne => return Ok(or(Ex::cmp(Rel::Ne, al, bl), Ex::cmp(Rel::Ne, ah, bh))),
            BinOp::Lt => (Rel::LtS, Rel::LtU),
            BinOp::Le => (Rel::LtS, Rel::LeU),
            BinOp::Gt => (Rel::GtS, Rel::GtU),
            _ => (Rel::GtS, Rel::GeU),
        };
        let strict = if signed { strict } else { strict.unsigned() };
        // Against 0 the sign says it all.
        if signed && bh.as_int() == Some(0) && bl.as_int() == Some(0) && matches!(op, BinOp::Lt | BinOp::Ge) {
            return Ok(Ex::cmp(if op == BinOp::Lt { Rel::LtS } else { Rel::GeS }, ah, bh));
        }
        let (ah, bh) = (self.simple(ah), self.simple(bh));
        Ok(or(Ex::cmp(strict, ah.clone(), bh.clone()), and(Ex::cmp(Rel::Eq, ah, bh), Ex::cmp(low, al, bl))))
    }
    fn addr(&mut self, e: &TE) -> Res<Ex> {
        Ok(match &e.k {
            TEK::At(a) => a.clone(),
            TEK::Local(v) => self.local_addr(*v),
            TEK::Global(g) => Ex::new(2, K::Addr(Base::Global(*g), 0)),
            TEK::Deref(p) => self.val(p)?,
            TEK::Field(a, n) => {
                let off = self.cx.layout(&self.res(&a.ty), None, e.line)?.0[*n];
                Ex::bin(Op::Add, self.addr(a)?, Ex::int(2, off as i32))
            }
            TEK::Index(b, i, place) => {
                let (base, len) = if *place {
                    let Ty::Arr(n, _) = self.res(&b.ty) else { unreachable!() };
                    (self.addr(b)?, n)
                } else {
                    (self.val(b)?, 0)
                };
                let signed = self.res(&i.ty).signed();
                let scale = self.cx.size(&self.res(&e.ty), e.line)? as i32;
                let (mark, mut b) = (self.pre.len(), [base]);
                let idx = self.val(i)?;
                self.hold(mark, &mut b, &[&idx]);
                let [base] = b;
                Ex::new(2, K::Elem { base: Box::new(base), idx: Box::new(idx), signed, scale, len })
            }
            // What is made on the spot, of which a part is wanted: it stays until that is read.
            _ if self.agg(&e.ty) => {
                let t = self.temp(0, false);
                self.ivars[t].agg = self.cx.size(&self.res(&e.ty), e.line)?;
                self.ivars[t].addr_taken = true;
                let p = Ex::new(2, K::Addr(Base::Local(t), 0));
                self.into(Place::Mem(p.clone()), e, true)?;
                p
            }
            _ => return err(e.line, "this has no address"),
        })
    }
    /// A struct value that is not in memory.
    fn loose(&self, e: &TE) -> bool {
        match &e.k {
            TEK::Local(v) => !self.agg(&e.ty) && self.loose_var(*v) && !self.boxed.get(*v).is_some_and(|b| *b),
            TEK::Field(b, _) => self.loose(b),
            _ => e.fresh() && !self.agg(&e.ty),
        }
    }
    /// `w` bytes at `off` of a value of one or two bytes.
    fn cut(x: Ex, w: u8, off: u32) -> Ex {
        match (x.w, w, off) {
            (a, b, _) if a == b => x,
            (_, _, 0) => opt::hi(x),
            _ => opt::lo(x),
        }
    }
    fn val(&mut self, e: &TE) -> Res<Ex> {
        let ty = self.res(&e.ty);
        let w = if self.agg(&ty) { 0 } else { self.cx.w(&ty) };
        if let Ty::Slice(..) = ty {
            return err(e.line, format!("a {} cannot be used here; take .len or an element", self.cx.show(&ty)));
        }
        if ty.wide() {
            return err(e.line, "a 32-bit value cannot be used here (index, range, match, pointer step); convert it, like u16(x)");
        }
        Ok(match &e.k {
            TEK::Cast(a) if self.res(&a.ty).wide() => {
                let (_, l) = self.wide(a)?;
                if w == 1 { opt::lo(l) } else { l }
            }
            TEK::Bin(op, a, b) if self.res(&a.ty).wide() && !matches!(op, BinOp::LAnd | BinOp::LOr) => {
                let signed = self.res(&a.ty).signed();
                self.wide_cmp(*op, a, b, signed)?
            }
            TEK::Int(v) => Ex::int(w, *v as i32),
            TEK::Func(f) => Ex::new(2, K::Addr(Base::Func(*f), 0)),
            TEK::Closure(n) => Ex::new(2, K::Addr(Base::Func(self.first + n), 0)),
            TEK::Show(x, how, to) => {
                let e = self.shown(x, *how, to)?;
                return self.val(&e);
            }
            TEK::Plain(_) | TEK::At(_) => unreachable!(),
            TEK::Is(x, _) => x.clone(),
            TEK::Do(b, v) => {
                b.iter().try_for_each(|s| self.low(s))?;
                self.val(v)?
            }
            TEK::Half(s, at) => {
                let (p, n) = self.wide(s)?;
                if *at { p } else { n }
            }
            TEK::Check(v, n, le) => {
                let x = self.val(v)?;
                let x = if matches!(v.k, TEK::Local(_) | TEK::Int(_)) && matches!(x.k, K::Local(_) | K::Int(_)) { x } else {
                    let t = self.temp(x.w, false);
                    self.pre.push(S::Set(t, x.clone()));
                    Ex::local(x.w, t)
                };
                let signed = self.res(&v.ty).signed();
                let (a, b) = match n.k {
                    TEK::Int(n) if x.w == 1 && n + (*le as i64) < if signed { 129 } else { 256 } => (x.clone(), Ex::int(1, n as i32)),
                    // All that fits in a byte is inside.
                    TEK::Int(_) if x.w == 1 && !signed => return Ok(x),
                    _ => {
                        let n = self.val(n)?;
                        let y = if x.w == 2 { x.clone() } else if signed { Ex::new(2, K::Sext(Box::new(x.clone()))) } else { opt::zext(x.clone()) };
                        (y, if n.w == 2 { n } else { opt::zext(n) })
                    }
                };
                let k = self.cx.kind_of(ir::Sig { params: vec![], ret_w: 0, ret_ptr: false, env: false });
                let stop = S::Expr(Ex::new(0, K::Call(k, vec![Ex::new(2, K::Addr(Base::Help("range."), 0))])));
                let never = S::Loop(ir::Loop { top: None, body: vec![], step: vec![], bot: None, trips: 1.0, guess: 0.0, count: None });
                self.pre.push(S::If(Ex::cmp(if *le { Rel::GtU } else { Rel::GeU }, a, b), vec![stop, never], vec![]));
                x
            }
            TEK::Slice(..) | TEK::Empty => return err(e.line, "give this to a variable or a parameter"),
            TEK::Panic(_) => return err(e.line, "panic gives no value; it stands on its own"),
            TEK::CallP(f, args) => {
                let (f, v) = self.through(f, args, None)?;
                Ex::new(w, K::Call(f, v))
            }
            TEK::Str(i) => Ex::new(2, K::Addr(Base::Str(*i), 0)),
            TEK::Local(v) if self.vars[*v].number.is_some() => Ex::int(2, self.vars[*v].number.unwrap() as i32),
            TEK::Local(v) if w != 0 && self.loose_var(*v) => Ex::local(w, *v),
            TEK::Field(b, n) if w != 0 && self.loose(b) => {
                let off = self.cx.layout(&self.res(&b.ty), None, e.line)?.0[*n];
                let x = self.val(b)?;
                Self::cut(x, w, off)
            }
            TEK::Local(_) | TEK::Global(_) | TEK::Deref(_) | TEK::Index(..) | TEK::Field(..) => {
                if w == 0 {
                    return err(e.line, "arrays and structs are not values; take a pointer with &");
                }
                if let TEK::Global(g) = &e.k
                    && let Some(n) = self.cx.globals[*g].3
                {
                    return Ok(Ex::int(2, n as i32));
                }
                Ex::load(w, self.addr(e)?)
            }
            TEK::Addr(a, _) => self.addr(a)?,
            TEK::Call(f, args) => {
                let v = self.args(args)?;
                Ex::new(w, K::Call(*f, v))
            }
            TEK::Replace(p, v) => {
                let v = self.val(v)?;
                let (n, old) = (self.temp(w, false), self.temp(w, self.cx.pointer(&ty)));
                self.pre.push(S::Set(n, v));
                if let TEK::Local(x) = p.k
                    && self.loose_var(x)
                {
                    self.pre.extend([S::Set(old, Ex::local(w, x)), S::Set(x, Ex::local(w, n))]);
                    return Ok(Ex::local(w, old));
                }
                let at = self.temp(2, true);
                let a = self.addr(p)?;
                self.pre.extend([S::Set(at, a), S::Set(old, Ex::load(w, Ex::local(2, at))), S::Store(Ex::local(2, at), Ex::local(w, n))]);
                Ex::local(w, old)
            }
            // Tag and at most one byte make a word (or just the tag).
            TEK::Make(Some(t), args) if w != 0 => {
                if w == 1 {
                    return Ok(Ex::int(1, *t as i32));
                }
                if self.cx.niche(&ty).is_some() {
                    return if let Some(a) = args.first() { self.val(a) } else { Ok(Ex::int(2, 0)) };
                }
                let tag = Ex::int(2, (*t as i32) << 8);
                match args.first() {
                    Some(a) => Ex::bin(Op::Or, opt::zext(self.val(a)?), tag),
                    None => tag,
                }
            }
            TEK::Make(None, args) if w != 0 => {
                if let [a] = &args[..] {
                    return self.val(a);
                }
                let off = self.cx.layout(&ty, None, e.line)?.0;
                self.word(args, &off)?.unwrap()
            }
            TEK::Make(..) => {
                // Used as a value in the middle of an expression: build it aside.
                return err(e.line, "build this value in a variable first");
            }
            TEK::Un(op, a) => {
                let a = Box::new(self.val(a)?);
                Ex::new(w, match op {
                    UnOp::Neg => K::Neg(a),
                    UnOp::Not => K::Com(a),
                    UnOp::LNot => K::Not(a),
                })
            }
            TEK::Cast(a) => {
                let from = self.res(&a.ty);
                let x = self.val(a)?;
                match (x.w, w) {
                    (1, 2) if from.signed() => Ex::new(2, K::Sext(Box::new(x))),
                    (1, 2) => Ex::new(2, K::Zext(Box::new(x))),
                    (2, 1) => Ex::new(1, K::Lo(Box::new(x))),
                    _ => x,
                }
            }
            TEK::Bin(op, a, b) => {
                let ta = self.res(&a.ty);
                let sg = ta.signed();
                let late = std::mem::take(&mut self.late);
                let x = self.val(a)?;
                let mid = self.pre.len();
                let y = self.val(b)?;
                if self.pre.len() > mid && matches!(op, BinOp::LAnd | BinOp::LOr) {
                    // The right side needs statements of its own: only when it counts.
                    let mut more = self.pre.split_off(mid);
                    let t = self.temp(1, false);
                    more.push(S::Set(t, y));
                    self.pre.push(S::Set(t, x));
                    let c = Ex::local(1, t);
                    self.pre.push(if *op == BinOp::LAnd { S::If(c, more, vec![]) } else { S::If(c, vec![], more) });
                    return Ok(Ex::local(1, t));
                }
                let mut h = [x];
                if !late && !matches!(op, BinOp::LAnd | BinOp::LOr) {
                    self.hold(mid, &mut h, &[&y]);
                }
                let [x] = h;
                if let Ty::Ptr(t) = &ta
                    && matches!(op, BinOp::Add | BinOp::Sub)
                {
                    let scale = self.cx.size(t, e.line)? as i32;
                    let signed = self.res(&b.ty).signed();
                    if let K::Int(v) = y.k {
                        let v = if signed { ir::sx(v, y.w) } else { v } * scale;
                        return Ok(Ex::bin(Op::Add, x, Ex::int(2, if *op == BinOp::Add { v } else { -v })));
                    }
                    let y = if y.w == 1 { Ex::new(2, if signed { K::Sext(Box::new(y)) } else { K::Zext(Box::new(y)) }) } else { y };
                    let y = if *op == BinOp::Sub { Ex::new(2, K::Neg(Box::new(y))) } else { y };
                    return Ok(Ex::new(2, K::Elem { base: Box::new(x), idx: Box::new(y), signed: true, scale, len: 0 }));
                }
                let r = |u, s| if sg { s } else { u };
                let o = match op {
                    BinOp::Add => Op::Add,
                    BinOp::Sub => Op::Sub,
                    BinOp::Mul => Op::Mul,
                    BinOp::Div => if sg { Op::DivS } else { Op::DivU },
                    BinOp::Rem => if sg { Op::RemS } else { Op::RemU },
                    BinOp::And => Op::And,
                    BinOp::Or => Op::Or,
                    BinOp::Xor => Op::Xor,
                    BinOp::Shl => Op::Shl,
                    BinOp::Shr => if sg { Op::ShrS } else { Op::ShrU },
                    BinOp::Eq => return Ok(Ex::cmp(Rel::Eq, x, y)),
                    BinOp::Ne => return Ok(Ex::cmp(Rel::Ne, x, y)),
                    BinOp::Lt => return Ok(Ex::cmp(r(Rel::LtU, Rel::LtS), x, y)),
                    BinOp::Le => return Ok(Ex::cmp(r(Rel::LeU, Rel::LeS), x, y)),
                    BinOp::Gt => return Ok(Ex::cmp(r(Rel::GtU, Rel::GtS), x, y)),
                    BinOp::Ge => return Ok(Ex::cmp(r(Rel::GeU, Rel::GeS), x, y)),
                    BinOp::LAnd => return Ok(Ex::new(1, K::And(Box::new(x), Box::new(y)))),
                    BinOp::LOr => return Ok(Ex::new(1, K::Or(Box::new(x), Box::new(y)))),
                };
                Ex::bin(o, x, y)
            }
        })
    }
}
pub(crate) fn subst(t: &Ty, a: &[Ty]) -> Ty {
    let s = |v: &Vec<Ty>| Rc::new(v.iter().map(|t| subst(t, a)).collect::<Vec<_>>());
    match t {
        Ty::Param(i) => a[*i].clone(),
        Ty::Ptr(t) => Ty::Ptr(Rc::new(subst(t, a))),
        Ty::Lent(t, m) => Ty::Lent(Rc::new(subst(t, a)), *m),
        Ty::Slice(t, m) => Ty::Slice(Rc::new(subst(t, a)), *m),
        Ty::List(n, t) => Ty::List(*n, Rc::new(subst(t, a))),
        Ty::Arr(n, t) => Ty::Arr(*n, Rc::new(subst(t, a))),
        Ty::Fn(f) => Ty::Fn(Rc::new(FnTy { params: f.params.iter().map(|t| subst(t, a)).collect(), ret: subst(&f.ret, a) })),
        Ty::Struct(i, v) => Ty::Struct(*i, s(v)),
        Ty::Enum(i, v) => Ty::Enum(*i, s(v)),
        t => t.clone(),
    }
}
/// The last statement of the block leaves it for good.
fn leaves_at_end(b: &[Stmt]) -> bool {
    matches!(b.last(), Some(Stmt { k: SK::Return(_) | SK::Break(None) | SK::Continue, .. }))
}
/// Whether an index of this place is checked.
fn checked(e: &TE) -> bool {
    match &e.k {
        TEK::Index(b, i, _) => matches!(i.k, TEK::Check(..)) || checked(b),
        TEK::Field(b, _) | TEK::Deref(b) | TEK::Half(b, _) | TEK::Addr(b, _) => checked(b),
        TEK::Do(..) => true,
        _ => false,
    }
}
/// Whether only its checks make it more than a plain place.
fn level(e: &TE) -> bool {
    match &e.k {
        TEK::Index(b, i, _) => level(b) && match &i.k {
            TEK::Check(v, n, _) => !v.calls() && !n.calls(),
            _ => !i.calls(),
        },
        TEK::Field(b, _) | TEK::Deref(b) | TEK::Half(b, _) => level(b),
        _ => !e.calls(),
    }
}
fn made(k: TEK, ty: Ty, line: u32) -> TE {
    TE { k, ty, line }
}
/// i, which has to be less than n, or no more with `le`.
fn below(i: TE, n: TE, le: bool) -> TE {
    if matches!((&i.k, &n.k), (TEK::Int(i), TEK::Int(n)) if (0..n + le as i64).contains(i)) {
        return i;
    }
    let (ty, line) = (i.ty.clone(), i.line);
    made(TEK::Check(Box::new(i), Box::new(n), le), ty, line)
}
fn after(first: Vec<TS>, x: TE) -> TE {
    let (ty, line) = (x.ty.clone(), x.line);
    if first.is_empty() { x } else { TE { k: TEK::Do(first, Box::new(x)), ty, line } }
}
fn contains_var(t: &Ty) -> bool {
    match t {
        Ty::Var(_) => true,
        Ty::Struct(_, a) | Ty::Enum(_, a) => a.iter().any(contains_var),
        Ty::Ptr(t) | Ty::Lent(t, _) | Ty::Slice(t, _) | Ty::Arr(_, t) | Ty::List(_, t) => contains_var(t),
        Ty::Ref(_) => false,
        Ty::Fn(f) => f.params.iter().any(contains_var) || contains_var(&f.ret),
        _ => false,
    }
}
fn returns(b: &[TS]) -> bool {
    b.iter().any(|s| match s {
        TS::Return(_) | TS::Never | TS::Expr(TE { k: TEK::Panic(_), .. }) => true,
        TS::If(_, t, e) => returns(t) && returns(e),
        TS::Loop(_, stays) => *stays,
        TS::Steps(None, _, b, _) => !breaks(b),
        TS::Match(_, a, o, full) => a.iter().all(|x| returns(&x.1)) && (*full || returns(o)),
        TS::MatchE(_, a, o, full) => a.iter().all(|x| returns(&x.2)) && (*full || returns(o)),
        _ => false,
    })
}
/// Control does not get past the end of these, or they give this variable its value.
fn leaves(b: &[TS], v: Option<V>) -> bool {
    returns(b) || b.iter().any(|s| match s {
        TS::Break | TS::Continue => true,
        TS::Set(TE { k: TEK::Local(x), .. }, _) => v == Some(*x),
        TS::If(_, t, e) => leaves(t, v) && leaves(e, v),
        TS::Match(_, a, o, full) => a.iter().all(|x| leaves(&x.1, v)) && (*full || leaves(o, v)),
        TS::MatchE(_, a, o, full) => a.iter().all(|x| leaves(&x.2, v)) && (*full || leaves(o, v)),
        _ => false,
    })
}
fn breaks(b: &[TS]) -> bool {
    b.iter().any(|s| match s {
        TS::Break => true,
        TS::If(_, t, e) => breaks(t) || breaks(e),
        TS::Match(_, a, o, _) => a.iter().any(|x| breaks(&x.1)) || breaks(o),
        TS::MatchE(_, a, o, _) => a.iter().any(|x| breaks(&x.2)) || breaks(o),
        _ => false,
    })
}
/// Two numbers and what is done with them, before anything is cut off.
fn worked(op: BinOp, x: i64, y: i64) -> i64 {
    match op {
        BinOp::Add => x + y,
        BinOp::Sub => x - y,
        BinOp::Mul => x.saturating_mul(y),
        BinOp::Div => x / y,
        BinOp::Rem => x % y,
        BinOp::And => x & y,
        BinOp::Or => x | y,
        BinOp::Xor => x ^ y,
        BinOp::Shl => x << y,
        BinOp::Shr => x >> y,
        _ => unreachable!(),
    }
}
