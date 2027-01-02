#[derive(Debug, Clone)]
pub struct Expr {
    pub k: EK,
    pub line: u32,
}
impl Expr {
    /// The name of a value in a pattern, whether it is only lent, and whether it is `mut`.
    pub fn named(&self) -> Option<(&str, Lend, bool)> {
        let (e, lent, change) = match &self.k {
            EK::Ref(e, change) => (&**e, if *change { Lend::Write } else { Lend::Read }, false),
            EK::Mut(e) => (&**e, Lend::No, true),
            _ => (self, Lend::No, false),
        };
        if let EK::Name(n) = &e.k { Some((n, lent, change)) } else { None }
    }
    /// Whether this pattern lends something.
    pub fn lends(&self) -> bool {
        matches!(&self.k, EK::Call(_, a) | EK::Variant(_, _, a) if a.iter().any(|a| matches!(a.k, EK::Ref(..))))
    }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinOp {
    Add, Sub, Mul, Div, Rem, And, Or, Xor, Shl, Shr,
    Eq, Ne, Lt, Le, Gt, Ge, LAnd, LOr,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnOp { Neg, Not, LNot }
/// How a parameter gets its value: its own, or the caller's variable for reading or changing.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Lend { No, Read, Write }
#[derive(Debug, Clone)]
pub enum EK {
    Int(i64),
    Bool(bool),
    Str(Vec<u8>),
    Name(String),
    Un(UnOp, Box<Expr>),
    Bin(BinOp, Box<Expr>, Box<Expr>),
    Call(String, Vec<Expr>),
    Index(Box<Expr>, Box<Expr>),
    /// a[lo..hi], both ends optional.
    Slice(Box<Expr>, Option<Box<Expr>>, Option<Box<Expr>>),
    Field(Box<Expr>, String),
    Deref(Box<Expr>),
    /// print("..{x}.."), or format(&buf, "..{x}.."): texts, and values with their shape.
    Print(Option<Box<Expr>>, Vec<(Expr, Option<i64>)>),
    /// x?: the value in it; without one, back to the caller, with this text as an Error.
    Try(Box<Expr>, Option<Vec<u8>>),
    Addr(Box<Expr>),
    /// `&mut n`, which stands only in a pattern.
    AddrMut(Box<Expr>),
    /// ref n, or ref mut n: a name in a pattern that stands for what is there.
    Ref(Box<Expr>, bool),
    /// mut n: a name in a pattern for a copy that changes.
    Mut(Box<Expr>),
    As(Box<Expr>, TyE),
    /// new Variant(values), new Struct(values)
    New(Box<Expr>),
    SizeOf(TyE),
    /// Enum.Variant(values)
    Variant(String, String, Vec<Expr>),
    /// Call of a value: table[i](x), (s.f)(x)
    CallP(Box<Expr>, Vec<Expr>),
    /// |x, y| ...; the bool tells that the body is one expression.
    Closure(Vec<Pat>, Block, bool),
    /// (a..b), where a chain starts.
    Range(Box<Expr>, Box<Expr>),
    /// let Some(p) = x, in the condition of if or while.
    Let(Box<Expr>, Box<Expr>),
    /// unsafe { value }
    Unsafe(Box<Expr>),
    /// An if, a match, a block or a loop that is a value.
    Stmt(Box<Stmt>),
    /// The initial value of a global, or [] for an empty list.
    List(Vec<Expr>),
}
/// A name for a value, or names for its parts: (i, x).
#[derive(Debug, Clone)]
pub enum Pat {
    Name(String),
    /// mut n
    Mut(String),
    Both(Vec<Pat>),
}
impl Pat {
    pub fn names(&self) -> Vec<String> {
        match self {
            Pat::Name(n) | Pat::Mut(n) => vec![n.clone()],
            Pat::Both(v) => v.iter().flat_map(Pat::names).collect(),
        }
    }
}
#[derive(Debug, Clone)]
pub struct TyE {
    pub k: TK,
    pub line: u32,
}
#[derive(Debug, Clone)]
pub enum TK {
    Name(String),
    /// Name<types>
    Gen(String, Vec<TyE>),
    Ptr(Box<TyE>),
    /// &T, or &mut T with true.
    Lent(Box<TyE>, bool),
    /// Shared<T>: leads to a node, which `new` has made. It is a `Gen` until the names are known.
    Ref(Box<TyE>),
    Arr(Box<Expr>, Box<TyE>),
    /// []T, and [..N]T: up to N elements in place.
    /// The bool: []mut T.
    Slice(Box<TyE>, bool),
    List(Box<Expr>, Box<TyE>),
    /// Parameters (with how they are lent) and result.
    Fn(Vec<(TyE, Lend)>, Option<Box<TyE>>),
}
pub const GOES_ON: &str = "this looks like it goes on with the line before; put the operator at the end of that line, or let go of its value with let _ = in front";
#[derive(Debug, Clone)]
pub struct Stmt {
    pub k: SK,
    pub line: u32,
    /// The line behind it, if that starts with what could go on with this one.
    pub on: Option<u32>,
}
pub type Block = Vec<Stmt>;
#[derive(Debug, Clone)]
pub enum SK {
    Var { name: String, mutable: bool, ty: Option<TyE>, init: Option<Expr> },
    /// let Name(a, _, b) = value
    Take { mutable: bool, name: String, parts: Vec<Expr>, init: Expr },
    /// let Some(p) = value else { ... }
    LetElse { mutable: bool, pat: Expr, init: Expr, other: Block },
    Assign(Expr, Option<BinOp>, Expr),
    Expr(Expr),
    If(Expr, Block, Block),
    While(Expr, Block),
    Loop(Block),
    For { var: String, lo: Expr, hi: Expr, body: Block },
    Each { var: String, by_ref: Lend, arr: Expr, body: Block },
    /// for (i, x) in chain
    Chain { pat: Pat, over: Expr, body: Block },
    Match(Expr, Vec<(Vec<Expr>, Block)>, Option<Block>),
    /// With the value of its loop, if that is one.
    Break(Option<Expr>),
    Continue,
    Return(Option<Expr>),
    Block(Block),
    /// unsafe { ... }: where pointers are followed and what is marked `unsafe` is used.
    Unsafe(Block),
    /// atomic { ... }: no interrupt comes in between. Only there an `atomic var` is used.
    Atomic(Block),
}
#[derive(Debug, Clone)]
pub struct Func {
    /// Written `unsafe fn`: only `unsafe { }` may use it.
    pub bare: bool,
    /// Written `interrupt fn`: an interrupt may call it, or is what calls it (`handler`).
    pub interrupt: bool,
    /// What the program starts with: `main`, and what is around it when that gives a `Result`. Only the
    /// system calls it, so what it gets is there until the end.
    pub root: bool,
    pub name: String,
    /// Name, type, whether the caller only lends it (`&T`, `&mut T`), and whether it is `mut`.
    pub params: Vec<(String, TyE, Lend, bool)>,
    pub ret: Option<TyE>,
    /// `from a`: parameters whose memory the result leads into; `static`: none of them.
    pub from: Option<Vec<(String, u32)>>,
    /// `-> !`: it does not come back.
    pub never: bool,
    pub body: Block,
    /// `extern fn`: its assembly text, from the .s file next to this one.
    pub text: Option<std::rc::Rc<str>>,
    pub line: u32,
    pub end_line: u32,
}
impl Func {
    /// The interrupt that calls this one: then it is called by nobody else.
    pub fn handler(&self) -> Option<&str> {
        let n = self.name.rsplit('.').next().unwrap();
        (self.interrupt && HANDLERS.contains(&n)).then_some(n)
    }
}
/// The names of those that an interrupt calls.
pub const HANDLERS: [&str; 2] = ["irq", "firq"];
/// An item of a file.
#[derive(Debug, Clone)]
pub struct Top {
    pub item: Item,
    pub public: bool,
    /// Set when the files are joined.
    pub module: usize,
    pub file: std::rc::Rc<str>,
    /// In a file that comes with ku, and nobody uses it: what is wrong with it does not matter.
    pub idle: bool,
}
/// Where the memory of a node comes from, or what goes with a value of an own struct.
#[derive(Debug, Clone)]
pub struct Room {
    pub name: String,
    /// It is the variable of an arena; otherwise an unsafe function.
    pub arena: bool,
    pub line: u32,
}
#[derive(Debug, Clone)]
pub enum Item {
    Func(Func),
    /// `atomic`: shared with interrupts.
    Global { name: String, mutable: bool, atomic: bool, ty: Option<TyE>, init: Option<Expr>, line: u32 },
    Const { name: String, ty: Option<TyE>, val: Expr, line: u32 },
    Struct { name: String, own: bool, params: Vec<String>, fields: Vec<(String, TyE)>, drop: Option<(String, u32)>, next: Option<(String, u32)>, room: Option<Room>, line: u32 },
    /// `common`: fields that all variants have, before their own values. `room`: what gives the
    /// memory for a node.
    Enum { name: String, params: Vec<String>, common: Vec<(String, TyE)>, variants: Vec<(String, Vec<TyE>, u32)>, room: Option<Room>, line: u32 },
}
