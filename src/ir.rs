//! Typed tree after inference. Widths are 1 or 2 bytes; signedness lives in the operators.
pub type V = usize;
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Base {
    Global(usize),
    Local(V),
    Str(usize),
    Func(usize),
    /// A routine of the runtime.
    Help(&'static str),
}
/// Function numbers from here on, until the program is complete: a call through a value
/// whose kind is `Program::sigs[n - SIG]`; then the kinds follow the functions.
pub const SIG: usize = 1 << 24;
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Op { Add, Sub, Mul, DivU, DivS, RemU, RemS, And, Or, Xor, Shl, ShrU, ShrS }
impl Op {
    pub fn commutes(self) -> bool {
        matches!(self, Op::Add | Op::Mul | Op::And | Op::Or | Op::Xor)
    }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Rel { Eq, Ne, LtU, LeU, GtU, GeU, LtS, LeS, GtS, GeS }
impl Rel {
    /// The relation after swapping its operands.
    pub fn swap(self) -> Rel {
        use Rel::*;
        match self {
            Eq => Eq, Ne => Ne,
            LtU => GtU, LeU => GeU, GtU => LtU, GeU => LeU,
            LtS => GtS, LeS => GeS, GtS => LtS, GeS => LeS,
        }
    }
    pub fn not(self) -> Rel {
        use Rel::*;
        match self {
            Eq => Ne, Ne => Eq,
            LtU => GeU, LeU => GtU, GtU => LeU, GeU => LtU,
            LtS => GeS, LeS => GtS, GtS => LeS, GeS => LtS,
        }
    }
    pub fn unsigned(self) -> Rel {
        use Rel::*;
        match self { LtS => LtU, LeS => LeU, GtS => GtU, GeS => GeU, r => r }
    }
    pub fn holds(self, a: i32, b: i32, w: u8) -> bool {
        use Rel::*;
        let (sa, sb) = (sx(a, w), sx(b, w));
        match self {
            Eq => a == b, Ne => a != b,
            LtU => a < b, LeU => a <= b, GtU => a > b, GeU => a >= b,
            LtS => sa < sb, LeS => sa <= sb, GtS => sa > sb, GeS => sa >= sb,
        }
    }
}
pub fn sx(v: i32, w: u8) -> i32 {
    if w == 1 { v as u8 as i8 as i32 } else { v as u16 as i16 as i32 }
}
pub fn mask(v: i32, w: u8) -> i32 {
    if w == 1 { v & 0xff } else { v & 0xffff }
}
#[derive(Debug, Clone, PartialEq)]
pub struct Ex {
    pub w: u8,
    pub k: K,
}
#[derive(Debug, Clone, PartialEq)]
pub enum K {
    /// Always masked to the width.
    Int(i32),
    Local(V),
    Addr(Base, i32),
    Load(Box<Ex>),
    Bin(Op, Box<Ex>, Box<Ex>),
    Neg(Box<Ex>),
    Com(Box<Ex>),
    Zext(Box<Ex>),
    Sext(Box<Ex>),
    Lo(Box<Ex>),
    Hi(Box<Ex>),
    /// base + idx * scale; len is the number of elements, 0 when unknown.
    Elem { base: Box<Ex>, idx: Box<Ex>, signed: bool, scale: i32, len: u32 },
    /// Through a value the target comes last, then for a closure the place of its variables.
    Call(usize, Vec<Ex>),
    Cmp(Rel, Box<Ex>, Box<Ex>),
    And(Box<Ex>, Box<Ex>),
    Or(Box<Ex>, Box<Ex>),
    Not(Box<Ex>),
}
impl Ex {
    pub fn new(w: u8, k: K) -> Ex {
        Ex { w, k }
    }
    pub fn int(w: u8, v: i32) -> Ex {
        Ex { w, k: K::Int(mask(v, w)) }
    }
    pub fn local(w: u8, v: V) -> Ex {
        Ex { w, k: K::Local(v) }
    }
    pub fn bin(op: Op, a: Ex, b: Ex) -> Ex {
        Ex { w: a.w, k: K::Bin(op, Box::new(a), Box::new(b)) }
    }
    pub fn load(w: u8, a: Ex) -> Ex {
        Ex { w, k: K::Load(Box::new(a)) }
    }
    pub fn cmp(r: Rel, a: Ex, b: Ex) -> Ex {
        Ex { w: 1, k: K::Cmp(r, Box::new(a), Box::new(b)) }
    }
    pub fn as_int(&self) -> Option<i32> {
        if let K::Int(v) = self.k { Some(v) } else { None }
    }
    pub fn kids(&self) -> Vec<&Ex> {
        match &self.k {
            K::Int(_) | K::Local(_) | K::Addr(..) => vec![],
            K::Load(a) | K::Neg(a) | K::Com(a) | K::Zext(a) | K::Sext(a) | K::Lo(a) | K::Hi(a) | K::Not(a) => vec![a],
            K::Bin(_, a, b) | K::Cmp(_, a, b) | K::And(a, b) | K::Or(a, b) => vec![a, b],
            K::Elem { base, idx, .. } => vec![base, idx],
            K::Call(_, v) => v.iter().collect(),
        }
    }
    pub fn kids_mut(&mut self) -> Vec<&mut Ex> {
        match &mut self.k {
            K::Int(_) | K::Local(_) | K::Addr(..) => vec![],
            K::Load(a) | K::Neg(a) | K::Com(a) | K::Zext(a) | K::Sext(a) | K::Lo(a) | K::Hi(a) | K::Not(a) => vec![a],
            K::Bin(_, a, b) | K::Cmp(_, a, b) | K::And(a, b) | K::Or(a, b) => vec![a, b],
            K::Elem { base, idx, .. } => vec![base, idx],
            K::Call(_, v) => v.iter_mut().collect(),
        }
    }
    pub fn any(&self, f: &mut dyn FnMut(&Ex) -> bool) -> bool {
        f(self) || self.kids().into_iter().any(|k| k.any(f))
    }
    pub fn uses(&self, v: V) -> bool {
        self.any(&mut |e| matches!(e.k, K::Local(x) if x == v))
    }
    pub fn has_call(&self) -> bool {
        self.any(&mut |e| matches!(e.k, K::Call(..)))
    }
    /// Reads a device register: such a load is never cached, merged or dropped.
    pub fn has_io(&self) -> bool {
        self.any(&mut |e| matches!(&e.k, K::Load(a) if a.is_io()))
    }
    /// Nothing is missing when it is not worked out: no call, and nothing is read but from
    /// variables. Behind any other pointer there may be a device.
    pub fn idle(&self) -> bool {
        !self.any(&mut |e| match &e.k {
            K::Call(..) => true,
            K::Load(a) => !a.is_ours(),
            _ => false,
        })
    }
    /// The address of a variable of the program, or something in it.
    pub fn is_ours(&self) -> bool {
        match &self.k {
            K::Addr(..) => true,
            K::Bin(Op::Add | Op::Sub, a, b) => a.is_ours() || b.is_ours(),
            K::Elem { base, .. } => base.is_ours(),
            _ => false,
        }
    }
    /// An address made from a number in the source.
    pub fn is_io(&self) -> bool {
        match &self.k {
            K::Int(_) => true,
            K::Bin(Op::Add, a, b) => a.is_io() && b.is_io(),
            K::Elem { base, .. } => base.is_io(),
            _ => false,
        }
    }
    pub fn has_load(&self) -> bool {
        self.any(&mut |e| matches!(e.k, K::Load(_)))
    }
}
#[derive(Debug, Clone, PartialEq)]
pub enum S {
    Set(V, Ex),
    Store(Ex, Ex),
    Expr(Ex),
    If(Ex, Vec<S>, Vec<S>),
    Loop(Loop),
    /// Value, arms, the rest, and whether the arms cover every value that can occur.
    Switch(Ex, Vec<(Vec<i32>, Vec<S>)>, Vec<S>, bool),
    Break,
    Continue,
    Ret(Option<Ex>),
    /// Call that returns a tag (B) and a word (X), into two variables.
    CallE(usize, Vec<Ex>, V, V),
    /// The word is missing when the variant carries nothing.
    RetE(Ex, Option<Ex>),
    /// 32 bits in two variables, high and low word.
    Wide(W, V, V, Box<[Ex; 4]>),
}
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum W {
    /// (high, low) = (e0, e1) + or - (e2, e3)
    Add,
    Sub,
    /// The two variables themselves, by this many bits.
    Shl(u8),
    ShrU(u8),
    ShrS(u8),
}
#[derive(Debug, Clone, PartialEq)]
pub struct Loop {
    /// Tested before the first pass and, without `bot`, before every pass.
    pub top: Option<Ex>,
    pub body: Vec<S>,
    /// Runs after the body and on `continue`.
    pub step: Vec<S>,
    /// Tested after the step; the loop goes on while it holds.
    pub bot: Option<Ex>,
    /// Estimated passes, for the cost model.
    pub trips: f32,
    /// What they were taken for before they were known, or 0.
    pub guess: f32,
    /// Known passes of a counting loop and its variable.
    pub count: Option<(V, i32)>,
}
#[derive(Debug, Clone)]
pub struct Var {
    pub name: String,
    pub w: u8,
    pub ptr: bool,
    /// Bytes for arrays and structs, 0 for a scalar.
    pub agg: u32,
    pub addr_taken: bool,
    /// Every value it can hold in the loop body (first, last).
    pub range: Option<(i32, i32)>,
    pub ty: String,
}
#[derive(Debug, Clone)]
pub struct Func {
    pub name: String,
    pub params: Vec<V>,
    pub vars: Vec<Var>,
    pub ret_w: u8,
    pub ret_ptr: bool,
    /// The last parameter is where the outer variables of a closure are.
    pub env: bool,
    pub body: Vec<S>,
    /// Assembly text in place of the body.
    pub text: Option<std::rc::Rc<str>>,
}
/// What a call needs to know: width and pointer of each parameter, and the result.
#[derive(Debug, Clone, PartialEq)]
pub struct Sig {
    pub params: Vec<(u8, bool)>,
    pub ret_w: u8,
    pub ret_ptr: bool,
    pub env: bool,
}
#[derive(Debug, Clone)]
pub enum Datum {
    Byte(u8),
    /// Address of a string.
    Str(usize),
    Func(usize),
}
#[derive(Debug, Clone)]
pub struct Global {
    pub name: String,
    pub size: u32,
    pub init: Option<Vec<Datum>>,
}
#[derive(Debug, Clone, Default)]
pub struct Program {
    pub funcs: Vec<Func>,
    pub sigs: Vec<Sig>,
    pub globals: Vec<Global>,
    pub strs: Vec<Vec<u8>>,
    /// The functions that an interrupt calls: the word for it, and the full name.
    pub handlers: Vec<(String, String)>,
    /// What is allowed but may not be meant.
    pub notes: Vec<crate::Error>,
}
/// Visit every expression of a statement list.
pub fn each_ex(b: &[S], f: &mut dyn FnMut(&Ex)) {
    for s in b {
        match s {
            S::Set(_, e) | S::Expr(e) | S::Ret(Some(e)) => f(e),
            S::Store(a, e) => {
                f(a);
                f(e)
            }
            S::If(c, t, e) => {
                f(c);
                each_ex(t, f);
                each_ex(e, f)
            }
            S::Loop(l) => {
                if let Some(e) = &l.top {
                    f(e)
                }
                each_ex(&l.body, f);
                each_ex(&l.step, f);
                if let Some(e) = &l.bot {
                    f(e)
                }
            }
            S::Switch(e, arms, o, _) => {
                f(e);
                for (_, b) in arms {
                    each_ex(b, f)
                }
                each_ex(o, f)
            }
            S::CallE(_, a, ..) => a.iter().for_each(&mut *f),
            S::Wide(_, _, _, a) => a.iter().for_each(&mut *f),
            S::RetE(a, b) => {
                f(a);
                if let Some(b) = b {
                    f(b)
                }
            }
            S::Break | S::Continue | S::Ret(None) => (),
        }
    }
}
pub fn each_ex_mut(b: &mut [S], f: &mut dyn FnMut(&mut Ex)) {
    for s in b {
        match s {
            S::Set(_, e) | S::Expr(e) | S::Ret(Some(e)) => f(e),
            S::Store(a, e) => {
                f(a);
                f(e)
            }
            S::If(c, t, e) => {
                f(c);
                each_ex_mut(t, f);
                each_ex_mut(e, f)
            }
            S::Loop(l) => {
                if let Some(e) = &mut l.top {
                    f(e)
                }
                each_ex_mut(&mut l.body, f);
                each_ex_mut(&mut l.step, f);
                if let Some(e) = &mut l.bot {
                    f(e)
                }
            }
            S::Switch(e, arms, o, _) => {
                f(e);
                for (_, b) in arms {
                    each_ex_mut(b, f)
                }
                each_ex_mut(o, f)
            }
            S::CallE(_, a, ..) => a.iter_mut().for_each(&mut *f),
            S::Wide(_, _, _, a) => a.iter_mut().for_each(&mut *f),
            S::RetE(a, b) => {
                f(a);
                if let Some(b) = b {
                    f(b)
                }
            }
            S::Break | S::Continue | S::Ret(None) => (),
        }
    }
}
/// Visit every statement, outer first.
pub fn each_s(b: &[S], f: &mut dyn FnMut(&S)) {
    for s in b {
        f(s);
        match s {
            S::If(_, t, e) => {
                each_s(t, f);
                each_s(e, f)
            }
            S::Loop(l) => {
                each_s(&l.body, f);
                each_s(&l.step, f)
            }
            S::Switch(_, arms, o, _) => {
                for (_, b) in arms {
                    each_s(b, f)
                }
                each_s(o, f)
            }
            _ => (),
        }
    }
}

pub fn each_s_mut(b: &mut [S], f: &mut dyn FnMut(&mut S)) {
    for s in b {
        f(s);
        match s {
            S::If(_, t, e) => {
                each_s_mut(t, f);
                each_s_mut(e, f)
            }
            S::Loop(l) => {
                each_s_mut(&mut l.body, f);
                each_s_mut(&mut l.step, f)
            }
            S::Switch(_, arms, o, _) => {
                for (_, b) in arms {
                    each_s_mut(b, f)
                }
                each_s_mut(o, f)
            }
            _ => (),
        }
    }
}
/// Drop the variables that nothing uses and number the rest again.
pub fn tidy(f: &mut Func) {
    fn ex(e: &mut Ex, g: &mut dyn FnMut(&mut V)) {
        match &mut e.k {
            K::Local(v) | K::Addr(Base::Local(v), _) => g(v),
            _ => (),
        }
        for k in e.kids_mut() {
            ex(k, g)
        }
    }
    let all = |f: &mut Func, g: &mut dyn FnMut(&mut V)| {
        f.params.iter_mut().for_each(&mut *g);
        each_ex_mut(&mut f.body, &mut |e| ex(e, g));
        each_s_mut(&mut f.body, &mut |s| match s {
            S::Set(v, _) => g(v),
            S::CallE(_, _, a, b) | S::Wide(_, a, b, _) => {
                g(a);
                g(b)
            }
            S::Loop(l) => {
                if let Some(c) = &mut l.count {
                    g(&mut c.0)
                }
            }
            _ => (),
        })
    };
    let mut used = vec![false; f.vars.len()];
    all(f, &mut |v| used[*v] = true);
    let mut n = 0;
    let to: Vec<V> = used.iter().map(|u| {
        n += *u as usize;
        n.wrapping_sub(1)
    }).collect();
    all(f, &mut |v| *v = to[*v]);
    let mut it = used.iter();
    f.vars.retain(|_| *it.next().unwrap())
}
