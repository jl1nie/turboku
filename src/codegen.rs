//! From trees to instructions.
//!
//! Values are computed in B (bytes) or D (words); X is the scratch address register and
//! up to two word variables live in Y and U. The generator remembers which expressions
//! the registers hold, also across branches, and drops loads that would repeat them.
//! For every function it tries a number of register assignments and loop rewrites, and
//! keeps the one with the lowest estimated cost.
use crate::asm::{Arg, Ins, R, Sym, estimate};
use crate::ir::*;
use crate::opt;
use crate::peephole;
use std::collections::HashMap;

/// Putting functions into their callers.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Inline {
    Off,
    /// Only small ones, such as those that give what they are given another type. With a large
    /// `size` that makes a program smaller, and it takes little time.
    Small,
    /// Where a trial says that it pays.
    Pays,
    /// Wherever it is possible; for tests.
    All,
}
#[derive(Debug, Clone)]
pub struct Options {
    /// Where the program goes, if not where its target says.
    pub org: Option<u16>,
    /// Weight of one byte of code against one estimated cycle.
    pub size: f32,
    /// Try register assignments and loop rewrites.
    pub search: bool,
    /// How long the search may go on; about instructions times attempts.
    pub effort: usize,
    /// Only to see what a change is worth.
    pub trial: bool,
    pub inline: Inline,
    pub range: Range,
}
/// Which checks of indexes stay in the program.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum Range {
    /// Those that may fail as far as is known.
    #[default]
    Open,
    /// All, to see whether the others really never fail.
    All,
    None,
}
impl Default for Options {
    fn default() -> Self {
        Options { org: None, size: 4.0, search: true, effort: 200_000, trial: false, inline: Inline::Pays, range: Range::Open }
    }
}
/// What the caller and the callee agree on.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Pass { B, D, X, Stack, Target, Env }
#[derive(Debug, Clone)]
pub struct Abi {
    pub args: Vec<(u8, Pass)>,
    pub ret_w: u8,
    pub ret_ptr: bool,
}
/// The first number goes in B or D, the first pointer (or second word) in X, the rest on the stack.
pub fn abi(f: &Func) -> Abi {
    let mut a = kinds(&f.params[..f.params.len() - f.env as usize].iter().map(|v| (f.vars[*v].w, f.vars[*v].ptr)).collect::<Vec<_>>());
    if f.env {
        a.push((2, Pass::Env))
    }
    Abi { args: a, ret_w: f.ret_w, ret_ptr: f.ret_ptr }
}
/// Calls through a value: the same places, then the target and the place of outer variables.
pub fn abi_of(s: &Sig) -> Abi {
    let mut a = kinds(&s.params);
    a.push((2, Pass::Target));
    if s.env {
        a.push((2, Pass::Env))
    }
    Abi { args: a, ret_w: s.ret_w, ret_ptr: s.ret_ptr }
}
fn kinds(params: &[(u8, bool)]) -> Vec<(u8, Pass)> {
    let (mut acc, mut x) = (false, false);
    let mut args = Vec::new();
    // Pointers claim X first.
    let ptr = params.iter().position(|p| p.1);
    for (v, q) in params.iter().enumerate() {
        let p = if Some(v) == ptr {
            x = true;
            Pass::X
        } else if !acc {
            acc = true;
            if q.0 == 1 { Pass::B } else { Pass::D }
        } else if q.0 == 2 && !x && ptr.is_none() {
            x = true;
            Pass::X
        } else {
            Pass::Stack
        };
        args.push((q.0, p))
    }
    args
}
#[derive(Debug, Clone, Default, PartialEq)]
struct Facts {
    d: Vec<Ex>,
    b: Vec<Ex>,
    x: Vec<Ex>,
    a_zero: bool,
}
impl Facts {
    fn meet(&mut self, o: &Facts) {
        self.d.retain(|e| o.d.contains(e));
        self.b.retain(|e| o.has_b(e));
        self.x.retain(|e| o.x.contains(e));
        self.a_zero &= o.a_zero
    }
    fn within(&self, o: &Facts) -> bool {
        self.d.iter().all(|e| o.d.contains(e)) && self.b.iter().all(|e| o.has_b(e)) && self.x.iter().all(|e| o.x.contains(e)) && (!self.a_zero || o.a_zero)
    }
    fn has_b(&self, e: &Ex) -> bool {
        self.b.contains(e) || matches!(&e.k, K::Lo(z) if self.d.contains(z))
    }
    fn all(&mut self, f: &mut dyn FnMut(&Ex) -> bool) {
        self.d.retain(|e| f(e));
        self.b.retain(|e| f(e));
        self.x.retain(|e| f(e))
    }
}
/// Function body before slots get their addresses.
#[derive(Debug, Clone)]
pub struct Code {
    pub ins: Vec<Ins>,
    pub slots: Vec<Slot>,
    pub cost: f32,
}
#[derive(Debug, Clone)]
pub struct Slot {
    pub size: u32,
    /// Its address escapes, so memory accesses may touch it.
    pub taken: bool,
    /// Passed on the stack: offset above the return address.
    pub param: Option<i32>,
    /// Variable name, for listings.
    pub name: String,
}
#[derive(Clone)]
struct Snap {
    n: usize,
    f: Option<Facts>,
    nz: Option<(u8, bool)>,
    push: i32,
    labels: usize,
    temps: Vec<usize>,
    slots: usize,
    at: HashMap<usize, Option<Facts>>,
}
struct Gen<'a> {
    p: &'a Program,
    abis: &'a [Abi],
    vars: &'a [Var],
    loc: Vec<Option<R>>,
    ins: Vec<Ins>,
    slots: Vec<Slot>,
    f: Option<Facts>,
    /// Flags show the sign and zero of the accumulator (width, overflow is clear).
    nz: Option<(u8, bool)>,
    push: i32,
    labels: usize,
    /// Free temporaries.
    temps: Vec<usize>,
    at: HashMap<usize, Option<Facts>>,
    w: f32,
    /// break and continue targets
    lp: Vec<(usize, usize)>,
    tables: Vec<(usize, Vec<usize>)>,
    depth: u32,
    /// How often `best` was asked for the expression at hand.
    tried: u32,
    small: bool,
    ret: Abi,
}

pub fn function(p: &Program, abis: &[Abi], n: usize, o: &Options) -> Code {
    tuned(p, abis, n, o).0
}
/// Also gives the body with the loop rewrites that paid.
pub fn tuned(p: &Program, abis: &[Abi], n: usize, o: &Options) -> (Code, Func) {
    let mut f = p.funcs[n].clone();
    opt::map_body(&mut f.body, &mut opt::simplify);
    opt::fold_ifs(&mut f.body);
    if !o.search {
        let y: Vec<_> = pinned(&f, abis).0.into_iter().map(|v| (v, R::Y)).collect();
        return (build(p, abis, &opt::share(&f), &y, &abis[n], o), f);
    }
    let mut best = assign(p, abis, &f, &abis[n], o);
    // Take loop rewrites one at a time, as long as they pay. Large functions get fewer tries.
    let mut tries = o.effort / (best.ins.len() + 20);
    let once = if o.trial { 3 } else { 18 };
    while tries > 0 {
        let mut win = None;
        for c in opt::changes(&f) {
            if tries < once {
                tries = 0;
                break;
            }
            tries -= once;
            let Some(g) = opt::apply(&f, &c) else { continue };
            let code = assign(p, abis, &g, &abis[n], o);
            let bar = win.as_ref().map_or(best.cost, |(k, _): &(Code, Func)| k.cost);
            if code.cost < bar - 0.01 {
                win = Some((code, g));
                continue;
            }
            // A pointer may pay only together with a new way to end the loop.
            for c2 in opt::changes(&g) {
                if matches!(c2, opt::Change::Down(_) | opt::Change::EndPtr(_))
                    && let Some(h) = opt::apply(&g, &c2)
                    && tries >= once
                {
                    tries -= once;
                    let code = assign(p, abis, &h, &abis[n], o);
                    let bar = win.as_ref().map_or(best.cost, |(k, _): &(Code, Func)| k.cost);
                    if code.cost < bar - 0.01 {
                        win = Some((code, h))
                    }
                }
            }
        }
        let Some((c, g)) = win else { break };
        best = c;
        f = g
    }
    (best, f)
}
/// How every function of the program is called; calls through values follow.
pub fn abis(p: &Program) -> Vec<Abi> {
    p.funcs.iter().map(abi).chain(p.sigs.iter().map(abi_of)).collect()
}
/// Estimated cycles of one run, with those of the functions it calls, and bytes.
pub fn measure(p: &Program, abis: &[Abi], n: usize, o: &Options, cyc: &[(f32, f32)]) -> (f32, f32) {
    let c = function(p, abis, n, o);
    let (mut t, mut b) = (peephole::frame_cost(&c, 0.0), 0.0);
    b += peephole::frame_cost(&c, 1.0) - t;
    for i in &c.ins {
        let (cy, by) = estimate(i);
        t += i.w * cy;
        b += by as f32;
        match &i.arg {
            Arg::To(Sym::Func(f)) => t += i.w * cyc[*f].0,
            // A function that is handed on is called there, how often is unknown.
            Arg::ImmSym(Sym::Func(f), _) => t += 10.0 * i.w * cyc[*f].0,
            _ => (),
        }
    }
    (t, b)
}
/// Y holds the place of a closure's outer variables: inside it, and where closures are called.
/// Gives the variable that stays there and whether Y is taken at all.
fn pinned(f: &Func, abis: &[Abi]) -> (Option<V>, bool) {
    let mut envs: Vec<V> = Vec::new();
    let mut other = false;
    let mut add = |f: usize, a: &[Ex]| {
        if abis[f].args.last().is_some_and(|p| p.1 == Pass::Env) {
            match a.last() {
                Some(Ex { k: K::Local(v), .. }) if envs.contains(v) => (),
                Some(Ex { k: K::Local(v), .. }) => envs.push(*v),
                _ => other = true,
            }
        }
    };
    each_ex(&f.body, &mut |e| {
        e.any(&mut |e| {
            if let K::Call(f, a) = &e.k {
                add(*f, a)
            }
            false
        });
    });
    each_s(&f.body, &mut |s| {
        if let S::CallE(f, a, ..) = s {
            add(*f, a)
        }
    });
    match (&envs[..], f.env) {
        ([], false) => (None, other),
        // Another closure called in here gets its own place in Y.
        ([], true) if !other => (f.params.last().copied(), true),
        // Set once, so it can stay in the register.
        ([v], false) if !other && f.params.contains(v) => (Some(*v), true),
        _ => (None, true),
    }
}
/// Try variables in Y and U.
fn assign(p: &Program, abis: &[Abi], f: &Func, me: &Abi, o: &Options) -> Code {
    let f = &opt::share(f);
    let mut use_: Vec<(f32, V)> = Vec::new();
    // Halves of 32-bit results are used byte by byte.
    let mut halves = vec![false; f.vars.len()];
    each_s(&f.body, &mut |s| {
        if let S::Wide(_, h, l, _) = s {
            (halves[*h], halves[*l]) = (true, true)
        }
    });
    for (v, x) in f.vars.iter().enumerate() {
        if x.w == 2 && !x.addr_taken && !halves[v] {
            let n = weight(&f.body, v, 1.0) * if x.ptr { 2.0 } else { 1.0 };
            if n > 0.0 {
                use_.push((n, v))
            }
        }
    }
    use_.sort_by(|a, b| b.0.total_cmp(&a.0));
    let (y, taken) = pinned(f, abis);
    let c: Vec<V> = use_.iter().map(|x| x.1).filter(|v| Some(*v) != y).take(5).collect();
    let y: Vec<(V, R)> = y.into_iter().map(|v| (v, R::Y)).collect();
    let mut best = build(p, abis, f, &y, me, o);
    if o.trial {
        // The most used ones.
        let mut r = y;
        for (v, k) in c.iter().zip([R::U, R::Y]).take(2 - taken as usize) {
            r.push((*v, k));
            let k = build(p, abis, f, &r, me, o);
            if k.cost < best.cost {
                best = k
            }
        }
        return best;
    }
    let mut single = Vec::new();
    // U first: its instructions are a byte shorter.
    for &v in &c {
        let k = build(p, abis, f, &[&[(v, R::U)][..], &y].concat(), me, o);
        single.push((k.cost, v));
        if k.cost < best.cost {
            best = k
        }
    }
    if taken {
        return best;
    }
    single.sort_by(|a, b| a.0.total_cmp(&b.0));
    let c: Vec<V> = single.iter().take(4).map(|x| x.1).collect();
    for &a in &c {
        for &b in &c {
            if a != b {
                let k = build(p, abis, f, &[(a, R::U), (b, R::Y)], me, o);
                if k.cost < best.cost {
                    best = k
                }
            }
        }
    }
    best
}
fn weight(b: &[S], v: V, w: f32) -> f32 {
    let n = |e: &Ex| {
        let mut n = 0.0;
        e.any(&mut |x| {
            if x.k == K::Local(v) {
                n += 1.0
            }
            false
        });
        n
    };
    let mut t = 0.0;
    for s in b {
        t += match s {
            S::Set(x, e) => w * (n(e) + (*x == v) as i32 as f32),
            S::Expr(e) | S::Ret(Some(e)) => w * n(e),
            S::Store(a, e) => w * (n(a) + n(e)),
            S::If(c, a, e) => w * n(c) + weight(a, v, w) + weight(e, v, w),
            S::Loop(l) => {
                let w2 = w * l.trips;
                l.top.iter().chain(&l.bot).map(|e| w2 * n(e)).sum::<f32>() + weight(&l.body, v, w2) + weight(&l.step, v, w2)
            }
            S::Switch(e, a, o, _) => w * n(e) + a.iter().map(|x| weight(&x.1, v, w)).sum::<f32>() + weight(o, v, w),
            S::CallE(_, a, t, x) => w * (a.iter().map(n).sum::<f32>() + (*t == v || *x == v) as i32 as f32),
            S::RetE(a, b) => w * (n(a) + b.as_ref().map_or(0.0, n)),
            _ => 0.0,
        }
    }
    t
}
fn build(p: &Program, abis: &[Abi], f: &Func, regs: &[(V, R)], me: &Abi, o: &Options) -> Code {
    let mut f = f.clone();
    let vars = f.vars.clone();
    opt::map_body(&mut f.body, &mut |e| opt::finish(e, &vars));
    let mut g = Gen {
        p, abis, vars: &f.vars, loc: vec![None; f.vars.len()], ins: vec![], slots: vec![],
        f: Some(Facts::default()), nz: None, push: 0, labels: 0, temps: vec![], at: HashMap::new(),
        w: 1.0, lp: vec![], tables: vec![], depth: 0, tried: 0, small: o.size >= 20.0, ret: me.clone(),
    };
    for (v, r) in regs {
        g.loc[*v] = Some(*r)
    }
    for x in &f.vars {
        g.slots.push(Slot { size: if x.agg != 0 { x.agg } else { x.w as u32 }, taken: x.addr_taken || x.agg != 0, param: None, name: x.name.clone() })
    }
    g.emit("enter", Arg::No);
    // Stack arguments lie above the return address in order.
    let mut off = 0;
    for (v, (w, p)) in f.params.iter().zip(&me.args) {
        if *p == Pass::Stack {
            g.slots[*v].param = Some(off);
            off += *w as i32
        }
    }
    let has = |p: Pass| f.params.iter().zip(&me.args).find(|x| x.1.1 == p).map(|x| *x.0);
    let (acc, x) = (has(Pass::D).or(has(Pass::B)), has(Pass::X));
    if let Some(v) = acc {
        let e = Ex::local(f.vars[v].w, v);
        if e.w == 2 { g.fx().d.push(e) } else { g.fx().b.push(e) }
    }
    if let Some(v) = x {
        g.fx().x.push(Ex::local(2, v))
    }
    if let Some(v) = acc {
        g.save_param(v)
    }
    if let Some(v) = x {
        g.save_param(v)
    }
    if let Some(v) = has(Pass::Env)
        && g.loc[v] != Some(R::Y)
    {
        match g.loc[v] {
            Some(_) => g.emit("tfr", Arg::Pair(R::Y, R::U)),
            None => g.emit("sty", Arg::Slot(v, 0)),
        }
    }
    for (v, (_, p)) in f.params.iter().zip(&me.args) {
        if *p == Pass::Stack
            && let Some(r) = g.loc[*v]
        {
            g.emit(if r == R::Y { "ldy" } else { "ldu" }, Arg::Slot(*v, 0))
        }
    }
    g.block(&f.body);
    if g.f.is_some() {
        g.ret()
    }
    for (l, t) in std::mem::take(&mut g.tables) {
        g.ins.push(Ins::label(l));
        for x in t {
            let mut i = Ins::new("fdb", Arg::To(Sym::Label(x)));
            i.w = 0.0;
            g.ins.push(i)
        }
    }
    let mut c = Code { ins: g.ins, slots: g.slots, cost: 0.0 };
    peephole::run(&mut c);
    c.cost = c.ins.iter().map(|i| {
        let (cy, by) = estimate(i);
        // A branch usually goes on or loops; both cost the same on a 6809.
        i.w * cy + by as f32 * o.size
    }).sum::<f32>()
        + peephole::frame_cost(&c, o.size);
    c
}
fn ld(r: R) -> &'static str {
    match r { R::A => "lda", R::B => "ldb", R::D => "ldd", R::X => "ldx", R::Y => "ldy", R::U => "ldu", _ => unreachable!() }
}
fn st(r: R) -> &'static str {
    match r { R::A => "sta", R::B => "stb", R::D => "std", R::X => "stx", R::Y => "sty", R::U => "stu", _ => unreachable!() }
}
fn lea(r: R) -> &'static str {
    match r { R::X => "leax", R::Y => "leay", _ => "leau" }
}
fn cmp(r: R) -> &'static str {
    match r { R::X => "cmpx", R::Y => "cmpy", R::U => "cmpu", R::D => "cmpd", _ => "cmpb" }
}
fn split(a: &Ex) -> (&Ex, i32) {
    if let K::Bin(Op::Add, b, c) = &a.k
        && let Some(c) = c.as_int()
    {
        return (b, sx(c, 2));
    }
    (a, 0)
}
/// The object an address lies in, when it can be told.
fn root(a: &Ex) -> Option<(Base, Option<i32>)> {
    match &a.k {
        K::Addr(b, o) => Some((*b, Some(*o))),
        K::Bin(Op::Add, a, c) => root(a).map(|(b, o)| (b, o.and_then(|o| c.as_int().map(|c| o + sx(c, 2))))),
        K::Elem { base, .. } => root(base).map(|r| (r.0, None)),
        _ => None,
    }
}
impl Gen<'_> {
    fn fx(&mut self) -> &mut Facts {
        self.f.get_or_insert_with(Facts::default)
    }
    fn facts(&self) -> Facts {
        self.f.clone().unwrap_or_default()
    }
    fn emit(&mut self, op: &'static str, arg: Arg) {
        if self.f.is_none() {
            return;
        }
        let mut i = Ins::new(op, arg);
        i.w = self.w;
        i.push = self.push;
        let e = crate::asm::fx(&i);
        let f = self.f.as_mut().unwrap();
        use crate::asm as a;
        if e.defs & a::A != 0 {
            f.d.clear();
            f.a_zero = op == "clra"
        }
        if e.defs & a::B != 0 {
            f.d.clear();
            f.b.clear()
        }
        if e.defs & a::X != 0 {
            f.x.clear()
        }
        // Flags.
        let v0 = op.starts_with("ld") || op.starts_with("st") || op.starts_with("and") || op.starts_with("or") || op.starts_with("eor") || op.starts_with("tst");
        if e.defs & (a::A | a::B) != 0 || e.defs & a::NZV != 0 {
            self.nz = match op {
                "ldd" | "std" => Some((2, true)),
                "addd" | "subd" => Some((2, false)),
                "ldb" | "stb" | "andb" | "orb" | "eorb" | "tstb" => Some((1, v0)),
                "addb" | "subb" | "decb" | "incb" | "negb" | "aslb" | "asrb" | "lsrb" | "comb" | "rorb" => Some((1, false)),
                _ => None,
            }
        }
        self.ins.push(i)
    }
    fn snap(&self) -> Snap {
        Snap {
            n: self.ins.len(), f: self.f.clone(), nz: self.nz, push: self.push, labels: self.labels,
            temps: self.temps.clone(), slots: self.slots.len(), at: self.at.clone(),
        }
    }
    fn back(&mut self, s: &Snap) {
        self.ins.truncate(s.n);
        self.f = s.f.clone();
        self.nz = s.nz;
        self.push = s.push;
        self.labels = s.labels;
        self.temps = s.temps.clone();
        self.slots.truncate(s.slots);
        self.at = s.at.clone()
    }
    fn cost_since(&self, n: usize) -> f32 {
        self.ins[n..].iter().map(|i| {
            let (c, b) = estimate(i);
            // Reading a variable back may keep a store alive that could go.
            let read = if i.op.starts_with("ld") && matches!(i.arg, Arg::Slot(..)) { 1.5 } else { 0.0 };
            c + read + b as f32 * if self.small { 8.0 } else { 0.3 }
        }).sum()
    }
    /// Run the alternatives, keep the cheapest that works.
    fn best(&mut self, alts: &[&dyn Fn(&mut Self) -> bool]) -> bool {
        let s = self.snap();
        let mut win: Option<(f32, Vec<Ins>, Snap, Vec<Slot>)> = None;
        self.tried = if self.depth == 0 { 1 } else { self.tried + 1 };
        self.depth += 1;
        for a in alts {
            if (self.depth > 3 || self.hurry()) && win.is_some() {
                break;
            }
            if a(self) {
                let c = self.cost_since(s.n);
                if win.as_ref().is_none_or(|w| c < w.0) {
                    win = Some((c, self.ins.split_off(s.n), self.snap(), self.slots.split_off(s.slots)))
                }
            }
            self.back(&s)
        }
        self.depth -= 1;
        let Some((_, ins, e, slots)) = win else { return false };
        self.ins.extend(ins);
        self.slots.extend(slots);
        self.f = e.f;
        self.nz = e.nz;
        self.push = e.push;
        self.labels = e.labels;
        self.temps = e.temps;
        self.at = e.at;
        true
    }
    /// Who tries out everything needs twice as long with each term of a long sum. After so many the first that works will do,
    /// and nothing is tried that may not.
    fn hurry(&self) -> bool { self.depth > 0 && self.tried > 4000 }
    /// Whether `operand(b)` can work after computing `a`; a cheap look before trying.
    fn plain(&self, b: &Ex, a: &Ex) -> bool {
        match &b.k {
            K::Int(_) | K::Addr(..) | K::Local(_) => true,
            K::Lo(z) | K::Hi(z) => matches!(z.k, K::Local(_)),
            _ if self.hurry() => false,
            K::Zext(z) => self.plain(z, a),
            K::Bin(Op::Shl, z, n) => n.as_int() == Some(8) && b.w == 2 && self.plain(&opt::lo((**z).clone()), a),
            K::Load(p) => {
                let q = split(p).0;
                match &q.k {
                    K::Int(_) | K::Addr(..) | K::Local(_) => true,
                    K::Load(r) => !matches!(split(r).0.k, K::Elem { .. }),
                    _ => a.any(&mut |x| x == q) || self.f.as_ref().is_some_and(|f| f.x.iter().any(|x| split(x).0 == q)),
                }
            }
            _ => false,
        }
    }
    fn label(&mut self) -> usize {
        self.labels += 1;
        self.labels
    }
    fn place(&mut self, l: usize) {
        match self.at.remove(&l) {
            Some(Some(o)) => match &mut self.f {
                Some(f) => f.meet(&o),
                None => self.f = Some(o),
            },
            Some(None) | None => {
                if self.f.is_none() {
                    // Never reached.
                    return;
                }
            }
        }
        self.nz = None;
        self.ins.push(Ins::label(l))
    }
    fn branch(&mut self, op: &'static str, l: usize) {
        let Some(f) = self.f.clone() else { return };
        self.emit(op, Arg::To(Sym::Label(l)));
        self.note(l, f);
        if op == "bra" {
            self.f = None
        }
    }
    fn note(&mut self, l: usize, f: Facts) {
        match self.at.get_mut(&l) {
            Some(Some(o)) => o.meet(&f),
            _ => {
                self.at.insert(l, Some(f));
            }
        }
    }
    fn temp(&mut self) -> usize {
        self.temps.pop().unwrap_or_else(|| {
            self.slots.push(Slot { size: 2, taken: false, param: None, name: "tmp".into() });
            self.slots.len() - 1
        })
    }
    fn free(&mut self, t: usize) {
        self.temps.push(t)
    }
    // ---- operands ----
    /// Addressing mode for `a` without touching D; may load X.
    fn direct(&mut self, a: &Ex) -> Option<Arg> {
        if self.facts().x.contains(a) {
            return Some(Arg::Ix(R::X, 0));
        }
        let (b, o) = split(a);
        match &b.k {
            K::Int(v) => return Some(Arg::Ext(Sym::Abs, v + o)),
            K::Addr(b, p) => return Some(self.at_base(*b, p + o)),
            K::Local(v) => {
                if let Some(r) = self.loc[*v] {
                    return Some(Arg::Ix(r, o));
                }
            }
            _ => (),
        }
        // X may hold a neighbour.
        for x in self.facts().x {
            let (c, p) = split(&x);
            if c == b && (-128..128).contains(&(o - p)) {
                return Some(Arg::Ix(R::X, o - p));
            }
        }
        match &b.k {
            K::Local(_) => {
                self.emit("ldx", self.slot(b));
                self.fx().x.push(b.clone());
                Some(Arg::Ix(R::X, o))
            }
            K::Load(p) => {
                let p = self.direct(p)?;
                self.emit("ldx", p);
                if !b.has_io() {
                    self.fx().x.push(b.clone())
                }
                Some(Arg::Ix(R::X, o))
            }
            _ => None,
        }
    }
    fn at_base(&self, b: Base, o: i32) -> Arg {
        match b {
            Base::Global(g) => Arg::Ext(Sym::Global(g), o),
            Base::Str(s) => Arg::Ext(Sym::Str(s), o),
            Base::Func(f) => Arg::Ext(Sym::Func(f), o),
            Base::Help(h) => Arg::Ext(Sym::Help(h), o),
            Base::Local(v) => Arg::Slot(v, o),
        }
    }
    fn slot(&self, e: &Ex) -> Arg {
        if let K::Local(v) = e.k { Arg::Slot(v, 0) } else { unreachable!() }
    }
    /// `e` as an instruction operand, D untouched.
    fn operand(&mut self, e: &Ex) -> Option<Arg> {
        match &e.k {
            K::Int(v) => Some(Arg::Imm(*v)),
            K::Addr(b, o) => match b {
                Base::Global(g) => Some(Arg::ImmSym(Sym::Global(*g), *o)),
                Base::Str(s) => Some(Arg::ImmSym(Sym::Str(*s), *o)),
                Base::Func(f) => Some(Arg::ImmSym(Sym::Func(*f), *o)),
                Base::Help(h) => Some(Arg::ImmSym(Sym::Help(h), *o)),
                Base::Local(_) => None,
            },
            K::Local(v) if self.loc[*v].is_none() => Some(Arg::Slot(*v, 0)),
            K::Lo(z) | K::Hi(z) => {
                let o = matches!(e.k, K::Lo(_)) as i32;
                match &z.k {
                    K::Local(v) if self.loc[*v].is_none() => Some(Arg::Slot(*v, o)),
                    _ => None,
                }
            }
            K::Load(a) => self.direct(a),
            _ => None,
        }
    }
    /// Addressing mode for `a`; may compute in D and X.
    fn mode(&mut self, a: &Ex) -> Arg {
        if let Some(x) = self.direct(a) {
            return x;
        }
        let (b, o) = split(a);
        if let K::Elem { base, idx, signed, scale, len } = &b.k
            && o == 0
        {
            // Index register plus accumulator.
            let r = match &base.k {
                K::Local(v) => self.loc[*v],
                _ => None,
            };
            let byte = idx.w == 1 && *scale * (*len as i32) <= 128 && *len != 0 || idx.w == 1 && *signed && *scale == 1;
            if byte || r.is_some() || !matches!(base.k, K::Elem { .. }) {
                self.index(idx, *signed, *scale, *len, !byte);
                let acc = if byte { R::B } else { R::D };
                let r = match r {
                    Some(r) => r,
                    None => {
                        let s = self.snap();
                        self.to_x(base);
                        // Computing the base must have left the index alone.
                        if self.ins[s.n..].iter().any(|i| crate::asm::fx(i).defs & 3 != 0) {
                            self.back(&s);
                            self.to_x(a);
                            return Arg::Ix(R::X, 0);
                        }
                        R::X
                    }
                };
                return Arg::IxR(r, acc);
            }
        }
        self.to_x(b);
        Arg::Ix(R::X, o)
    }
    /// Scaled index into B, or D when `wide`.
    fn index(&mut self, idx: &Ex, signed: bool, scale: i32, len: u32, wide: bool) {
        let small = idx.w == 1 && len != 0 && len as i32 * scale <= 256;
        let e = if idx.w == 1 && !small {
            if signed { Ex::new(2, K::Sext(Box::new(idx.clone()))) } else { opt::zext(idx.clone()) }
        } else {
            idx.clone()
        };
        let w = e.w;
        let e = opt::simplify(Ex::bin(Op::Mul, e, Ex::int(w, scale)));
        self.ev(&e);
        if wide && w == 1 {
            self.clra();
        }
    }
    fn clra(&mut self) {
        if !self.facts().a_zero {
            let (b, nz) = (self.facts().b, self.nz);
            self.emit("clra", Arg::No);
            self.fx().b = b;
            // Z still tells whether the word is zero? No: clra sets Z.
            let _ = nz;
        }
    }
    /// Compute an address (or any word) into X.
    fn to_x(&mut self, e: &Ex) {
        if self.facts().x.contains(e) {
            return;
        }
        match &e.k {
            K::Local(v) if self.loc[*v].is_some() => {
                let r = self.loc[*v].unwrap();
                self.emit("leax", Arg::Ix(r, 0))
            }
            K::Addr(Base::Local(v), o) => self.emit("leax", Arg::Slot(*v, *o)),
            K::Elem { base, idx, signed, scale, len } => {
                let small = idx.w == 1 && (*len != 0 && *len as i32 * scale <= 256 || *scale == 1 && !signed);
                let bs = matches!(base.k, K::Elem { .. } | K::Call(..));
                if bs {
                    // Two computed parts: base first, kept aside.
                    self.ev(base);
                    let t = self.temp();
                    self.emit("std", Arg::Slot(t, 0));
                    self.index(idx, *signed, *scale, *len, !small);
                    self.emit("ldx", Arg::Slot(t, 0));
                    self.free(t);
                } else {
                    self.index(idx, *signed, *scale, *len, !small);
                    if let K::Local(v) = base.k
                        && let Some(r) = self.loc[v]
                        && !small
                    {
                        self.emit("leax", Arg::IxR(r, R::D));
                        self.fx().x.push(e.clone());
                        return;
                    }
                    let n = self.ins.len();
                    let f = self.facts();
                    self.to_x(base);
                    if self.ins[n..].iter().any(|i| crate::asm::fx(i).defs & 3 != 0) {
                        self.ins.truncate(n);
                        self.f = Some(f);
                        let t = self.temp();
                        self.emit(if small { "stb" } else { "std" }, Arg::Slot(t, 0));
                        self.to_x(base);
                        self.emit(if small { "ldb" } else { "ldd" }, Arg::Slot(t, 0));
                        self.free(t)
                    }
                }
                if small { self.emit("abx", Arg::No) } else { self.emit("leax", Arg::IxR(R::X, R::D)) }
            }
            K::Bin(Op::Add, b, c) if c.as_int().is_some() => {
                let c = sx(c.as_int().unwrap(), 2);
                match &b.k {
                    K::Local(v) if self.loc[*v].is_some() => {
                        let r = self.loc[*v].unwrap();
                        self.emit("leax", Arg::Ix(r, c))
                    }
                    _ => {
                        self.to_x(b);
                        self.emit("leax", Arg::Ix(R::X, c))
                    }
                }
            }
            _ => {
                if self.facts().d.contains(e) {
                    self.emit("tfr", Arg::Pair(R::D, R::X))
                } else if let Some(a) = self.operand(e) {
                    self.emit("ldx", a)
                } else if let K::Load(a) = &e.k {
                    let a = self.mode(a);
                    self.emit("ldx", a)
                } else {
                    if let K::Call(f, args) = &e.k
                        && self.abis[*f].ret_ptr
                    {
                        self.call(*f, args);
                        return;
                    }
                    self.ev(e);
                    if self.facts().x.contains(e) {
                        return;
                    }
                    let d = self.facts();
                    self.emit("tfr", Arg::Pair(R::D, R::X));
                    self.fx().d = d.d;
                    self.fx().b = d.b
                }
            }
        }
        if !e.has_io() && !e.has_call() {
            self.fx().x.push(e.clone())
        }
    }
    // ---- values ----
    fn learn(&mut self, e: &Ex) {
        if e.has_io() || e.has_call() {
            return;
        }
        let f = self.fx();
        let v = if e.w == 2 { &mut f.d } else { &mut f.b };
        if !v.contains(e) {
            v.push(e.clone())
        }
    }
    /// Value into B or D.
    fn ev(&mut self, e: &Ex) {
        if self.f.is_none() {
            return;
        }
        let f = self.facts();
        if e.w == 2 && f.d.contains(e) || e.w == 1 && f.has_b(e) {
            return;
        }
        if e.w == 1 { self.ev1(e) } else { self.ev2(e) }
        self.learn(e)
    }
    fn ev1(&mut self, e: &Ex) {
        match &e.k {
            K::Int(0) => self.emit("clrb", Arg::No),
            K::Hi(z) | K::Lo(z) => {
                let high = matches!(e.k, K::Hi(_));
                if high && self.facts().d.contains(z) {
                    return self.emit("tfr", Arg::Pair(R::A, R::B));
                }
                if let Some(a) = self.operand(e) {
                    return self.emit("ldb", a);
                }
                self.ev(z);
                if high {
                    self.emit("tfr", Arg::Pair(R::A, R::B))
                }
            }
            K::Load(a) => {
                let a = self.mode(a);
                self.emit("ldb", a)
            }
            K::Neg(a) => {
                self.ev(a);
                self.emit("negb", Arg::No)
            }
            K::Com(a) => {
                self.ev(a);
                self.emit("comb", Arg::No)
            }
            K::Bin(op, a, b) => self.bin1(*op, a, b),
            K::Cmp(..) | K::And(..) | K::Or(..) | K::Not(_) => {
                let (no, end) = (self.label(), self.label());
                self.cond(e, false, no);
                self.emit("ldb", Arg::Imm(1));
                self.branch("bra", end);
                self.place(no);
                self.emit("clrb", Arg::No);
                self.place(end)
            }
            K::Call(f, args) => self.call(*f, args),
            _ => match self.operand(e) {
                Some(a) => self.emit("ldb", a),
                None => panic!("no byte code for {e:?}"),
            },
        }
    }
    fn ev2(&mut self, e: &Ex) {
        if self.facts().x.contains(e) {
            return self.emit("tfr", Arg::Pair(R::X, R::D));
        }
        match &e.k {
            K::Int(0) if self.small => {
                self.emit("clra", Arg::No);
                self.emit("clrb", Arg::No);
                self.fx().a_zero = true
            }
            K::Local(v) => match self.loc[*v] {
                Some(r) => self.emit("tfr", Arg::Pair(r, R::D)),
                None => self.emit("ldd", Arg::Slot(*v, 0)),
            },
            K::Zext(a) => {
                self.ev(a);
                self.clra()
            }
            K::Sext(a) => {
                self.ev(a);
                let b = self.facts().b;
                self.emit("sex", Arg::No);
                self.fx().b = b
            }
            K::Load(a) => {
                let a = self.mode(a);
                self.emit("ldd", a)
            }
            K::Neg(a) => {
                self.ev(a);
                self.emit("coma", Arg::No);
                self.emit("negb", Arg::No);
                self.emit("sbca", Arg::Imm(-1));
            }
            K::Com(a) => {
                self.ev(a);
                self.emit("coma", Arg::No);
                self.emit("comb", Arg::No)
            }
            K::Bin(op, a, b) => self.bin2(e, *op, a, b),
            K::Elem { .. } | K::Addr(Base::Local(_), _) => {
                self.to_x(e);
                self.emit("tfr", Arg::Pair(R::X, R::D))
            }
            K::Call(f, args) => {
                self.call(*f, args);
                if self.abis[*f].ret_ptr {
                    self.emit("tfr", Arg::Pair(R::X, R::D))
                }
            }
            _ => match self.operand(e) {
                Some(a) => self.emit("ldd", a),
                None => panic!("no word code for {e:?}"),
            },
        }
    }
    fn small_op(op: Op) -> (&'static str, &'static str) {
        match op {
            Op::And => ("anda", "andb"),
            Op::Or => ("ora", "orb"),
            Op::Xor => ("eora", "eorb"),
            Op::Add => ("adda", "addb"),
            Op::Sub => ("suba", "subb"),
            _ => unreachable!(),
        }
    }
    fn bin1(&mut self, op: Op, a: &Ex, b: &Ex) {
        match op {
            Op::Add | Op::Sub | Op::And | Op::Or | Op::Xor => {
                let ins = Self::small_op(op).1;
                let one = |g: &mut Self, a: &Ex, b: &Ex| {
                    if !g.plain(b, a) {
                        return false;
                    }
                    g.ev(a);
                    let Some(m) = g.operand(b) else { return false };
                    match (op, &m) {
                        (Op::Add, Arg::Imm(1)) => g.emit("incb", Arg::No),
                        (Op::Add, Arg::Imm(255)) => g.emit("decb", Arg::No),
                        (Op::Xor, Arg::Imm(255)) => g.emit("comb", Arg::No),
                        _ => g.emit(ins, m),
                    }
                    true
                };
                let two = |g: &mut Self, a: &Ex, b: &Ex| {
                    // b first, kept aside.
                    g.ev(b);
                    let t = g.temp();
                    g.emit("stb", Arg::Slot(t, 0));
                    g.ev(a);
                    g.emit(ins, Arg::Slot(t, 0));
                    g.free(t);
                    true
                };
                if op.commutes() {
                    self.best(&[&|g| one(g, a, b), &|g| one(g, b, a), &|g| two(g, a, b), &|g| two(g, b, a)]);
                } else {
                    self.best(&[&|g| one(g, a, b), &|g| two(g, a, b)]);
                }
            }
            Op::Mul => {
                if let Some(c) = b.as_int()
                    && self.best(&[&|g| g.mul_add(a, c, 1), &|g| {
                        g.ev(a);
                        g.emit("lda", Arg::Imm(c));
                        g.emit("mul", Arg::No);
                        true
                    }])
                {
                    return;
                }
                self.mul8(a, b)
            }
            Op::Shl | Op::ShrU | Op::ShrS => {
                let i = match op { Op::Shl => "aslb", Op::ShrU => "lsrb", _ => "asrb" };
                if let Some(n) = b.as_int() {
                    let n = if op == Op::ShrS { n.min(7) } else { n };
                    self.ev(a);
                    if op == Op::ShrU && n > 5 {
                        // The top bits, rotated round.
                        for _ in 0..9 - n {
                            self.emit("rolb", Arg::No)
                        }
                        return self.emit("andb", Arg::Imm((1 << (8 - n)) - 1));
                    }
                    if op == Op::Shl && n > 5 {
                        for _ in 0..9 - n {
                            self.emit("rorb", Arg::No)
                        }
                        return self.emit("andb", Arg::Imm(0xff & (0xff << n)));
                    }
                    for _ in 0..n {
                        self.emit(i, Arg::No)
                    }
                    return;
                }
                self.var_shift(&[i], a, b)
            }
            Op::DivU | Op::RemU => {
                if let Some(d) = b.as_int()
                    && !self.small
                    && self.by_product(op, a, d)
                {
                    return;
                }
                // Byte division by the 16-bit routine's byte entry: B / A.
                self.ev(a);
                match self.operand(b) {
                    Some(m) => self.emit("lda", m),
                    None => {
                        let t = self.temp();
                        self.emit("stb", Arg::Slot(t, 0));
                        self.ev(b);
                        self.emit("tfr", Arg::Pair(R::B, R::A));
                        self.emit("ldb", Arg::Slot(t, 0));
                        self.free(t)
                    }
                }
                // Quotient in B, remainder in A.
                self.help("__div8");
                if op == Op::RemU {
                    self.emit("tfr", Arg::Pair(R::A, R::B))
                }
            }
            Op::DivS | Op::RemS => {
                let s = |e: &Ex| Box::new(Ex::new(2, K::Sext(Box::new(e.clone()))));
                let z = Ex::new(2, K::Bin(op, s(a), s(b)));
                self.ev(&z)
            }
        }
    }
    /// 8 x 8 -> 16 in D.
    fn mul8(&mut self, a: &Ex, b: &Ex) {
        let one = |g: &mut Self, a: &Ex, b: &Ex| {
            if !g.plain(b, a) {
                return false;
            }
            g.ev(a);
            let Some(m) = g.operand(b) else { return false };
            g.emit("lda", m);
            g.emit("mul", Arg::No);
            true
        };
        let two = |g: &mut Self, a: &Ex, b: &Ex| {
            g.ev(b);
            let t = g.temp();
            g.emit("stb", Arg::Slot(t, 0));
            g.ev(a);
            g.emit("lda", Arg::Slot(t, 0));
            g.emit("mul", Arg::No);
            g.free(t);
            true
        };
        self.best(&[&|g| one(g, a, b), &|g| one(g, b, a), &|g| two(g, a, b)]);
    }
    /// a * c by shifts and additions; false when that is long.
    fn mul_add(&mut self, a: &Ex, c: i32, w: u8) -> bool {
        let c = mask(c, w);
        if c == 0 {
            // It is still here because of what happens in it.
            self.ev(a);
            self.ev(&Ex::int(w, 0));
            return true;
        }
        let ones = c.count_ones();
        let top = 31 - c.leading_zeros();
        // c = 2^k - 1 as shift and subtract, else add at every one.
        if ones > 4 || top > 9 {
            return false;
        }
        self.ev(a);
        let shift = |g: &mut Self| {
            g.emit("aslb", Arg::No);
            if w == 2 {
                g.emit("rola", Arg::No)
            }
        };
        let tz = c.trailing_zeros();
        if ones > 1 {
            let t = if let Some(Arg::Slot(s, o)) = self.operand(a) { (s, o, false) } else { (self.temp(), 0, true) };
            if t.2 {
                self.emit(if w == 2 { "std" } else { "stb" }, Arg::Slot(t.0, t.1))
            }
            for b in (tz..top).rev() {
                shift(self);
                if c >> b & 1 != 0 {
                    self.emit(if w == 2 { "addd" } else { "addb" }, Arg::Slot(t.0, t.1))
                }
            }
            if t.2 {
                self.free(t.0)
            }
        } else {
            for _ in tz..top {
                shift(self)
            }
        }
        for _ in 0..tz {
            shift(self)
        }
        true
    }
    fn var_shift(&mut self, ops: &[&'static str], a: &Ex, n: &Ex) {
        let t = self.temp();
        self.ev(n);
        self.emit("stb", Arg::Slot(t, 0));
        self.ev(a);
        let (top, end) = (self.label(), self.label());
        self.f = Some(Facts::default());
        self.emit("tst", Arg::Slot(t, 0));
        self.branch("beq", end);
        self.place(top);
        let w = self.w;
        self.w *= 4.0;
        for o in ops {
            self.emit(o, Arg::No)
        }
        self.emit("dec", Arg::Slot(t, 0));
        self.branch("bne", top);
        self.at.remove(&top);
        self.w = w;
        self.place(end);
        self.f = Some(Facts::default());
        self.free(t)
    }
    fn help(&mut self, n: &'static str) {
        if self.f.is_none() {
            return;
        }
        let mut i = Ins::new("bsr", Arg::To(Sym::Help(n)));
        i.w = self.w;
        i.push = self.push;
        // D and X carry the operands.
        i.succ = vec![(crate::asm::A | crate::asm::B | crate::asm::X) as usize];
        self.ins.push(i);
        self.f = Some(Facts::default());
        self.nz = None
    }
    /// A division gives both: D is how often it goes, and X what is left. That is known then
    /// for the other one, too. `left`: the one that gives what is left.
    fn both(&mut self, e: &Ex, op: Op, left: Op, a: &Ex, b: &Ex) {
        if self.f.is_some() && !e.has_io() && !e.has_call() {
            self.fx().x.push(Ex::bin(left, a.clone(), b.clone()))
        }
        if op == left {
            self.emit("tfr", Arg::Pair(R::X, R::D))
        }
    }
    /// A byte by a number that is known: times m, and all but the highest bits cut off. False
    /// for the few numbers without such an m of one byte.
    fn by_product(&mut self, op: Op, a: &Ex, d: i32) -> bool {
        if !(2..256).contains(&d) {
            return false;
        }
        // It is most wrong just below the last multiple of d.
        let k = 256 / d;
        let Some((s, m)) = (0..8).map(|s| (s, ((256 << s) + d - 1) / d)).find(|(s, m)| *m < 256 && (k * d - 1) * m < k * (256 << s)) else { return false };
        self.ev(a);
        let direct = op == Op::RemU && !a.has_io() && !a.has_call() && self.operand(a).is_some();
        let t = (op == Op::RemU && !direct).then(|| {
            let t = self.temp();
            self.emit("stb", Arg::Slot(t, 0));
            t
        });
        self.emit("lda", Arg::Imm(m));
        self.emit("mul", Arg::No);
        for _ in 0..s {
            self.emit("lsra", Arg::No)
        }
        if op == Op::DivU {
            self.emit("tfr", Arg::Pair(R::A, R::B));
            return true;
        }
        // What that many times d leaves.
        self.emit("ldb", Arg::Imm(d));
        self.emit("mul", Arg::No);
        self.emit("negb", Arg::No);
        match t {
            Some(t) => {
                self.emit("addb", Arg::Slot(t, 0));
                self.free(t)
            }
            None => {
                let m = self.operand(a).unwrap();
                self.emit("addb", m)
            }
        }
        true
    }
    fn bin2(&mut self, e: &Ex, op: Op, a: &Ex, b: &Ex) {
        match op {
            // A byte with a constant above it.
            Op::Add | Op::Or | Op::Xor if matches!((&a.k, &b.k), (K::Zext(_), K::Int(c)) if c & 0xff == 0) => {
                let (K::Zext(z), Some(c)) = (&a.k, b.as_int()) else { unreachable!() };
                self.ev(z);
                let b = self.facts().b;
                self.emit("lda", Arg::Imm(c >> 8));
                self.fx().b = b
            }
            Op::Add | Op::Sub | Op::And | Op::Or | Op::Xor => {
                let one = |g: &mut Self, a: &Ex, b: &Ex| g.plain(b, a) && g.with(op, a, b);
                let two = |g: &mut Self, a: &Ex, b: &Ex| {
                    g.ev(b);
                    let t = g.temp();
                    g.emit("std", Arg::Slot(t, 0));
                    g.ev(a);
                    match op {
                        Op::Add => g.emit("addd", Arg::Slot(t, 0)),
                        Op::Sub => g.emit("subd", Arg::Slot(t, 0)),
                        _ => {
                            let (h, l) = Self::small_op(op);
                            g.emit(h, Arg::Slot(t, 0));
                            g.emit(l, Arg::Slot(t, 1))
                        }
                    }
                    g.free(t);
                    true
                };
                // Pointer plus number: let the address unit add.
                let lea = |g: &mut Self| {
                    let (K::Local(v), Some(c)) = (&a.k, b.as_int()) else { return false };
                    let Some(r) = g.loc[*v] else { return false };
                    if op != Op::Add {
                        return false;
                    }
                    g.emit("leax", Arg::Ix(r, sx(c, 2)));
                    g.fx().x.push(e.clone());
                    g.emit("tfr", Arg::Pair(R::X, R::D));
                    true
                };
                if op.commutes() {
                    self.best(&[&|g| one(g, a, b), &|g| one(g, b, a), &|g| two(g, a, b), &|g| two(g, b, a), &lea]);
                } else {
                    self.best(&[&|g| one(g, a, b), &|g| two(g, a, b)]);
                }
            }
            Op::Mul => {
                if let (K::Zext(x), K::Zext(y)) = (&a.k, &b.k) {
                    return self.mul8(x, y);
                }
                if let (K::Zext(x), K::Int(c)) = (&a.k, &b.k)
                    && *c < 256
                {
                    self.best(&[&|g| g.mul_add(a, *c, 2), &|g| {
                        g.ev(x);
                        g.emit("lda", Arg::Imm(*c));
                        g.emit("mul", Arg::No);
                        true
                    }]);
                    return;
                }
                if let Some(c) = b.as_int() {
                    let done = self.best(&[
                        &|g| g.mul_add(a, c, 2),
                        &|g| {
                            // Low byte of the constant 1: shift by a byte and add.
                            if c & 0xff != 1 || c >> 8 != 1 {
                                return false;
                            }
                            g.ev(a);
                            if let Some(Arg::Slot(s, o)) = g.operand(a) {
                                g.emit("adda", Arg::Slot(s, o + 1));
                                return true;
                            }
                            let t = g.temp();
                            g.emit("stb", Arg::Slot(t, 0));
                            g.emit("adda", Arg::Slot(t, 0));
                            g.free(t);
                            true
                        },
                        &|g| {
                            if c > 255 {
                                return false;
                            }
                            // (a1 * c) goes to the high byte only.
                            g.ev(a);
                            let (t, own) = match g.operand(a) {
                                Some(Arg::Slot(s, o)) => ((s, o), None),
                                _ => {
                                    let t = g.temp();
                                    g.emit("sta", Arg::Slot(t, 0));
                                    ((t, 0), Some(t))
                                }
                            };
                            let r = g.temp();
                            g.emit("lda", Arg::Imm(c));
                            g.emit("mul", Arg::No);
                            g.emit("std", Arg::Slot(r, 0));
                            g.emit("lda", Arg::Slot(t.0, t.1));
                            g.emit("ldb", Arg::Imm(c));
                            g.emit("mul", Arg::No);
                            g.emit("addb", Arg::Slot(r, 0));
                            g.emit("tfr", Arg::Pair(R::B, R::A));
                            g.emit("ldb", Arg::Slot(r, 1));
                            g.free(r);
                            if let Some(t) = own {
                                g.free(t)
                            }
                            true
                        },
                        &|g| {
                            if g.hurry() {
                                return false;
                            }
                            g.two_words(a, b);
                            g.help("__mul16");
                            // The routine's time, which the estimate cannot see.
                            for _ in 0..if g.small { 0 } else { 8 } {
                                g.emit("mul", Arg::No)
                            }
                            false
                        },
                    ]);
                    if done {
                        return;
                    }
                }
                self.two_words(a, b);
                self.help("__mul16")
            }
            Op::DivU | Op::RemU => {
                self.two_words(a, b);
                self.help("__div16");
                self.both(e, op, Op::RemU, a, b)
            }
            Op::DivS | Op::RemS => {
                if op == Op::DivS
                    && let Some(c) = b.as_int()
                    && c > 1
                    && c & (c - 1) == 0
                    && c < 256
                {
                    // Round toward zero: add c-1 to a negative number first.
                    self.ev(a);
                    let l = self.label();
                    self.emit("tsta", Arg::No);
                    self.nz = None;
                    self.branch("bpl", l);
                    self.emit("addd", Arg::Imm(c - 1));
                    self.place(l);
                    for _ in 0..c.trailing_zeros() {
                        self.emit("asra", Arg::No);
                        self.emit("rorb", Arg::No)
                    }
                    return;
                }
                self.two_words(a, b);
                self.help("__divs16");
                self.both(e, op, Op::RemS, a, b)
            }
            Op::Shl => match b.as_int() {
                Some(n) => self.shl(a, n),
                None => self.var_shift(&["aslb", "rola"], a, b),
            },
            Op::ShrU | Op::ShrS => {
                let first = if op == Op::ShrU { "lsra" } else { "asra" };
                match b.as_int() {
                    Some(n) => {
                        let n = n.min(15);
                        if n >= 8 {
                            // Only signed shifts still come here.
                            let h = opt::hi(a.clone());
                            self.ev(&h);
                            for _ in 8..n {
                                self.emit("asrb", Arg::No)
                            }
                            return self.emit("sex", Arg::No);
                        }
                        self.ev(a);
                        if n == 7 && op == Op::ShrU {
                            self.emit("aslb", Arg::No);
                            self.emit("rola", Arg::No);
                            self.emit("tfr", Arg::Pair(R::A, R::B));
                            self.emit("lda", Arg::Imm(0));
                            return self.emit("rola", Arg::No);
                        }
                        for _ in 0..n {
                            self.emit(first, Arg::No);
                            self.emit("rorb", Arg::No)
                        }
                    }
                    None => self.var_shift(&[first, "rorb"], a, b),
                }
            }
        }
    }
    fn shl(&mut self, a: &Ex, n: i32) {
        if n >= 8 {
            let l = opt::simplify(Ex::bin(Op::Shl, opt::lo(a.clone()), Ex::int(1, n - 8)));
            self.ev(&l);
            self.emit("tfr", Arg::Pair(R::B, R::A));
            return self.emit("clrb", Arg::No);
        }
        self.ev(a);
        if n == 7 {
            self.emit("lsra", Arg::No);
            self.emit("rorb", Arg::No);
            self.emit("tfr", Arg::Pair(R::B, R::A));
            self.emit("ldb", Arg::Imm(0));
            return self.emit("rorb", Arg::No);
        }
        for _ in 0..n {
            self.emit("aslb", Arg::No);
            self.emit("rola", Arg::No)
        }
    }
    /// D op= b with b as a direct operand; a is computed first.
    fn with(&mut self, op: Op, a: &Ex, b: &Ex) -> bool {
        // Only the high byte of b counts.
        if let K::Bin(Op::Shl, z, n) = &b.k
            && n.as_int() == Some(8)
            && matches!(op, Op::Add | Op::Sub | Op::Or | Op::Xor)
        {
            self.ev(a);
            let Some(m) = self.operand(&opt::lo((**z).clone())) else { return false };
            self.emit(Self::small_op(op).0, m);
            return true;
        }
        if let K::Zext(z) = &b.k {
            self.ev(a);
            let Some(m) = self.operand(z) else { return false };
            self.emit(Self::small_op(op).1, m);
            match op {
                Op::Add => self.emit("adca", Arg::Imm(0)),
                Op::Sub => self.emit("sbca", Arg::Imm(0)),
                Op::And => self.emit("clra", Arg::No),
                _ => (),
            }
            return true;
        }
        self.ev(a);
        // A register variable goes through memory.
        let mut own = None;
        let m = match (&b.k, self.operand(b)) {
            (_, Some(m)) => m,
            (K::Local(v), None) => {
                let t = self.temp();
                self.emit(st(self.loc[*v].unwrap()), Arg::Slot(t, 0));
                own = Some(t);
                Arg::Slot(t, 0)
            }
            _ => return false,
        };
        match op {
            Op::Add => self.emit("addd", m),
            Op::Sub => self.emit("subd", m),
            _ => {
                let (h, l) = Self::small_op(op);
                if let Arg::Imm(c) = m {
                    let (ch, cl) = (c >> 8 & 0xff, c & 0xff);
                    for (o, c, clr, com) in [(h, ch, "clra", "coma"), (l, cl, "clrb", "comb")] {
                        match (op, c) {
                            (Op::And, 0) => self.emit(clr, Arg::No),
                            (Op::And, 0xff) | (Op::Or | Op::Xor, 0) => (),
                            (Op::Xor, 0xff) => self.emit(com, Arg::No),
                            _ => self.emit(o, Arg::Imm(c)),
                        }
                    }
                } else {
                    let n = match m.clone() {
                        Arg::Slot(s, o) => Arg::Slot(s, o + 1),
                        Arg::Ix(r, o) => Arg::Ix(r, o + 1),
                        Arg::Ext(s, o) => Arg::Ext(s, o + 1),
                        // Addresses: keep the symbol's bytes in memory.
                        Arg::ImmSym(..) => {
                            let t = self.temp();
                            let d = self.temp();
                            self.emit("std", Arg::Slot(d, 0));
                            self.emit("ldd", m.clone());
                            self.emit("std", Arg::Slot(t, 0));
                            self.emit("ldd", Arg::Slot(d, 0));
                            self.emit(h, Arg::Slot(t, 0));
                            self.emit(l, Arg::Slot(t, 1));
                            self.free(t);
                            self.free(d);
                            return true;
                        }
                        _ => unreachable!(),
                    };
                    self.emit(h, m);
                    self.emit(l, n)
                }
            }
        }
        if let Some(t) = own {
            self.free(t)
        }
        true
    }
    /// a in D and b in X.
    fn two_words(&mut self, a: &Ex, b: &Ex) {
        let one = |g: &mut Self| {
            if g.hurry() {
                return false;
            }
            g.ev(a);
            let n = g.ins.len();
            g.to_x(b);
            !g.ins[n..].iter().any(|i| crate::asm::fx(i).defs & 3 != 0)
        };
        let two = |g: &mut Self| {
            if g.hurry() {
                return false;
            }
            g.to_x(b);
            let n = g.ins.len();
            g.ev(a);
            !g.ins[n..].iter().any(|i| crate::asm::fx(i).defs & crate::asm::X != 0)
        };
        let three = |g: &mut Self| {
            g.ev(b);
            let t = g.temp();
            g.emit("std", Arg::Slot(t, 0));
            g.ev(a);
            g.emit("ldx", Arg::Slot(t, 0));
            g.free(t);
            true
        };
        self.best(&[&one, &two, &three]);
    }
    fn call(&mut self, f: usize, args: &[Ex]) {
        let abi = self.abis[f].clone();
        debug_assert!(args.iter().all(|a| !a.has_call()));
        // A target that has no simple place goes into a temporary first.
        let mut aside = None;
        let mut args = args.to_vec();
        for (a, (_, p)) in args.iter_mut().zip(&abi.args) {
            let direct = match &a.k {
                K::Local(_) | K::Int(_) | K::Addr(..) => true,
                K::Load(b) => matches!(b.k, K::Addr(..)),
                _ => false,
            };
            if *p == Pass::Target && !direct {
                self.ev(a);
                let t = self.temp();
                self.emit("std", Arg::Slot(t, 0));
                self.loc.resize(self.slots.len().max(self.loc.len()), None);
                *a = Ex::local(2, t);
                aside = Some(t)
            }
        }
        let args = &args[..];
        let mut stack = 0;
        for (a, (w, p)) in args.iter().zip(&abi.args).rev() {
            if *p != Pass::Stack {
                continue;
            }
            let r = match &a.k {
                K::Local(v) => self.loc[*v],
                _ => None,
            };
            if let Some(r) = r {
                self.emit("pshs", Arg::Regs(r.bit()))
            } else if *w == 1 {
                self.ev(a);
                self.emit("pshs", Arg::Regs(R::B.bit()))
            } else if matches!(a.k, K::Elem { .. } | K::Addr(..) | K::Load(_)) {
                self.to_x(a);
                self.emit("pshs", Arg::Regs(R::X.bit()))
            } else {
                self.ev(a);
                self.emit("pshs", Arg::Regs(R::D.bit()))
            }
            self.push += *w as i32;
            stack += *w as i32
        }
        let get = |p: Pass| args.iter().zip(&abi.args).find(|x| x.1.1 == p).map(|x| x.0.clone());
        let (acc, x) = (get(Pass::D).or(get(Pass::B)), get(Pass::X));
        match (&acc, &x) {
            (Some(a), Some(x)) => self.pair(a, x),
            (Some(a), None) => self.ev(a),
            (None, Some(x)) => self.to_x(x),
            _ => (),
        }
        let mut m = 0;
        if let Some(e) = get(Pass::Env) {
            m |= crate::asm::Y;
            match &e.k {
                K::Local(v) if self.loc[*v] == Some(R::Y) => (),
                K::Local(v) if self.loc[*v] == Some(R::U) => self.emit("leay", Arg::Ix(R::U, 0)),
                K::Addr(Base::Local(v), o) => self.emit("leay", Arg::Slot(*v, *o)),
                _ => {
                    let a = self.operand(&e).expect("the place of outer variables is a variable");
                    self.emit("ldy", a)
                }
            }
        }
        if self.f.is_some() {
            let mut i = match get(Pass::Target).map(|t| t.k) {
                None => Ins::new("bsr", Arg::To(Sym::Func(f))),
                Some(K::Addr(Base::Func(f), 0)) => Ins::new("bsr", Arg::To(Sym::Func(f))),
                Some(K::Addr(Base::Help(h), 0)) => Ins::new("bsr", Arg::To(Sym::Help(h))),
                Some(K::Int(a)) => Ins::new("jsr", Arg::Ext(Sym::Abs, a)),
                Some(K::Local(v)) => match self.loc[v] {
                    Some(r) => {
                        m |= crate::asm::bits(r);
                        Ins::new("jsr", Arg::Ix(r, 0))
                    }
                    None => Ins::new("jsr", Arg::SlotInd(v, 0)),
                },
                Some(K::Load(a)) => match a.k {
                    K::Addr(Base::Global(g), o) => Ins::new("jsr", Arg::ExtInd(Sym::Global(g), o)),
                    K::Addr(Base::Local(v), o) => Ins::new("jsr", Arg::SlotInd(v, o)),
                    k => unreachable!("{k:?}"),
                },
                t => unreachable!("{t:?}"),
            };
            i.w = self.w;
            i.push = self.push;
            if let Some(a) = &acc {
                m |= if a.w == 2 { 3 } else { 2 }
            }
            if x.is_some() {
                m |= crate::asm::X
            }
            i.succ = vec![m as usize];
            self.ins.push(i);
            self.f = Some(Facts::default());
            self.nz = None
        }
        self.push -= stack;
        if stack != 0 {
            self.emit("leas", Arg::Ix(R::S, stack))
        }
        if let Some(t) = aside {
            self.free(t)
        }
    }
    /// Accumulator argument a (byte or word) and x in X.
    fn pair(&mut self, a: &Ex, x: &Ex) {
        if a.w == 2 {
            return self.two_words(a, x);
        }
        let one = |g: &mut Self| {
            if g.hurry() {
                return false;
            }
            g.ev(a);
            let n = g.ins.len();
            g.to_x(x);
            !g.ins[n..].iter().any(|i| crate::asm::fx(i).defs & crate::asm::B != 0)
        };
        let two = |g: &mut Self| {
            if g.hurry() {
                return false;
            }
            g.to_x(x);
            let n = g.ins.len();
            g.ev(a);
            !g.ins[n..].iter().any(|i| crate::asm::fx(i).defs & crate::asm::X != 0)
        };
        let three = |g: &mut Self| {
            g.ev(a);
            let t = g.temp();
            g.emit("stb", Arg::Slot(t, 0));
            g.to_x(x);
            g.emit("ldb", Arg::Slot(t, 0));
            g.free(t);
            true
        };
        self.best(&[&one, &two, &three]);
    }
    // ---- conditions ----
    /// Branch to `l` when `e` is `sense`, else fall through.
    fn cond(&mut self, e: &Ex, sense: bool, l: usize) {
        match &e.k {
            K::Int(v) => {
                if (*v != 0) == sense {
                    self.branch("bra", l)
                }
            }
            K::Not(a) => self.cond(a, !sense, l),
            K::And(a, b) if !sense => {
                self.cond(a, false, l);
                self.cond(b, false, l)
            }
            K::Or(a, b) if sense => {
                self.cond(a, true, l);
                self.cond(b, true, l)
            }
            K::And(a, b) | K::Or(a, b) => {
                let skip = self.label();
                self.cond(a, !sense, skip);
                self.cond(b, sense, l);
                self.place(skip)
            }
            K::Cmp(r, a, b) => {
                let r = if sense { *r } else { r.not() };
                let mut own = Vec::new();
                let single = !a.has_call() || !b.has_call() && b.as_int().is_some();
                let a = self.lift(a, single, &mut own);
                let b = self.lift(b, false, &mut own);
                self.compare(r, &a, &b, l);
                for t in own {
                    self.free(t)
                }
            }
            _ => self.compare(if sense { Rel::Ne } else { Rel::Eq }, e, &Ex::int(1, 0), l),
        }
    }
    fn compare(&mut self, r: Rel, a: &Ex, b: &Ex, l: usize) {
        let bop = |r: Rel| match r {
            Rel::Eq => "beq", Rel::Ne => "bne",
            Rel::LtU => "blo", Rel::LeU => "bls", Rel::GtU => "bhi", Rel::GeU => "bhs",
            Rel::LtS => "blt", Rel::LeS => "ble", Rel::GtS => "bgt", Rel::GeS => "bge",
        };
        let reg = |g: &Self, e: &Ex| match &e.k {
            K::Local(v) => g.loc[*v],
            _ => None,
        };
        if b.as_int() == Some(0) && !matches!(r, Rel::LtU | Rel::LeU | Rel::GtU | Rel::GeU) {
            if let Some(q) = reg(self, a) {
                if !self.facts().d.contains(a) {
                    self.emit(cmp(q), Arg::Imm(0));
                    return self.branch(bop(r), l);
                }
            }
            // The high byte is in A already.
            if let K::Hi(z) = &a.k
                && self.facts().d.contains(z)
                && !self.facts().b.contains(a)
            {
                self.emit("tsta", Arg::No);
                return self.branch(bop(r), l);
            }
            // Bits of a byte, without losing it.
            if let K::Bin(Op::And, x, m) = &a.k
                && a.w == 1
                && let Some(m) = m.as_int()
                && !self.facts().has_b(a)
                && matches!(r, Rel::Eq | Rel::Ne)
            {
                self.ev(x);
                let f = self.facts();
                self.emit("bitb", Arg::Imm(m));
                self.f = Some(f);
                return self.branch(bop(r), l);
            }
            self.ev(a);
            let ok = match self.nz {
                Some((w, v0)) => w == a.w && (v0 || matches!(r, Rel::Eq | Rel::Ne)),
                None => false,
            };
            let sign = matches!(self.nz, Some((w, _)) if w == a.w) && matches!(r, Rel::LtS | Rel::GeS);
            if !ok && !sign {
                let f = self.facts();
                if a.w == 1 { self.emit("tstb", Arg::No) } else { self.emit("subd", Arg::Imm(0)) }
                self.f = Some(f);
                self.nz = Some((a.w, true))
            }
            let o = match r {
                Rel::LtS => "bmi",
                Rel::GeS => "bpl",
                r => bop(r),
            };
            return self.branch(o, l);
        }
        // The high byte is in A already.
        if let (K::Hi(z), Some(k)) = (&a.k, b.as_int())
            && self.facts().d.contains(z)
        {
            self.emit("cmpa", Arg::Imm(k));
            return self.branch(bop(r), l);
        }
        let one = |g: &mut Self, r: Rel, a: &Ex, b: &Ex| {
            if !g.plain(b, a) {
                return false;
            }
            let q = match reg(g, a) {
                Some(q) if !g.facts().d.contains(a) => q,
                _ if a.w == 2 && g.facts().x.contains(a) && !g.facts().d.contains(a) => R::X,
                _ => {
                    g.ev(a);
                    if a.w == 2 { R::D } else { R::B }
                }
            };
            let f = g.facts();
            let Some(m) = g.operand(b) else { return false };
            if q == R::X && g.facts().x != f.x {
                return false;
            }
            g.emit(cmp(q), m);
            g.branch(bop(r), l);
            true
        };
        let two = |g: &mut Self, r: Rel, a: &Ex, b: &Ex| {
            g.ev(b);
            let t = g.temp();
            g.emit(if b.w == 2 { "std" } else { "stb" }, Arg::Slot(t, 0));
            g.ev(a);
            g.emit(cmp(if a.w == 2 { R::D } else { R::B }), Arg::Slot(t, 0));
            g.free(t);
            g.branch(bop(r), l);
            true
        };
        self.best(&[&|g| one(g, r, a, b), &|g| one(g, r.swap(), b, a), &|g| two(g, r, a, b), &|g| two(g, r.swap(), b, a)]);
    }
    // ---- statements ----
    fn block(&mut self, b: &[S]) {
        let mut k = 0;
        while k < b.len() && self.f.is_some() {
            // A 32-bit sum that only goes to memory is written there at once.
            if let [S::Wide(op @ (W::Add | W::Sub), h, l, a), S::Store(to2, x), S::Store(to, y), ..] = &b[k..]
                && x.k == K::Local(*l)
                && y.k == K::Local(*h)
                && self.vars[*h].ty.is_empty()
                && *to2 == opt::add_const(to.clone(), 2)
                && !to.is_io()
                && matches!(split(to).0.k, K::Addr(..) | K::Local(_))
            {
                self.wide(*op, *h, *l, a, Some(to));
                k += 3;
                continue;
            }
            self.stmt(&b[k]);
            k += 1
        }
    }
    fn kill_var(&mut self, v: V) {
        if let Some(f) = &mut self.f {
            f.all(&mut |e| !e.uses(v))
        }
    }
    /// A store to `a` of `w` bytes: forget the loads it may change.
    fn kill_mem(&mut self, a: &Ex, w: i32) {
        let me = root(a);
        if let Some(f) = &mut self.f {
            f.all(&mut |e| {
                !e.any(&mut |x| {
                    let K::Load(b) = &x.k else { return false };
                    match (me, root(b)) {
                        (Some((p, o)), Some((q, m))) => {
                            p == q && match (o, m) {
                                (Some(o), Some(m)) => o < m + x.w as i32 && m < o + w,
                                _ => true,
                            }
                        }
                        _ => true,
                    }
                })
            })
        }
    }
    fn save_param(&mut self, v: V) {
        let w = self.vars[v].w;
        let me = Ex::local(w, v);
        let from = if w == 1 {
            R::B
        } else if self.facts().x.contains(&me) {
            R::X
        } else {
            R::D
        };
        match self.loc[v] {
            Some(r) => {
                let f = self.facts();
                if from == R::X { self.emit(lea(r), Arg::Ix(R::X, 0)) } else { self.emit("tfr", Arg::Pair(R::D, r)) }
                self.f = Some(f)
            }
            None => self.emit(st(from), Arg::Slot(v, 0)),
        }
        if self.vars[v].addr_taken {
            self.kill_var(v)
        }
    }
    /// Within one expression, calls come before everything else, from left to right.
    /// Returns the expression with their results in temporaries.
    fn lift(&mut self, e: &Ex, root: bool, own: &mut Vec<usize>) -> Ex {
        if !e.has_call() {
            return e.clone();
        }
        let aside = |g: &mut Self, own: &mut Vec<usize>, e: &Ex| {
            g.ev(e);
            let t = g.temp();
            g.emit(if e.w == 2 { "std" } else { "stb" }, Arg::Slot(t, 0));
            own.push(t);
            g.loc.resize(g.slots.len().max(g.loc.len()), None);
            Ex::local(e.w, t)
        };
        match &e.k {
            K::Call(f, args) => {
                let mut v = Vec::new();
                for a in args {
                    v.push(self.lift(a, false, own))
                }
                let e = Ex::new(e.w, K::Call(*f, v));
                if root { e } else { aside(self, own, &e) }
            }
            // Conditional calls stay where they are.
            K::And(..) | K::Or(..) | K::Not(_) => if root { e.clone() } else { aside(self, own, e) },
            K::Cmp(r, a, b) => {
                let (a, b) = (self.lift(a, false, own), self.lift(b, false, own));
                Ex::cmp(*r, a, b)
            }
            _ => {
                let mut e = e.clone();
                for k in e.kids_mut() {
                    *k = self.lift(k, false, own)
                }
                e
            }
        }
    }
    fn stmt(&mut self, s: &S) {
        let mut own = Vec::new();
        let s = &match s {
            S::Set(v, e) if e.has_call() => S::Set(*v, self.lift(e, true, &mut own)),
            S::Store(a, e) if a.has_call() || e.has_call() => {
                // The value first, then the place.
                let e = self.lift(e, !a.has_call(), &mut own);
                S::Store(self.lift(a, false, &mut own), e)
            }
            S::Expr(e) if e.has_call() => S::Expr(self.lift(e, true, &mut own)),
            S::Ret(Some(e)) if e.has_call() => S::Ret(Some(self.lift(e, true, &mut own))),
            S::Switch(e, a, o, f) if e.has_call() => S::Switch(self.lift(e, true, &mut own), a.clone(), o.clone(), *f),
            S::CallE(f, a, t, x) if a.iter().any(|a| a.has_call()) => {
                S::CallE(*f, a.iter().map(|a| self.lift(a, false, &mut own)).collect(), *t, *x)
            }
            S::RetE(a, b) if a.has_call() || b.as_ref().is_some_and(|b| b.has_call()) => {
                let a = self.lift(a, false, &mut own);
                S::RetE(a, b.as_ref().map(|b| self.lift(b, false, &mut own)))
            }
            s => {
                self.stmt1(s);
                return;
            }
        };
        self.stmt1(s);
        for t in own {
            self.free(t)
        }
    }
    fn stmt1(&mut self, s: &S) {
        match s {
            S::Set(v, e) => self.set(*v, e),
            S::Store(a, e) => self.store(a, e),
            S::Expr(e) => match &e.k {
                K::Call(f, args) => self.call(*f, args),
                _ => self.ev(e),
            },
            S::If(c, t, e) => {
                let (no, end) = (self.label(), self.label());
                self.cond(c, false, no);
                let w = self.w;
                self.w = w * 0.5;
                self.block(t);
                if e.is_empty() {
                    self.w = w;
                    self.place(no)
                } else {
                    self.branch("bra", end);
                    self.place(no);
                    self.block(e);
                    self.w = w;
                    self.place(end)
                }
            }
            S::Loop(l) => self.loop_(l),
            S::Switch(e, arms, o, full) => self.switch(e, arms, o, *full),
            S::CallE(f, a, t, x) => {
                self.call(*f, a);
                let wide = self.vars[*t].w == 2;
                let (te, xe) = (Ex::local(if wide { 2 } else { 1 }, *t), Ex::local(2, *x));
                self.kill_var(*t);
                self.kill_var(*x);
                if wide { self.fx().d.push(te) } else { self.fx().b.push(te) }
                self.fx().x.push(xe);
                match self.loc[*t] {
                    Some(r) => {
                        let f = self.facts();
                        self.emit("tfr", Arg::Pair(R::D, r));
                        self.f = Some(f)
                    }
                    None => self.emit(if wide { "std" } else { "stb" }, Arg::Slot(*t, 0)),
                }
                match self.loc[*x] {
                    Some(r) => self.emit(lea(r), Arg::Ix(R::X, 0)),
                    None => self.emit("stx", Arg::Slot(*x, 0)),
                }
            }
            S::Wide(op, h, l, a) => self.wide(*op, *h, *l, a, None),
            S::RetE(t, x) => {
                match x {
                    Some(x) => self.pair(t, x),
                    None => self.ev(t),
                }
                self.ret()
            }
            S::Break => {
                let l = self.lp.last().unwrap().0;
                self.branch("bra", l)
            }
            S::Continue => {
                let l = self.lp.last().unwrap().1;
                self.branch("bra", l)
            }
            S::Ret(e) => {
                if let Some(e) = e {
                    if self.ret.ret_ptr {
                        self.to_x(e)
                    } else {
                        self.ev(e)
                    }
                }
                self.ret()
            }
        }
    }
    /// A word that stays where it is while the carry is in use.
    fn settle(&mut self, e: &Ex, own: &mut Vec<usize>) -> Ex {
        let still = match &e.k {
            K::Int(_) => true,
            K::Local(v) => self.loc[*v].is_none(),
            K::Load(a) => match &split(a).0.k {
                K::Addr(..) => true,
                K::Local(_) => true,
                _ => false,
            },
            _ => false,
        };
        if still {
            return e.clone();
        }
        self.ev(e);
        let t = self.temp();
        self.emit("std", Arg::Slot(t, 0));
        own.push(t);
        self.loc.resize(self.slots.len().max(self.loc.len()), None);
        Ex::local(2, t)
    }
    fn wide(&mut self, op: W, h: V, l: V, a: &[Ex; 4], to: Option<&Ex>) {
        debug_assert!(self.loc[h].is_none() && self.loc[l].is_none());
        let part = |a: &Arg, o: i32| match a {
            Arg::Slot(s, p) => Arg::Slot(*s, p + o),
            Arg::Ext(s, p) => Arg::Ext(s.clone(), p + o),
            Arg::Ix(r, p) => Arg::Ix(*r, p + o),
            Arg::Imm(v) => Arg::Imm(if o == 0 { v >> 8 & 255 } else { v & 255 }),
            a => unreachable!("{a:?}"),
        };
        match op {
            W::Add | W::Sub => {
                let mut own = Vec::new();
                let a: Vec<Ex> = a.iter().map(|e| self.settle(e, &mut own)).collect();
                // The low words first; loads and stores leave the carry alone.
                self.ev(&a[1]);
                let x = self.operand(&a[3]).unwrap();
                self.emit(if op == W::Add { "addd" } else { "subd" }, x);
                let x = match to {
                    Some(t) => self.direct(&opt::add_const(t.clone(), 2)).unwrap(),
                    None => Arg::Slot(l, 0),
                };
                self.emit("std", x);
                let x = self.operand(&a[0]).unwrap();
                self.emit("ldd", x);
                let x = self.operand(&a[2]).unwrap();
                let (p, q) = if op == W::Add { ("adcb", "adca") } else { ("sbcb", "sbca") };
                self.emit(p, part(&x, 1));
                self.emit(q, part(&x, 0));
                match to {
                    Some(t) => {
                        let x = self.direct(t).unwrap();
                        self.emit("std", x);
                        self.kill_mem(t, 4)
                    }
                    None => {
                        self.emit("std", Arg::Slot(h, 0));
                        self.kill_var(l);
                        self.kill_var(h);
                        self.fx().d.push(Ex::local(2, h))
                    }
                }
                for t in own {
                    self.free(t)
                }
            }
            W::Shl(n) => {
                self.ev(&Ex::local(2, l));
                for _ in 0..n {
                    self.emit("aslb", Arg::No);
                    self.emit("rola", Arg::No);
                    self.emit("rol", Arg::Slot(h, 1));
                    self.emit("rol", Arg::Slot(h, 0))
                }
                self.emit("std", Arg::Slot(l, 0));
                self.kill_var(l);
                self.kill_var(h);
                self.fx().d.push(Ex::local(2, l))
            }
            W::ShrU(n) | W::ShrS(n) => {
                self.ev(&Ex::local(2, h));
                for _ in 0..n {
                    self.emit(if matches!(op, W::ShrS(_)) { "asra" } else { "lsra" }, Arg::No);
                    self.emit("rorb", Arg::No);
                    self.emit("ror", Arg::Slot(l, 0));
                    self.emit("ror", Arg::Slot(l, 1))
                }
                self.emit("std", Arg::Slot(h, 0));
                self.kill_var(l);
                self.kill_var(h);
                self.fx().d.push(Ex::local(2, h))
            }
        }
    }
    fn ret(&mut self) {
        if self.f.is_none() {
            return;
        }
        let mut i = Ins::new("ret", Arg::No);
        i.w = self.w;
        let m = match (self.ret.ret_w, self.ret.ret_ptr) {
            (0, _) => 0,
            (_, true) => crate::asm::X,
            (1, _) => crate::asm::B,
            (3, _) => crate::asm::B | crate::asm::X,
            (4, _) => 3 | crate::asm::X,
            _ => 3,
        };
        i.succ = vec![m as usize];
        self.ins.push(i);
        self.f = None
    }
    fn set(&mut self, v: V, e: &Ex) {
        let me = Ex::local(e.w, v);
        if *e == me {
            return;
        }
        if let Some(r) = self.loc[v] {
            match &e.k {
                K::Bin(Op::Add, a, c) if a.k == K::Local(v) && c.as_int().is_some() => {
                    self.emit(lea(r), Arg::Ix(r, sx(c.as_int().unwrap(), 2)));
                    return self.kill_var(v);
                }
                // r += something: the address unit adds.
                K::Bin(op @ (Op::Add | Op::Sub), a, b) if a.k == K::Local(v) => {
                    let b = if *op == Op::Sub { opt::simplify(Ex::new(2, K::Neg(b.clone()))) } else { (**b).clone() };
                    self.ev(&b);
                    self.emit(lea(r), Arg::IxR(r, R::D));
                    return self.kill_var(v);
                }
                K::Bin(Op::Add, b, a) if a.k == K::Local(v) => {
                    self.ev(b);
                    self.emit(lea(r), Arg::IxR(r, R::D));
                    return self.kill_var(v);
                }
                K::Local(x) if self.loc[*x].is_some() => {
                    let q = self.loc[*x].unwrap();
                    self.emit(lea(r), Arg::Ix(q, 0));
                    return self.kill_var(v);
                }
                K::Addr(Base::Local(x), o) => {
                    self.emit(lea(r), Arg::Slot(*x, *o));
                    return self.kill_var(v);
                }
                _ => (),
            }
            if !self.facts().d.contains(e) && !self.facts().x.contains(e) {
                if let Some(m) = self.operand(e) {
                    self.emit(ld(r), m);
                    return self.kill_var(v);
                }
                if let K::Load(a) = &e.k {
                    let m = self.mode(a);
                    self.emit(ld(r), m);
                    return self.kill_var(v);
                }
                if let K::Elem { base, idx, signed, scale, len } = &e.k {
                    // Index first, then the base straight into the register.
                    let simple = matches!(base.k, K::Addr(..)) || matches!(base.k, K::Local(_));
                    if simple && !idx.uses(v) {
                        self.index(idx, *signed, *scale, *len, true);
                        match &base.k {
                            K::Addr(Base::Local(x), o) => self.emit(lea(r), Arg::Slot(*x, *o)),
                            K::Local(x) if self.loc[*x].is_some() => {
                                let q = self.loc[*x].unwrap();
                                self.emit(lea(r), Arg::IxR(q, R::D));
                                return self.kill_var(v);
                            }
                            _ => {
                                let m = self.operand(base).unwrap();
                                self.emit(ld(r), m)
                            }
                        }
                        self.emit(lea(r), Arg::IxR(r, R::D));
                        return self.kill_var(v);
                    }
                }
            }
            if self.facts().x.contains(e) || matches!(e.k, K::Elem { .. }) || matches!(&e.k, K::Call(f, _) if self.abis[*f].ret_ptr) || matches!(&e.k, K::Bin(Op::Add, a, c) if c.as_int().is_some() && matches!(a.k, K::Elem{..} | K::Local(_))) && !self.facts().d.contains(e) {
                self.to_x(e);
                self.emit(lea(r), Arg::Ix(R::X, 0));
                self.kill_var(v);
                if !e.uses(v) {
                    self.fx().x.push(me)
                }
                return;
            }
            self.ev(e);
            self.emit("tfr", Arg::Pair(R::D, r));
            let f = self.facts();
            self.kill_var(v);
            let _ = f;
            if self.f.is_some() {
                self.fx().d.push(me)
            }
            return;
        }
        let sl = Arg::Slot(v, 0);
        let held = |g: &Self| if e.w == 2 { g.facts().d.contains(&me) } else { g.facts().has_b(&me) };
        if e.w == 1 && !held(self) {
            let op = match &e.k {
                K::Bin(op, a, c) if a.k == K::Local(v) => match (op, c.as_int()) {
                    (Op::Add, Some(1)) => Some("inc"),
                    (Op::Add, Some(255)) => Some("dec"),
                    (Op::Shl, Some(1)) => Some("asl"),
                    (Op::ShrU, Some(1)) => Some("lsr"),
                    _ => None,
                },
                K::Neg(a) if a.k == K::Local(v) => Some("neg"),
                K::Com(a) if a.k == K::Local(v) => Some("com"),
                K::Int(0) if !self.facts().b.contains(e) => Some("clr"),
                _ => None,
            };
            if let Some(o) = op {
                self.emit(o, sl);
                return self.kill_var(v);
            }
        }
        if e.w == 2
            && !held(self)
            && let K::Bin(Op::Add, a, c) = &e.k
            && a.k == K::Local(v)
            && c.as_int() == Some(1)
        {
            let l = self.label();
            self.emit("inc", Arg::Slot(v, 1));
            self.kill_var(v);
            self.branch("bne", l);
            let w = self.w;
            self.w = w / 256.0;
            self.emit("inc", Arg::Slot(v, 0));
            self.w = w;
            return self.place(l);
        }
        // An address goes by way of X.
        let addr = matches!(e.k, K::Elem { .. } | K::Addr(..)) || matches!(&e.k, K::Call(f, _) if self.abis[*f].ret_ptr)
            || matches!(&e.k, K::Bin(Op::Add, a, c) if c.as_int().is_some() && (matches!(a.k, K::Elem { .. }) || self.facts().x.contains(a)))
            || self.vars[v].ptr && matches!(e.k, K::Load(_) | K::Local(_));
        if addr && !self.facts().d.contains(e) || self.facts().x.contains(e) {
            self.to_x(e);
            self.emit("stx", sl);
            self.kill_var(v);
            return self.fx().x.push(me);
        }
        self.ev(e);
        self.emit(if e.w == 2 { "std" } else { "stb" }, sl);
        self.kill_var(v);
        self.learn(&me)
    }
    fn store(&mut self, a: &Ex, e: &Ex) {
        let wide = e.w == 2;
        let sto = if wide { "std" } else { "stb" };
        let rmw = |g: &mut Self, m: &dyn Fn(&mut Self) -> Option<Arg>| {
            // One instruction on memory.
            if wide {
                return false;
            }
            let me = K::Load(Box::new(a.clone()));
            let op = match &e.k {
                K::Bin(op, x, c) if x.k == me => match (op, c.as_int()) {
                    (Op::Add, Some(1)) => "inc",
                    (Op::Add, Some(255)) => "dec",
                    (Op::Shl, Some(1)) => "asl",
                    (Op::ShrU, Some(1)) => "lsr",
                    _ => return false,
                },
                // It reads before it writes, which a device would notice.
                K::Int(0) if a.is_ours() => "clr",
                _ => return false,
            };
            let Some(m) = m(g) else { return false };
            g.emit(op, m);
            true
        };
        let r1 = |g: &mut Self| rmw(g, &|g| g.direct(a));
        let r2 = |g: &mut Self| rmw(g, &|g| Some(g.mode(a)));
        // Value first, address without D.
        let one = |g: &mut Self| {
            g.ev(e);
            let Some(m) = g.direct(a) else { return false };
            g.emit(sto, m);
            true
        };
        // Address in X first, value without X.
        let two = |g: &mut Self| {
            g.to_x(a);
            let n = g.ins.len();
            g.ev(e);
            if g.ins[n..].iter().any(|i| crate::asm::fx(i).defs & crate::asm::X != 0) {
                return false;
            }
            g.emit(sto, Arg::Ix(R::X, 0));
            true
        };
        // A pointer or constant in X, address with D.
        let xval = |g: &mut Self| {
            if !wide || !matches!(e.k, K::Addr(..) | K::Local(_) | K::Int(_) | K::Elem { .. }) {
                return false;
            }
            if let K::Local(v) = &e.k
                && let Some(r) = g.loc[*v]
            {
                let m = g.mode(a);
                g.emit(st(r), m);
                return true;
            }
            if let Some(m) = {
                g.to_x(e);
                let n = g.ins.len();
                g.direct(a).filter(|_| g.ins.len() == n)
            } {
                if m == Arg::Ix(R::X, 0) || matches!(m, Arg::Ix(R::X, _)) {
                    return false;
                }
                g.emit("stx", m);
                return true;
            }
            false
        };
        let three = |g: &mut Self| {
            g.ev(e);
            let t = g.temp();
            g.emit(sto, Arg::Slot(t, 0));
            g.to_x(a);
            g.emit(if wide { "ldd" } else { "ldb" }, Arg::Slot(t, 0));
            g.learn(e);
            g.free(t);
            g.emit(sto, Arg::Ix(R::X, 0));
            true
        };
        let four = |g: &mut Self| {
            g.to_x(a);
            let t = g.temp();
            g.emit("stx", Arg::Slot(t, 0));
            g.ev(e);
            g.emit(sto, Arg::SlotInd(t, 0));
            g.free(t);
            true
        };
        self.best(&[&r1, &r2, &one, &two, &xval, &three, &four]);
        // Which one ran shows in the last instruction.
        let last = self.ins.last().map(|i| i.op);
        self.kill_mem(a, e.w as i32);
        if last == Some(sto) && !a.is_io() && !a.has_call() && !e.has_load_of(a) {
            let me = Ex::load(e.w, a.clone());
            self.learn(&me)
        }
    }
    fn loop_(&mut self, l: &Loop) {
        // Start from what holds on entry; when a pass does not keep it, try with less.
        let s = self.snap();
        let mut start = self.facts();
        // Each turn reads the memory again: an interrupt may be what the loop waits for.
        start.all(&mut |e| !e.has_load());
        let tables = self.tables.len();
        for pass in 0..4 {
            self.back(&s);
            self.tables.truncate(tables);
            let (top, next, out) = (self.label(), self.label(), self.label());
            let test = self.label();
            let w = self.w;
            let entry = self.facts();
            let mut always = true;
            if l.top.is_some() && l.bot.is_none() {
                self.branch("bra", test);
                always = false;
                self.f = Some(start.clone())
            } else {
                self.f = Some(start.clone());
            }
            self.ins.push(Ins::label(top));
            self.nz = None;
            self.w = w * l.trips.clamp(1.0, 1000.0);
            self.lp.push((out, next));
            self.block(&l.body);
            self.lp.pop();
            self.place(next);
            self.block(&l.step);
            if !always {
                self.place(test);
            }
            match l.bot.as_ref().or(l.top.as_ref()) {
                Some(c) => self.cond(c, true, top),
                None => self.branch("bra", top),
            }
            let back = self.at.remove(&top).flatten();
            self.w = w;
            self.place(out);
            let Some(back) = back else { return };
            // Facts at the head must hold on every way into it.
            let ok = start.within(&back) && (!always || start.within(&entry));
            if ok {
                return;
            }
            start.meet(&back);
            if pass == 1 {
                start = Facts::default()
            }
        }
        unreachable!("loop facts settle")
    }
    fn switch(&mut self, e: &Ex, arms: &[(Vec<i32>, Vec<S>)], other: &[S], full: bool) {
        let end = self.label();
        let dflt = self.label();
        let labels: Vec<usize> = arms.iter().map(|_| self.label()).collect();
        let mut keys: Vec<(i32, usize)> = arms.iter().enumerate().flat_map(|(i, a)| a.0.iter().map(move |k| (*k, i))).collect();
        // Zero needs no comparison.
        keys.sort_by_key(|k| k.0 != 0);
        let max = keys.iter().map(|k| k.0).max().unwrap_or(0);
        // A byte underneath?
        let e = if let K::Zext(a) = &e.k && max < 256 { &**a } else { e };
        let bound = match &e.k {
            K::Bin(Op::And, _, m) => m.as_int(),
            _ => None,
        };
        let sealed = full || bound.is_some_and(|b| (0..=b).all(|k| keys.iter().any(|x| x.0 == k)));
        let table = keys.len() >= 5 && max < 64 && keys.len() as i32 * 2 > max;
        let high = matches!(&e.k, K::Hi(z) if !table && self.facts().d.contains(z));
        if !high {
            self.ev(e)
        }
        let w = self.w;
        if table {
            if !sealed {
                if e.w == 1 { self.emit("cmpb", Arg::Imm(max + 1)) } else { self.emit("cmpd", Arg::Imm(max + 1)) }
                self.branch("bhs", dflt)
            }
            let f = self.facts();
            self.emit("aslb", Arg::No);
            let t = self.label();
            self.emit("ldx", Arg::ImmSym(Sym::Label(t), 0));
            let list: Vec<usize> = (0..=max).map(|k| keys.iter().find(|x| x.0 == k).map_or(dflt, |x| labels[x.1])).collect();
            self.emit("jmp", Arg::IxRInd(R::X, R::B));
            let g = self.facts();
            if let Some(i) = self.ins.last_mut()
                && i.op == "jmp"
            {
                i.succ = list.clone()
            }
            let _ = f;
            for l in &list {
                self.note(*l, g.clone())
            }
            self.tables.push((t, list));
            self.f = None
        } else {
            for (n, (k, i)) in keys.iter().enumerate() {
                if sealed && n + 1 == keys.len() {
                    // The only one left.
                    self.branch("bra", labels[*i]);
                    break;
                }
                let c = Ex::cmp(Rel::Eq, e.clone(), Ex::int(e.w, *k));
                if e.has_io() || e.has_call() {
                    // Already in the register; do not evaluate again.
                    let r = if e.w == 1 { R::B } else { R::D };
                    self.emit(cmp(r), Arg::Imm(*k));
                    self.branch("beq", labels[*i])
                } else {
                    self.cond(&c, true, labels[*i])
                }
            }
            if self.f.is_some() {
                self.branch("bra", dflt)
            }
        }
        self.w = w / (arms.len() + 1) as f32;
        for ((_, b), l) in arms.iter().zip(&labels) {
            self.f = None;
            self.place(*l);
            self.block(b);
            self.branch("bra", end)
        }
        self.f = None;
        self.place(dflt);
        self.block(other);
        self.branch("bra", end);
        self.w = w;
        self.place(end)
    }
}
impl Ex {
    /// Reads memory that a store to `a` may change.
    fn has_load_of(&self, a: &Ex) -> bool {
        let me = root(a);
        self.any(&mut |x| match &x.k {
            K::Load(b) => match (me, root(b)) {
                (Some(p), Some(q)) => p.0 == q.0,
                _ => true,
            },
            _ => false,
        })
    }
}
#[allow(dead_code)]
fn unused(p: &Gen) -> usize {
    p.p.funcs.len()
}
