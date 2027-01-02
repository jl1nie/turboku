//! From the typed tree of a function to instructions of the m68k.
//!
//! This compiler says what is right, so it takes the plain way. Every variable has a place in the
//! frame, and so has everything that is worked out on the way; an expression is done from left to
//! right, as it is written. A number or an address that was worked out is in `d0`, made as wide as
//! the register by the sign of its type, so that all arithmetic is that of 32 bits and is cut to
//! its type behind it. What has two parts (a slice, a lent function) is in `d0` and `d1`. Anything
//! else is built in the place where it is wanted.
//!
//! How values are passed is told in M68K-KU.md; `Parcel` says it here.
use super::asm::{Arg, Ins, Item, Size};
use crate::ast::{BinOp, Lend, UnOp};
use crate::ir::V;
use crate::sema::{FnCx, TE, TEK, TS, Ty, subst};
use crate::{Res, err};

/// A function that is done. Names in it lead to others, to variables and texts, and to `rt.s`.
#[derive(Debug, Clone)]
pub struct Func {
    pub name: String,
    pub items: Vec<Item>,
}
/// The name of a text of the program.
pub fn text_name(n: usize) -> String {
    format!("str.{n}")
}

/// Where something is in memory, to look there more than once.
#[derive(Debug, Clone)]
enum Mem {
    /// In the frame of this function: so far from `a6`.
    Frame(i32),
    /// In the frame of a function around this closure.
    Outer(usize, i32),
    Name(String, i32),
    /// So far behind the address that is in the frame at this place.
    At(i32, i32),
}
impl Mem {
    fn on(&self, n: u32) -> Mem {
        let n = n as i32;
        match self {
            Mem::Frame(o) => Mem::Frame(o + n),
            Mem::Outer(l, o) => Mem::Outer(*l, o + n),
            Mem::Name(s, o) => Mem::Name(s.clone(), o + n),
            Mem::At(p, o) => Mem::At(*p, o + n),
        }
    }
}
/// How a value of a type is held.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Shape {
    Nothing,
    /// So many bytes in a register, with a sign.
    Number(u32, bool),
    Address,
    /// An address and a number, or two addresses if the bool is set.
    Two(bool),
    /// An enum of which each variant has one number or address at the most.
    Small,
    Memory,
}
/// One word of what a function gets, and whether it goes the way of addresses.
struct Parcel { at: Mem, address: bool }
/// Where the words go: into `d0` `d1` or `a0` `a1`, and the rest onto the stack.
#[derive(Default)]
struct Ways { numbers: u8, addresses: u8, stack: u32 }
impl Ways {
    /// A register, or the number of the place on the stack.
    fn next(&mut self, address: bool) -> Result<Arg, u32> {
        let n = if address { &mut self.addresses } else { &mut self.numbers };
        if *n < 2 {
            *n += 1;
            return Ok(if address { Arg::A(*n - 1) } else { Arg::D(*n - 1) });
        }
        self.stack += 1;
        Err(self.stack - 1)
    }
}
/// A variable: in which frame, where there, and whether only the address of its value is there.
#[derive(Debug, Clone, Copy)]
struct Home { level: usize, at: i32, boxed: bool }

/// The function and its closures.
pub(crate) fn function(f: &mut FnCx, name: &str, params: usize, ret: &Ty, body: &[TS]) -> Res<Vec<Func>> {
    let clos = std::mem::take(&mut f.clos);
    let mut used = vec![0u32; clos.len() + 1];
    let mut homes = vec![];
    for v in &f.vars {
        let ty = f.res(&v.ty);
        let boxed = v.param && shape(f, &ty) == Shape::Memory;
        let size = if boxed { 4 } else { f.cx.size(&ty, v.line)? };
        let n = &mut used[v.level];
        *n += size.next_multiple_of(4);
        homes.push(Home { level: v.level, at: -(*n as i32), boxed });
    }
    let up: Vec<(usize, V)> = clos.iter().map(|k| (k.parent, k.env)).collect();
    let mut out = vec![];
    for (level, all) in used.into_iter().enumerate() {
        let k = level.checked_sub(1).map(|n| &clos[n]);
        let mut g = Gen {
            f, name, homes: &homes, up: &up, level, items: vec![], labels: 0, used: all, most: all, loops: vec![],
            ret: k.map_or(ret.clone(), |k| k.ty.ret.clone()), out: None,
        };
        let params: Vec<V> = k.map_or((0..params).collect(), |k| k.params.clone());
        g.begin(&params, k.map(|k| k.env))?;
        g.block(k.map_or(body, |k| &k.body))?;
        out.push(g.end());
    }
    f.clos = clos;
    Ok(out)
}
pub fn closure_name(f: &str, n: usize) -> String {
    format!("{f}.{}fn", n + 1)
}
fn shape(f: &FnCx, t: &Ty) -> Shape {
    let t = f.res(t);
    match &t {
        Ty::Void => Shape::Nothing,
        Ty::Ptr(_) | Ty::Lent(..) | Ty::Ref(_) | Ty::Fn(_) => Shape::Address,
        Ty::Slice(..) => Shape::Two(false),
        Ty::Clo(_) => Shape::Two(true),
        Ty::Bool => Shape::Number(1, false),
        t if t.int() => Shape::Number(f.cx.size(t, 0).unwrap(), t.signed()),
        Ty::Enum(..) if f.cx.niche(&t).is_some() => Shape::Address,
        Ty::Enum(i, a) => {
            let v = &f.cx.enums[*i].variants;
            if f.cx.enums[*i].node {
                Shape::Memory
            } else if v.iter().all(|v| v.1.is_empty()) {
                Shape::Number(1, false)
            } else if v.iter().all(|v| v.1.len() < 2 && v.1.iter().all(|t| matches!(shape(f, &subst(t, a)), Shape::Number(..) | Shape::Address))) {
                Shape::Small
            } else {
                Shape::Memory
            }
        }
        _ => Shape::Memory,
    }
}
const WIDE: &str = "a 32-bit value cannot be used here (index, range, match, pointer step); convert it, like u16(x)";

struct Gen<'a, 'b> {
    f: &'a FnCx<'b>,
    name: &'a str,
    homes: &'a [Home],
    /// Of each closure the level around it, and the variable with the address of its frame.
    up: &'a [(usize, V)],
    level: usize,
    items: Vec<Item>,
    labels: u32,
    /// Bytes of the frame in use, and the most so far.
    used: u32,
    most: u32,
    /// Where `break` and `continue` go.
    loops: Vec<(String, String)>,
    ret: Ty,
    /// Holds the address where the result goes.
    out: Option<i32>,
}
use Arg::{A, D, Imm};
const FP: u8 = 6;
const SP: u8 = 7;
impl Gen<'_, '_> {
    // ---- instructions ----
    fn put(&mut self, op: &'static str, size: Option<Size>, args: Vec<Arg>) {
        self.items.push(Item::Ins(Ins { op, size, args }))
    }
    fn l(&mut self, op: &'static str, a: Arg, b: Arg) {
        self.put(op, Some(Size::L), vec![a, b])
    }
    fn label(&mut self) -> String {
        self.labels += 1;
        format!("L{}", self.labels)
    }
    fn here(&mut self, l: &str) {
        self.items.push(Item::Label(l.into()))
    }
    fn go(&mut self, op: &'static str, l: &str) {
        self.put(op, None, vec![Arg::Label(l.into(), 0)])
    }
    /// So many bytes of the frame, at a multiple of 4.
    fn room(&mut self, size: u32) -> i32 {
        self.used += size.next_multiple_of(4);
        self.most = self.most.max(self.used);
        -(self.used as i32)
    }
    /// What is worked out in here leaves nothing in the frame.
    fn brief<T>(&mut self, f: impl FnOnce(&mut Self) -> Res<T>) -> Res<T> {
        let was = self.used;
        let r = f(self);
        self.used = was;
        r
    }
    /// The operand for a place. It may need this address register.
    fn ea(&mut self, m: &Mem, a: u8) -> Arg {
        match m {
            Mem::Frame(o) => Arg::Disp(FP, *o),
            Mem::Name(n, o) => Arg::Sym(n.clone(), *o),
            Mem::At(p, o) => {
                self.l("move", Arg::Disp(FP, *p), A(a));
                Arg::Disp(a, *o)
            }
            Mem::Outer(level, o) => {
                let (mut at, mut from) = (self.level, FP);
                while at != *level {
                    let (up, env) = self.up[at - 1];
                    self.l("move", Arg::Disp(from, self.homes[env].at), A(a));
                    (at, from) = (up, a);
                }
                Arg::Disp(a, *o)
            }
        }
    }
    fn address(&mut self, m: &Mem, to: u8) {
        let x = self.ea(m, to);
        self.l("lea", x, A(to))
    }
    fn size_of(n: u32) -> Size {
        match n { 1 => Size::B, 2 => Size::W, _ => Size::L }
    }
    fn shape(&self, t: &Ty) -> Shape {
        shape(self.f, t)
    }
    fn size(&self, t: &Ty, line: u32) -> Res<u32> {
        self.f.cx.size(&self.f.res(t), line)
    }
    /// Cuts what is in the register to its type, and makes it as wide as the register.
    fn cut(&mut self, s: Shape, r: u8) {
        match s {
            Shape::Number(1, true) => self.put("extb", Some(Size::L), vec![D(r)]),
            Shape::Number(2, true) => self.put("ext", Some(Size::L), vec![D(r)]),
            Shape::Number(1, false) => self.l("and", Imm(0xff), D(r)),
            Shape::Number(2, false) => self.l("and", Imm(0xffff), D(r)),
            _ => (),
        }
    }
    fn load(&mut self, m: &Mem, s: Shape, r: u8) {
        let n = if let Shape::Number(n, _) = s { n } else { 4 };
        let x = self.ea(m, 0);
        self.put("move", Some(Self::size_of(n)), vec![x, D(r)]);
        self.cut(s, r)
    }
    fn store(&mut self, r: u8, m: &Mem, s: Shape) {
        let n = if let Shape::Number(n, _) = s { n } else { 4 };
        let x = self.ea(m, 1);
        self.put("move", Some(Self::size_of(n)), vec![D(r), x])
    }
    /// Keeps `d0`.
    fn keep(&mut self) -> Mem {
        let m = Mem::Frame(self.room(4));
        self.store(0, &m, Shape::Address);
        m
    }
    /// A place behind the address in `d0`.
    fn behind(&mut self) -> Mem {
        let p = self.room(4);
        self.store(0, &Mem::Frame(p), Shape::Address);
        Mem::At(p, 0)
    }
    fn copy(&mut self, from: &Mem, to: &Mem, n: u32) {
        if n > 32 {
            self.address(from, 0);
            self.address(to, 1);
            let l = self.label();
            self.l("move", Imm(n as i64 / 4), D(0));
            self.here(&l);
            self.l("move", Arg::Post(0), Arg::Post(1));
            self.l("subq", Imm(1), D(0));
            self.go("bne", &l);
            for (k, s) in [(2, Size::W), (1, Size::B)] {
                if n & k != 0 { self.put("move", Some(s), vec![Arg::Post(0), Arg::Post(1)]) }
            }
            return;
        }
        let (a, b) = (self.ea(from, 0), self.ea(to, 1));
        let on = |a: &Arg, n: u32| match a {
            Arg::Disp(r, o) => Arg::Disp(*r, o + n as i32),
            Arg::Sym(s, o) => Arg::Sym(s.clone(), o + n as i32),
            _ => unreachable!(),
        };
        let mut at = 0;
        while at < n {
            let k = match n - at { 1 => 1, 2 | 3 => 2, _ => 4 };
            self.put("move", Some(Self::size_of(k)), vec![on(&a, at), on(&b, at)]);
            at += k
        }
    }
    // ---- the function ----
    fn begin(&mut self, params: &[V], env: Option<V>) -> Res<()> {
        // How much is known at the end.
        self.put("link", None, vec![]);
        let mut ways = Ways::default();
        let mut late = vec![];
        let mut get = |g: &mut Self, m: Mem, s: Shape| match ways.next(matches!(s, Shape::Address)) {
            Ok(Arg::A(r)) => {
                let x = g.ea(&m, 1);
                g.l("move", A(r), x)
            }
            Ok(Arg::D(r)) => g.store(r, &m, s),
            Ok(_) => unreachable!(),
            Err(n) => late.push((n, m, s)),
        };
        let mut small = vec![];
        for &v in params {
            let (ty, h) = (self.f.res(&self.f.vars[v].ty), self.homes[v]);
            let m = Mem::Frame(h.at);
            match self.shape(&ty) {
                _ if h.boxed => get(self, m, Shape::Address),
                s @ (Shape::Number(..) | Shape::Address) => get(self, m, s),
                Shape::Two(both) => {
                    get(self, m.clone(), Shape::Address);
                    get(self, m.on(4), if both { Shape::Address } else { Shape::Number(4, false) })
                }
                Shape::Small => {
                    let (x, t) = (Mem::Frame(self.room(4)), Mem::Frame(self.room(4)));
                    get(self, x.clone(), Shape::Number(4, false));
                    get(self, t.clone(), Shape::Number(4, false));
                    small.push((x, t, m, ty))
                }
                Shape::Nothing | Shape::Memory => unreachable!(),
            }
        }
        if self.shape(&self.ret.clone()) == Shape::Memory {
            let p = self.room(4);
            get(self, Mem::Frame(p), Shape::Address);
            self.out = Some(p)
        }
        if let Some(e) = env {
            get(self, Mem::Frame(self.homes[e].at), Shape::Address)
        }
        for (n, m, s) in late {
            self.load(&Mem::Frame(8 + 4 * n as i32), Shape::Address, 0);
            self.store(0, &m, s)
        }
        for (x, t, m, ty) in small {
            self.load(&x, Shape::Address, 0);
            self.load(&t, Shape::Address, 1);
            self.join(&ty, &m)?
        }
        Ok(())
    }
    fn end(mut self) -> Func {
        self.leave();
        let n = -(self.most as i64);
        let size = if n < -32768 { Size::L } else { Size::W };
        self.items[0] = Item::Ins(Ins { op: "link", size: Some(size), args: vec![A(FP), Imm(n)] });
        Func { name: if self.level == 0 { self.name.into() } else { closure_name(self.name, self.level - 1) }, items: self.items }
    }
    fn leave(&mut self) {
        self.put("unlk", None, vec![A(FP)]);
        self.put("rts", None, vec![])
    }
    // ---- small enums ----
    /// What to do with the value of each variant, by the tag in `d1`.
    fn each_value(&mut self, t: &Ty, f: &mut dyn FnMut(&mut Self, u32, Shape)) -> Res<()> {
        let Ty::Enum(i, a) = self.f.res(t) else { unreachable!() };
        let end = self.label();
        for (n, v) in self.f.cx.enums[i].variants.clone().iter().enumerate() {
            let [x] = &v.1[..] else { continue };
            let off = self.f.cx.layout(&self.f.res(t), Some(n), 0)?.0[0];
            let next = self.label();
            self.put("cmp", Some(Size::B), vec![Imm(n as u8 as i8 as i64), D(1)]);
            self.go("bne", &next);
            let s = self.shape(&subst(x, &a));
            f(self, off, s);
            self.go("bra", &end);
            self.here(&next)
        }
        self.here(&end);
        Ok(())
    }
    /// The value in `d0` and the tag in `d1` go to a place.
    fn join(&mut self, t: &Ty, m: &Mem) -> Res<()> {
        self.store(1, m, Shape::Number(1, false));
        self.each_value(t, &mut |g, off, s| g.store(0, &m.on(off), s))
    }
    /// They come from there.
    fn split(&mut self, t: &Ty, m: &Mem) -> Res<()> {
        self.load(m, Shape::Number(1, false), 1);
        self.each_value(t, &mut |g, off, s| g.load(&m.on(off), s, 0))
    }
    // ---- places ----
    fn var(&mut self, v: V) -> Mem {
        let h = self.homes[v];
        let m = if h.level == self.level { Mem::Frame(h.at) } else { Mem::Outer(h.level, h.at) };
        if !h.boxed {
            return m;
        }
        if let Mem::Frame(o) = m {
            return Mem::At(o, 0);
        }
        self.load(&m, Shape::Address, 0);
        self.behind()
    }
    fn place(&mut self, e: &TE) -> Res<Mem> {
        Ok(match &e.k {
            TEK::Local(v) => self.var(*v),
            TEK::Global(g) => Mem::Name(self.f.cx.globals[*g].0.clone(), 0),
            TEK::Deref(p) => {
                self.val(p)?;
                self.behind()
            }
            TEK::Field(b, n) => {
                let off = self.f.cx.layout(&self.f.res(&b.ty), None, e.line)?.0[*n];
                self.place(b)?.on(off)
            }
            TEK::Index(b, i, inside) => {
                let base = if *inside { self.place(b)? } else {
                    self.val(b)?;
                    self.behind()
                };
                let size = self.size(&e.ty, e.line)?;
                if self.f.res(&i.ty).wide() {
                    return err(i.line, WIDE);
                }
                if let TEK::Int(n) = i.k {
                    return Ok(if let (Ok(n), true) = (u32::try_from(n * size as i64), n >= 0) && n < 0x1000_0000 { base.on(n) } else {
                        self.address(&base, 0);
                        self.l("add", Imm((n * size as i64) as i32 as i64), A(0));
                        self.l("move", A(0), D(0));
                        self.behind()
                    });
                }
                self.val(i)?;
                self.times(size);
                self.address(&base, 0);
                self.l("add", A(0), D(0));
                self.behind()
            }
            // What is made on the spot, of which a part is wanted.
            _ => self.made(e)?,
        })
    }
    /// A value in a place of its own.
    fn made(&mut self, e: &TE) -> Res<Mem> {
        let n = self.size(&e.ty, e.line)?;
        let m = Mem::Frame(self.room(n));
        self.into(e, &m)?;
        Ok(m)
    }
    /// Where a value is, or is put.
    fn seen(&mut self, e: &TE) -> Res<Mem> {
        if e.place() { self.place(e) } else { self.made(e) }
    }
    /// `d0` times a number.
    fn times(&mut self, n: u32) {
        match n {
            1 => (),
            n if n.is_power_of_two() && n <= 256 => self.l("lsl", Imm(n.trailing_zeros() as i64), D(0)),
            n => self.l("muls", Imm(n as i64), D(0)),
        }
    }
    // ---- values ----
    /// Puts a value into a place that nothing in it looks at.
    fn into(&mut self, e: &TE, to: &Mem) -> Res<()> {
        match self.shape(&e.ty) {
            Shape::Nothing => return self.drop_it(e),
            s @ (Shape::Number(..) | Shape::Address) => {
                self.val(e)?;
                self.store(0, to, s);
                return Ok(());
            }
            Shape::Two(_) => {
                self.two(e)?;
                self.store(0, to, Shape::Address);
                self.store(1, &to.on(4), Shape::Address);
                return Ok(());
            }
            Shape::Small | Shape::Memory => (),
        }
        let ty = self.f.res(&e.ty);
        match &e.k {
            TEK::Do(b, v) => {
                self.stmts(b)?;
                self.into(v, to)
            }
            TEK::Empty => self.none(to, &ty, false, e.line),
            TEK::Make(tag, args) => {
                let off = self.f.cx.layout(&ty, *tag, e.line)?.0;
                for (a, o) in args.iter().zip(off) {
                    self.brief(|g| g.into(a, &to.on(o)))?
                }
                if let Some(t) = tag {
                    self.l("move", Imm(*t as i64), D(0));
                    self.store(0, to, Shape::Number(1, false))
                }
                Ok(())
            }
            TEK::Call(..) | TEK::CallP(..) => {
                self.call(e, Some(to))?;
                if self.shape(&ty) == Shape::Small { self.join(&ty, to) } else { Ok(()) }
            }
            TEK::Replace(p, v) => {
                let n = self.size(&ty, e.line)?;
                let new = self.made(v)?;
                let p = self.place(p)?;
                self.copy(&p, to, n);
                self.copy(&new, &p, n);
                Ok(())
            }
            _ if e.place() => {
                let n = self.size(&ty, e.line)?;
                let p = self.place(e)?;
                self.copy(&p, to, n);
                Ok(())
            }
            _ => err(e.line, "internal: a value without a way to make it"),
        }
    }
    /// A number or an address, into `d0`.
    fn val(&mut self, e: &TE) -> Res<()> {
        let was = self.used;
        let r = self.val_(e);
        self.used = was;
        r
    }
    fn val_(&mut self, e: &TE) -> Res<()> {
        let s = self.shape(&e.ty);
        match s {
            Shape::Number(..) | Shape::Address => (),
            Shape::Two(_) => return err(e.line, format!("a {} cannot be used here; take .len or an element", self.f.cx.show(&self.f.res(&e.ty)))),
            _ => return err(e.line, "arrays and structs are not values; take a pointer with &"),
        }
        match &e.k {
            TEK::Int(v) => self.l("move", Imm(*v as i32 as i64), D(0)),
            TEK::Str(n) => self.l("move", Arg::ImmSym(text_name(*n), 0), D(0)),
            TEK::Func(f) => self.l("move", Arg::ImmSym(self.f.cx.fn_name(*f), 0), D(0)),
            TEK::Closure(n) => self.l("move", Arg::ImmSym(closure_name(self.name, *n), 0), D(0)),
            TEK::Local(_) | TEK::Global(_) | TEK::Deref(_) | TEK::Index(..) | TEK::Field(..) => {
                let m = self.place(e)?;
                self.load(&m, s, 0)
            }
            TEK::Addr(a, _) => {
                let m = self.place(a)?;
                self.address(&m, 0);
                self.l("move", A(0), D(0))
            }
            TEK::Do(b, v) => {
                self.stmts(b)?;
                self.val(v)?
            }
            TEK::Show(x, how, to) => {
                let e = self.f.shown(x, *how, to)?;
                self.val(&e)?
            }
            TEK::Half(a, first) => {
                self.two(a)?;
                if !first { self.l("move", D(1), D(0)) }
            }
            TEK::Check(v, n, last) => {
                // One below zero is a large one without its sign.
                self.val(v)?;
                let v = self.keep();
                self.val(n)?;
                self.l("move", D(0), D(1));
                self.load(&v, Shape::Address, 0);
                self.l("cmp", D(1), D(0));
                let ok = self.label();
                self.go(if *last { "bls" } else { "bcs" }, &ok);
                self.put("jsr", None, vec![Arg::Sym("range.".into(), 0)]);
                self.here(&ok)
            }
            TEK::Call(..) | TEK::CallP(..) => self.call(e, None)?,
            TEK::Replace(p, v) => {
                self.val(v)?;
                let new = self.keep();
                let p = self.place(p)?;
                self.load(&p, s, 0);
                let old = self.keep();
                self.load(&new, Shape::Address, 0);
                self.store(0, &p, s);
                self.load(&old, Shape::Address, 0)
            }
            TEK::Make(tag, args) => match args.first() {
                // The address itself, or 0.
                Some(a) => self.val(a)?,
                None if s == Shape::Address => self.l("move", Imm(0), D(0)),
                None => self.l("move", Imm(tag.unwrap() as i64), D(0)),
            },
            TEK::Cast(a) => {
                self.val(a)?;
                self.cut(s, 0)
            }
            TEK::Un(op, a) => {
                self.val(a)?;
                match op {
                    UnOp::Neg => self.put("neg", Some(Size::L), vec![D(0)]),
                    UnOp::Not => self.put("not", Some(Size::L), vec![D(0)]),
                    UnOp::LNot => self.l("eor", Imm(1), D(0)),
                }
                self.cut(s, 0)
            }
            TEK::Bin(op @ (BinOp::LAnd | BinOp::LOr), a, b) => {
                let end = self.label();
                self.val(a)?;
                self.put("tst", Some(Size::L), vec![D(0)]);
                self.go(if *op == BinOp::LAnd { "beq" } else { "bne" }, &end);
                self.val(b)?;
                self.here(&end)
            }
            TEK::Bin(op, a, b) => {
                self.val(a)?;
                let x = self.keep();
                self.val(b)?;
                self.l("move", D(0), D(1));
                self.load(&x, Shape::Address, 0);
                self.work(*op, &a.ty, b)?
            }
            TEK::Slice(..) | TEK::Empty => return err(e.line, "give this to a variable or a parameter"),
            TEK::Panic(_) => return err(e.line, "panic gives no value; it stands on its own"),
            TEK::At(_) | TEK::Is(..) | TEK::Plain(_) => unreachable!(),
        }
        Ok(())
    }
    /// `d0` with `d1`, which is the value of `b`.
    fn work(&mut self, op: BinOp, ty: &Ty, b: &TE) -> Res<()> {
        let (ty, s) = (self.f.res(ty), self.shape(ty));
        let signed = ty.signed();
        match op {
            BinOp::Add | BinOp::Sub => {
                if let Ty::Ptr(t) = &ty {
                    if self.f.res(&b.ty).wide() {
                        return err(b.line, WIDE);
                    }
                    let n = self.size(t, b.line)?;
                    self.put("exg", None, vec![D(0), D(1)]);
                    self.times(n);
                    self.put("exg", None, vec![D(0), D(1)])
                }
                self.l(if op == BinOp::Add { "add" } else { "sub" }, D(1), D(0))
            }
            BinOp::Mul => self.l("muls", D(1), D(0)),
            BinOp::And => self.l("and", D(1), D(0)),
            BinOp::Or => self.l("or", D(1), D(0)),
            BinOp::Xor => self.l("eor", D(1), D(0)),
            BinOp::Div | BinOp::Rem => {
                self.put("jsr", None, vec![Arg::Sym(if signed { "divs." } else { "divu." }.into(), 0)]);
                if op == BinOp::Rem { self.l("move", D(1), D(0)) }
            }
            BinOp::Shl | BinOp::Shr => {
                // The processor looks at six bits of how far.
                let (far, end) = (self.label(), self.label());
                let by = match (op, signed) { (BinOp::Shl, _) => "lsl", (_, true) => "asr", _ => "lsr" };
                self.l("cmp", Imm(32), D(1));
                self.go("bcc", &far);
                self.l(by, D(1), D(0));
                self.go("bra", &end);
                self.here(&far);
                if by == "asr" {
                    self.l("move", Imm(31), D(1));
                    self.l("asr", D(1), D(0))
                } else {
                    self.l("move", Imm(0), D(0))
                }
                self.here(&end)
            }
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                self.l("cmp", D(1), D(0));
                let op = match (op, signed) {
                    (BinOp::Eq, _) => "seq",
                    (BinOp::Ne, _) => "sne",
                    (BinOp::Lt, true) => "slt",
                    (BinOp::Le, true) => "sle",
                    (BinOp::Gt, true) => "sgt",
                    (BinOp::Ge, true) => "sge",
                    (BinOp::Lt, false) => "scs",
                    (BinOp::Le, false) => "sls",
                    (BinOp::Gt, false) => "shi",
                    _ => "scc",
                };
                self.put(op, None, vec![D(0)]);
                self.l("and", Imm(1), D(0));
                return Ok(());
            }
            BinOp::LAnd | BinOp::LOr => unreachable!(),
        }
        self.cut(s, 0);
        Ok(())
    }
    /// A slice or a lent function, into `d0` and `d1`.
    fn two(&mut self, e: &TE) -> Res<()> {
        let was = self.used;
        let r = self.two_(e);
        self.used = was;
        r
    }
    fn two_(&mut self, e: &TE) -> Res<()> {
        match &e.k {
            TEK::Do(b, v) => {
                self.stmts(b)?;
                self.two(v)?
            }
            TEK::Slice(p, n) => {
                self.val(p)?;
                let p = self.keep();
                self.val(n)?;
                self.l("move", D(0), D(1));
                self.load(&p, Shape::Address, 0)
            }
            TEK::Cast(a) => self.two(a)?,
            TEK::Call(..) | TEK::CallP(..) => self.call(e, None)?,
            TEK::Replace(p, v) => {
                let new = self.made(v)?;
                let p = self.place(p)?;
                let old = Mem::Frame(self.room(8));
                self.copy(&p, &old, 8);
                self.copy(&new, &p, 8);
                self.pair(&old)
            }
            // Where its variables are: in the frame of this function.
            TEK::Closure(n) => {
                self.l("move", Arg::ImmSym(closure_name(self.name, *n), 0), D(0));
                self.l("move", A(FP), D(1))
            }
            TEK::Plain(f) => {
                self.val(f)?;
                self.l("move", Imm(0), D(1))
            }
            _ if e.place() => {
                let m = self.place(e)?;
                self.pair(&m)
            }
            _ => return err(e.line, "internal: a slice without a way to make it"),
        }
        Ok(())
    }
    fn pair(&mut self, m: &Mem) {
        self.load(m, Shape::Address, 0);
        self.load(&m.on(4), Shape::Address, 1)
    }
    /// A call. A number or an address it gives is in `d0` then, and what has two parts in `d0` and
    /// `d1`; something larger is at `to`.
    fn call(&mut self, e: &TE, to: Option<&Mem>) -> Res<()> {
        let was = self.used;
        // What is called through a value comes before the arguments.
        let (args, through, env) = match &e.k {
            TEK::Call(_, args) => (args, None, None),
            TEK::CallP(f, args) if matches!(self.f.res(&f.ty), Ty::Clo(_)) => {
                let f = self.made(f)?;
                (args, Some(f.clone()), Some(f.on(4)))
            }
            TEK::CallP(f, args) => {
                self.val(f)?;
                (args, Some(self.keep()), None)
            }
            _ => unreachable!(),
        };
        let mut all: Vec<Parcel> = vec![];
        for a in args {
            let ty = self.f.res(&a.ty);
            match self.shape(&ty) {
                s @ (Shape::Number(..) | Shape::Address) => {
                    self.val(a)?;
                    all.push(Parcel { at: self.keep(), address: s == Shape::Address })
                }
                Shape::Two(both) => {
                    let m = self.made(a)?;
                    all.extend([Parcel { at: m.clone(), address: true }, Parcel { at: m.on(4), address: both }])
                }
                Shape::Small => {
                    let m = self.made(a)?;
                    self.split(&ty, &m)?;
                    let x = self.keep();
                    let t = Mem::Frame(self.room(4));
                    self.store(1, &t, Shape::Address);
                    all.extend([Parcel { at: x, address: false }, Parcel { at: t, address: false }])
                }
                Shape::Memory => {
                    // What has an owner is given away, so its own place can go along.
                    let m = if let (TEK::Local(v), true) = (&a.k, self.f.cx.own(&ty)) { self.var(*v) } else { self.made(a)? };
                    self.address(&m, 0);
                    self.l("move", A(0), D(0));
                    all.push(Parcel { at: self.keep(), address: true })
                }
                Shape::Nothing => return err(a.line, "internal: nothing as an argument"),
            }
        }
        let s = self.shape(&e.ty);
        if s == Shape::Memory {
            let m = match to {
                Some(m) => m.clone(),
                None => {
                    let n = self.size(&e.ty, e.line)?;
                    Mem::Frame(self.room(n))
                }
            };
            self.address(&m, 0);
            self.l("move", A(0), D(0));
            all.push(Parcel { at: self.keep(), address: true })
        }
        all.extend(env.map(|m| Parcel { at: m, address: true }));
        let mut ways = Ways::default();
        let all: Vec<_> = all.into_iter().map(|p| (ways.next(p.address), p.at)).collect();
        // The last one first, so that the first one is at the top.
        for (_, m) in all.iter().rev().filter(|p| p.0.is_err()) {
            let x = self.ea(m, 0);
            self.l("move", x, Arg::Pre(SP))
        }
        // No register is free for the address of a function that is a value, so it is returned to.
        let back = self.label();
        if let Some(m) = &through {
            self.put("pea", None, vec![Arg::PcRel(back.clone(), 0)]);
            let x = self.ea(m, 0);
            self.l("move", x, Arg::Pre(SP))
        }
        for (r, m) in &all {
            if let Ok(r) = r {
                let x = self.ea(m, 0);
                self.l("move", x, r.clone())
            }
        }
        match &e.k {
            TEK::Call(f, _) => self.put("jsr", None, vec![Arg::Sym(self.f.cx.fn_name(*f), 0)]),
            _ => self.put("rts", None, vec![]),
        }
        self.here(&back);
        if ways.stack != 0 {
            self.l("lea", Arg::Disp(SP, 4 * ways.stack as i32), A(SP))
        }
        match s {
            Shape::Number(..) => self.cut(s, 0),
            Shape::Address => self.l("move", A(0), D(0)),
            Shape::Two(_) => {
                self.l("move", D(0), D(1));
                self.l("move", A(0), D(0))
            }
            _ => (),
        }
        self.used = was;
        Ok(())
    }
    /// Works it out and lets it go.
    fn drop_it(&mut self, e: &TE) -> Res<()> {
        match &e.k {
            TEK::Do(b, v) => {
                self.stmts(b)?;
                if v.calls() { self.drop_it(v) } else { Ok(()) }
            }
            TEK::Show(x, how, to) => {
                let e = self.f.shown(x, *how, to)?;
                self.drop_it(&e)
            }
            TEK::Panic(t) => {
                self.val(t)?;
                self.l("move", D(0), A(0));
                self.put("jsr", None, vec![Arg::Sym("panic.".into(), 0)]);
                Ok(())
            }
            _ => match self.shape(&e.ty) {
                Shape::Nothing => self.call(e, None),
                Shape::Number(..) | Shape::Address => self.val(e),
                Shape::Two(_) => self.two(e),
                Shape::Small | Shape::Memory => self.made(e).map(|_| ()),
            },
        }
    }
    /// Lists in a new variable start with nothing in them. Next to an array, or in one, nobody looks
    /// whether something was put there before it is read (`unseen`): slices, enums and bools start as
    /// in a global then.
    fn none(&mut self, m: &Mem, t: &Ty, unseen: bool, line: u32) -> Res<()> {
        let zero = |g: &mut Self, m: &Mem, n: u32| {
            g.l("move", Imm(0), D(0));
            g.store(0, m, Shape::Number(n, false))
        };
        match t {
            Ty::List(n, _) => zero(self, m, match n { 0..256 => 1, 256..0x10000 => 2, _ => 4 }),
            Ty::Enum(..) if self.f.cx.niche(t).is_some() => zero(self, m, 4),
            Ty::Slice(..) if unseen => zero(self, &m.on(4), 4),
            Ty::Bool if unseen => zero(self, m, 1),
            Ty::Enum(i, a) if unseen => {
                zero(self, m, 1);
                let off = self.f.cx.layout(t, Some(0), line)?.0;
                for (n, o) in off.into_iter().enumerate() {
                    let x = subst(&self.f.cx.enums[*i].variants[0].1[n], a);
                    self.none(&m.on(o), &x, unseen, line)?
                }
            }
            Ty::Struct(i, a) => {
                let off = self.f.cx.layout(t, None, line)?.0;
                for (n, o) in off.into_iter().enumerate() {
                    let x = subst(&self.f.cx.structs[*i].fields[n].1, a);
                    self.none(&m.on(o), &x, unseen, line)?
                }
            }
            Ty::Arr(n, x) => self.brief(|g| {
                let size = g.size(x, line)?;
                let (p, c) = (g.room(4), Mem::Frame(g.room(4)));
                let (was, top) = (g.items.len(), g.label());
                g.address(m, 0);
                g.l("move", A(0), D(0));
                g.store(0, &Mem::Frame(p), Shape::Address);
                g.l("move", Imm(*n as i64), D(0));
                g.store(0, &c, Shape::Address);
                g.here(&top);
                let start = g.items.len();
                g.none(&Mem::At(p, 0), x, unseen, line)?;
                if g.items.len() == start {
                    // Nothing in it starts as something.
                    g.items.truncate(was);
                    return Ok(());
                }
                g.l("add", Imm(size as i64), Arg::Disp(FP, p));
                let Mem::Frame(c) = c else { unreachable!() };
                g.l("subq", Imm(1), Arg::Disp(FP, c));
                g.go("bne", &top);
                Ok(())
            })?,
            _ => (),
        }
        Ok(())
    }
    // ---- statements ----
    fn block(&mut self, b: &[TS]) -> Res<()> {
        b.iter().try_for_each(|s| self.brief(|g| g.stmt(s)))
    }
    /// Those in front of a value: what it needs of the frame is still in use.
    fn stmts(&mut self, b: &[TS]) -> Res<()> {
        self.block(b)
    }
    /// Goes there when the condition does not hold.
    fn unless(&mut self, c: &TE, l: &str) -> Res<()> {
        self.val(c)?;
        self.put("tst", Some(Size::L), vec![D(0)]);
        self.go("beq", l);
        Ok(())
    }
    /// A loop: `top`, what is in it, what comes after each turn, and its end.
    fn turns(&mut self, top: impl FnOnce(&mut Self, &str) -> Res<()>, body: impl FnOnce(&mut Self) -> Res<()>, step: impl FnOnce(&mut Self, &str) -> Res<()>) -> Res<()> {
        let (start, next, end) = (self.label(), self.label(), self.label());
        self.here(&start);
        top(self, &end)?;
        self.loops.push((end.clone(), next.clone()));
        body(self)?;
        self.loops.pop();
        self.here(&next);
        step(self, &end)?;
        self.go("bra", &start);
        self.here(&end);
        Ok(())
    }
    fn stmt(&mut self, s: &TS) -> Res<()> {
        match s {
            TS::Init(l, e) => {
                let m = self.place(l)?;
                self.into(e, &m)
            }
            TS::Set(l, e) => {
                // The value first, and then the place. It may look at what is there.
                let m = if let (true, TEK::Local(_)) = (matches!(self.shape(&e.ty), Shape::Number(..) | Shape::Address), &l.k) {
                    let m = self.place(l)?;
                    return self.into(e, &m);
                } else { self.made(e)? };
                let n = self.size(&e.ty, e.line)?;
                let to = self.place(l)?;
                self.copy(&m, &to, n);
                Ok(())
            }
            TS::Update(l, e) => {
                // The value, then the place once, and then what it holds.
                let TEK::Bin(op, a, r) = &e.k else { unreachable!() };
                self.val(r)?;
                let x = self.keep();
                let m = self.place(a)?;
                self.load(&m, self.shape(&l.ty), 0);
                self.load(&x, Shape::Address, 1);
                self.work(*op, &l.ty, r)?;
                self.store(0, &m, self.shape(&l.ty));
                Ok(())
            }
            TS::Expr(e) => self.drop_it(e),
            TS::If(c, t, e) => {
                let (other, end) = (self.label(), self.label());
                self.unless(c, &other)?;
                self.block(t)?;
                self.go("bra", &end);
                self.here(&other);
                self.block(e)?;
                self.here(&end);
                Ok(())
            }
            TS::While(c, b) => self.turns(|g, end| g.unless(c, end), |g| g.block(b), |_, _| Ok(())),
            TS::Loop(b, _) => self.turns(|_, _| Ok(()), |g| g.block(b), |_, _| Ok(())),
            TS::Steps(c, first, b, step) => self.turns(
                |g, end| if let (Some(c), true) = (c, first) { g.unless(c, end) } else { Ok(()) },
                |g| g.block(b),
                |g, end| {
                    g.block(step)?;
                    if let (Some(c), false) = (c, first) { g.unless(c, end) } else { Ok(()) }
                },
            ),
            TS::For(v, lo, hi, b) => {
                let ty = self.f.res(&lo.ty);
                if ty.wide() {
                    return err(lo.line, WIDE);
                }
                // Counted in 32 bits, as the end may be one more than the type holds.
                self.val(lo)?;
                let i = self.keep();
                self.val(hi)?;
                let end = self.keep();
                let s = self.shape(&self.f.vars[*v].ty.clone());
                self.turns(
                    |g, out| {
                        g.load(&i, Shape::Address, 0);
                        g.load(&end, Shape::Address, 1);
                        g.l("cmp", D(1), D(0));
                        g.go(if ty.signed() { "bge" } else { "bcc" }, out);
                        let m = g.var(*v);
                        g.store(0, &m, s);
                        Ok(())
                    },
                    |g| g.block(b),
                    |g, _| {
                        g.load(&i, Shape::Address, 0);
                        g.l("addq", Imm(1), D(0));
                        g.store(0, &i, Shape::Address);
                        Ok(())
                    },
                )
            }
            TS::Each(p, v, a, n, b) => {
                let (Ty::Arr(_, t) | Ty::Slice(t, _)) = self.f.res(&a.ty) else { unreachable!() };
                let size = self.size(&t, a.line)?;
                if let Ty::Slice(..) = self.f.res(&a.ty) {
                    self.two(a)?
                } else {
                    let m = self.place(a)?;
                    self.address(&m, 0);
                    self.l("move", A(0), D(0));
                    self.l("move", Imm(*n as i64), D(1))
                }
                // Where the next one is, and where they end. The first is no variable of the program.
                let at = self.behind();
                self.l("move", D(1), D(0));
                self.times(size);
                let Mem::At(here, _) = at else { unreachable!() };
                self.l("add", Arg::Disp(FP, here), D(0));
                let end = self.keep();
                self.turns(
                    |g, out| {
                        g.load(&Mem::Frame(here), Shape::Address, 0);
                        g.load(&end, Shape::Address, 1);
                        g.l("cmp", D(1), D(0));
                        g.go("beq", out);
                        let m = g.var(*p);
                        g.store(0, &m, Shape::Address);
                        if let Some(v) = v {
                            let m = g.var(*v);
                            g.copy(&at, &m, size)
                        }
                        Ok(())
                    },
                    |g| g.block(b),
                    |g, _| {
                        g.l("add", Imm(size as i64), Arg::Disp(FP, here));
                        Ok(())
                    },
                )
            }
            TS::Match(e, arms, other, _) => {
                if self.f.res(&e.ty).wide() {
                    return err(e.line, WIDE);
                }
                self.val(e)?;
                let end = self.label();
                let mut to = vec![];
                for (keys, b) in arms {
                    let l = self.label();
                    for k in keys {
                        self.l("cmp", Imm(*k as i32 as i64), D(0));
                        self.go("beq", &l)
                    }
                    to.push((l, b))
                }
                self.block(other)?;
                for (l, b) in to {
                    self.go("bra", &end);
                    self.here(&l);
                    self.block(b)?
                }
                self.here(&end);
                Ok(())
            }
            TS::MatchE(e, arms, other, _) => {
                let ty = self.f.res(&e.ty);
                let m = self.seen(e)?;
                let end = self.label();
                let some = self.f.cx.niche(&ty);
                self.load(&m, if some.is_some() { Shape::Address } else { Shape::Number(1, false) }, 0);
                let mut to = vec![];
                for (keys, binds, b) in arms {
                    // A way in for each key, as what has a name may lie somewhere else in each.
                    let same = self.same(&ty, keys, binds, e.line)?;
                    let body = self.label();
                    let mut ways: Vec<(String, Vec<(V, usize)>)> = vec![];
                    for (k, binds) in keys.iter().zip(same) {
                        let l = self.label();
                        match some {
                            Some(n) => {
                                self.put("tst", Some(Size::L), vec![D(0)]);
                                self.go(if *k as usize == n { "bne" } else { "beq" }, &l)
                            }
                            None => {
                                self.l("cmp", Imm(*k), D(0));
                                self.go("beq", &l)
                            }
                        }
                        ways.push((l, binds))
                    }
                    to.push((keys, ways, body, b))
                }
                self.block(other)?;
                for (keys, ways, body, b) in to {
                    for (k, (l, binds)) in keys.iter().zip(ways) {
                        self.go("bra", if *k == keys[0] { &end } else { &body });
                        self.here(&l);
                        self.parts(&m, &ty, Some(*k as usize), &binds, e.line)?
                    }
                    self.here(&body);
                    self.block(b)?
                }
                self.here(&end);
                Ok(())
            }
            TS::Take(e, binds) => {
                let m = self.seen(e)?;
                self.parts(&m, &self.f.res(&e.ty), None, binds, e.line)
            }
            TS::Decl(v) => {
                let (t, l) = (self.f.res(&self.f.vars[*v].ty), self.f.vars[*v].line);
                let m = self.var(*v);
                self.none(&m, &t, self.f.cx.has_array(&t) && !self.f.cx.own(&t), l)
            }
            TS::End(_) | TS::Never | TS::Fail | TS::Point(_) => Ok(()),
            TS::Break | TS::Continue => {
                let (end, next) = self.loops.last().unwrap().clone();
                self.go("bra", if let TS::Break = s { &end } else { &next });
                Ok(())
            }
            TS::Return(None) => {
                self.leave();
                Ok(())
            }
            TS::Return(Some(e)) => {
                match self.shape(&e.ty) {
                    Shape::Nothing => self.drop_it(e)?,
                    Shape::Number(..) => self.val(e)?,
                    Shape::Address => {
                        self.val(e)?;
                        self.l("move", D(0), A(0))
                    }
                    Shape::Two(_) => {
                        self.two(e)?;
                        self.l("move", D(0), A(0));
                        self.l("move", D(1), D(0))
                    }
                    Shape::Small => {
                        let m = self.seen(e)?;
                        self.split(&e.ty, &m)?
                    }
                    Shape::Memory => self.into(e, &Mem::At(self.out.unwrap(), 0))?,
                }
                self.leave();
                Ok(())
            }
        }
    }
    /// Of each of these variants the names and the numbers of their values, which are written for the
    /// first one: in the others they lie in the same place (`Cx::places`).
    fn same(&self, ty: &Ty, keys: &[i64], binds: &[(V, usize)], line: u32) -> Res<Vec<Vec<(V, usize)>>> {
        let first = self.f.cx.places(ty, keys[0] as usize, line)?;
        keys.iter().map(|k| {
            let at = self.f.cx.places(ty, *k as usize, line)?;
            Ok(binds.iter().map(|(v, n)| (*v, if *k == keys[0] { *n } else { at.iter().position(|x| *x == first[*n]).unwrap() })).collect())
        }).collect()
    }
    /// The names of a pattern get what is there, or the address of it.
    fn parts(&mut self, m: &Mem, ty: &Ty, variant: Option<usize>, binds: &[(V, usize)], line: u32) -> Res<()> {
        let off = self.f.cx.layout(ty, variant, line)?.0;
        for (x, n) in binds {
            let (from, to) = (m.on(off[*n]), self.var(*x));
            if self.f.vars[*x].lent != Lend::No {
                self.address(&from, 0);
                self.l("move", A(0), D(0));
                self.store(0, &to, Shape::Address)
            } else {
                let n = self.size(&self.f.vars[*x].ty.clone(), line)?;
                self.copy(&from, &to, n)
            }
        }
        Ok(())
    }
}
