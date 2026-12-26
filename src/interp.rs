//! Reference meaning of the tree that `sema` produces, for tests: no optimisation at all.
use crate::ir::*;
use std::collections::HashMap;

pub struct Interp<'a> {
    pub p: &'a Program,
    pub mem: Vec<u8>,
    pub globals: Vec<u16>,
    strs: Vec<u16>,
    funcs: Vec<u16>,
    sp: u32,
    pub fuel: u64,
}
/// Stands for the address of a runtime routine.
const HELP: i32 = 1 << 20;
/// Low word, high word.
fn help(n: &str, a: &[i32]) -> Option<(i32, i32)> {
    let long = |n: usize| (a[n + 1] as u32) << 16 | a[n] as u32;
    let r = match n {
        "__umul32" => a[0] as u32 * a[1] as u32,
        "__smul32" => (sx(a[0], 2) * sx(a[1], 2)) as u32,
        "__udiv32" => long(0).checked_div(long(2))?,
        "__urem32" => long(0).checked_rem(long(2))?,
        _ if long(2) == 0 => return None,
        "__sdiv32" => (long(0) as i32).wrapping_div(long(2) as i32) as u32,
        "__srem32" => (long(0) as i32).wrapping_rem(long(2) as i32) as u32,
        _ => unreachable!(),
    };
    Some(((r & 0xffff) as i32, (r >> 16) as i32))
}
enum Flow {
    Next,
    Break,
    Continue,
    Ret(i32, i32),
}
type R<T> = Result<T, String>;
struct Fr<'a> {
    f: &'a Func,
    v: HashMap<V, i32>,
    at: HashMap<V, u16>,
}
impl<'a> Interp<'a> {
    /// `syms` gives the addresses the linker chose, so memory images can be compared.
    pub fn new(p: &'a Program, mem: Vec<u8>, syms: &HashMap<String, u16>) -> Self {
        // What the program never reaches is not in the image.
        let at = |n: &String| syms.get(n).copied().unwrap_or(0);
        Interp {
            p, mem, sp: 0xf800, fuel: 3_000_000,
            globals: p.globals.iter().map(|g| at(&g.name)).collect(),
            funcs: p.funcs.iter().map(|f| at(&f.name)).collect(),
            strs: (0..p.strs.len()).map(|n| at(&format!("str.{n}"))).collect(),
        }
    }
    fn rd(&self, a: i32, w: u8) -> i32 {
        let a = a as u16;
        if w == 1 { self.mem[a as usize] as i32 } else { (self.mem[a as usize] as i32) << 8 | self.mem[a.wrapping_add(1) as usize] as i32 }
    }
    fn wr(&mut self, a: i32, v: i32, w: u8) {
        let a = a as u16;
        if w == 1 {
            self.mem[a as usize] = v as u8
        } else {
            self.mem[a as usize] = (v >> 8) as u8;
            self.mem[a.wrapping_add(1) as usize] = v as u8
        }
    }
    /// Result and, for small enums, the second register.
    pub fn call(&mut self, f: usize, args: &[i32]) -> R<(i32, i32)> {
        if f >= self.p.funcs.len() {
            let s = &self.p.sigs[f - self.p.funcs.len()];
            let n = s.params.len();
            if args[n] >= HELP {
                return help(crate::runtime::WIDE[(args[n] - HELP) as usize], args).ok_or("division by zero".into());
            }
            let f = self.funcs.iter().position(|a| *a as i32 == args[n]).ok_or("no function there")?;
            let mut a = args[..n].to_vec();
            if self.p.funcs[f].env {
                a.push(args[n + 1])
            }
            return self.call(f, &a);
        }
        let f = &self.p.funcs[f];
        let mut fr = Fr { f, v: HashMap::new(), at: HashMap::new() };
        let sp = self.sp;
        for (n, x) in f.vars.iter().enumerate() {
            if x.agg != 0 || x.addr_taken {
                self.sp -= x.agg.max(2);
                if self.sp < 0xe000 {
                    return Err("stack".into());
                }
                fr.at.insert(n, self.sp as u16);
            }
        }
        for (v, a) in f.params.iter().zip(args) {
            match fr.at.get(v) {
                Some(p) => self.wr(*p as i32, *a, f.vars[*v].w),
                None => {
                    fr.v.insert(*v, *a);
                }
            }
        }
        let r = match self.block(&mut fr, &f.body)? {
            Flow::Ret(a, b) => (a, b),
            _ => (0, 0),
        };
        self.sp = sp;
        Ok(r)
    }
    fn block(&mut self, fr: &mut Fr, b: &[S]) -> R<Flow> {
        for s in b {
            self.fuel = self.fuel.checked_sub(1).ok_or("fuel")?;
            match s {
                S::Set(v, e) => {
                    let x = self.ex(fr, e)?;
                    fr.v.insert(*v, x);
                }
                S::Store(a, e) => {
                    let mut done = HashMap::new();
                    self.calls(fr, e, &mut done)?;
                    self.calls(fr, a, &mut done)?;
                    let x = self.ex1(fr, e, &done)?;
                    let a = self.ex1(fr, a, &done)?;
                    self.wr(a, x, e.w)
                }
                S::Expr(e) => {
                    self.ex(fr, e)?;
                }
                S::CallE(f, a, t, x) => {
                    let mut done = HashMap::new();
                    for a in a {
                        self.calls(fr, a, &mut done)?
                    }
                    let a = a.iter().map(|a| self.ex1(fr, a, &done)).collect::<R<Vec<_>>>()?;
                    let r = self.call(*f, &a)?;
                    fr.v.insert(*t, r.0);
                    fr.v.insert(*x, r.1);
                }
                S::Wide(op, h, l, a) => {
                    let mut v = [0i64; 4];
                    for (v, e) in v.iter_mut().zip(a.iter()) {
                        *v = self.ex(fr, e)? as i64
                    }
                    let me = |fr: &Fr| (fr.v.get(h).copied().unwrap_or(0) as u32) << 16 | fr.v.get(l).copied().unwrap_or(0) as u32;
                    let (x, y) = ((v[0] << 16 | v[1]) as u32, (v[2] << 16 | v[3]) as u32);
                    let r = match op {
                        W::Add => x.wrapping_add(y),
                        W::Sub => x.wrapping_sub(y),
                        W::Shl(n) => me(fr) << n,
                        W::ShrU(n) => me(fr) >> n,
                        W::ShrS(n) => (me(fr) as i32 >> n) as u32,
                    };
                    fr.v.insert(*h, (r >> 16) as i32);
                    fr.v.insert(*l, (r & 0xffff) as i32);
                }
                S::RetE(a, b) => {
                    let mut done = HashMap::new();
                    self.calls(fr, a, &mut done)?;
                    let a = self.ex1(fr, a, &done)?;
                    let b = match b {
                        Some(b) => self.ex(fr, b)?,
                        None => 0,
                    };
                    return Ok(Flow::Ret(a, b));
                }
                S::If(c, t, e) => {
                    let b = if self.ex(fr, c)? != 0 { t } else { e };
                    match self.block(fr, b)? {
                        Flow::Next => (),
                        f => return Ok(f),
                    }
                }
                S::Loop(l) => loop {
                    self.fuel = self.fuel.checked_sub(1).ok_or("fuel")?;
                    if let Some(c) = &l.top
                        && self.ex(fr, c)? == 0
                    {
                        break;
                    }
                    match self.block(fr, &l.body)? {
                        Flow::Next | Flow::Continue => (),
                        Flow::Break => break,
                        f => return Ok(f),
                    }
                    self.block(fr, &l.step)?;
                    if let Some(c) = &l.bot
                        && self.ex(fr, c)? == 0
                    {
                        break;
                    }
                },
                S::Switch(e, arms, o, _) => {
                    let v = self.ex(fr, e)?;
                    let b = arms.iter().find(|a| a.0.contains(&v)).map_or(o, |a| &a.1);
                    match self.block(fr, b)? {
                        Flow::Next => (),
                        f => return Ok(f),
                    }
                }
                S::Break => return Ok(Flow::Break),
                S::Continue => return Ok(Flow::Continue),
                S::Ret(None) => return Ok(Flow::Ret(0, 0)),
                S::Ret(Some(e)) => return Ok(Flow::Ret(self.ex(fr, e)?, 0)),
            }
        }
        Ok(Flow::Next)
    }
    /// Calls first, left to right; their results wait in `done` until the rest is computed.
    fn ex(&mut self, fr: &mut Fr, e: &Ex) -> R<i32> {
        if !e.has_call() {
            return self.ex1(fr, e, &HashMap::new());
        }
        let mut done = HashMap::new();
        self.calls(fr, e, &mut done)?;
        self.ex1(fr, e, &done)
    }
    fn calls(&mut self, fr: &mut Fr, e: &Ex, done: &mut HashMap<*const Ex, i32>) -> R<()> {
        if !e.has_call() {
            return Ok(());
        }
        match &e.k {
            K::And(..) | K::Or(..) | K::Not(_) => {
                let v = self.bool(fr, e)?;
                done.insert(e, v);
            }
            K::Call(f, a) => {
                for a in a {
                    self.calls(fr, a, done)?
                }
                let a = a.iter().map(|a| self.ex1(fr, a, done)).collect::<R<Vec<_>>>()?;
                let v = self.call(*f, &a)?.0;
                done.insert(e, v);
            }
            _ => {
                for k in e.kids() {
                    self.calls(fr, k, done)?
                }
            }
        }
        Ok(())
    }
    fn bool(&mut self, fr: &mut Fr, e: &Ex) -> R<i32> {
        Ok(match &e.k {
            K::And(a, b) => (self.bool(fr, a)? != 0 && self.bool(fr, b)? != 0) as i32,
            K::Or(a, b) => (self.bool(fr, a)? != 0 || self.bool(fr, b)? != 0) as i32,
            K::Not(a) => (self.bool(fr, a)? == 0) as i32,
            _ => self.ex(fr, e)?,
        })
    }
    fn ex1(&mut self, fr: &mut Fr, e: &Ex, done: &HashMap<*const Ex, i32>) -> R<i32> {
        if let Some(v) = done.get(&(e as *const Ex)) {
            return Ok(*v);
        }
        let w = e.w;
        let v = match &e.k {
            K::Int(v) => *v,
            // The value part of a variant without values is never set, but may be copied.
            K::Local(v) => match fr.v.get(v) {
                Some(x) => *x,
                None if fr.f.vars[*v].ty.is_empty() => 0,
                None => return Err(format!("{} is read before it is set", fr.f.vars[*v].name)),
            },
            K::Addr(b, o) => o + match b {
                Base::Global(g) => self.globals[*g] as i32,
                Base::Str(s) => self.strs[*s] as i32,
                Base::Func(f) => self.funcs[*f] as i32,
                Base::Help(h) => return Ok(HELP + crate::runtime::WIDE.iter().position(|x| x == h).unwrap() as i32),
                Base::Local(v) => fr.at[v] as i32,
            },
            K::Load(a) => {
                let a = self.ex1(fr, a, done)?;
                self.rd(a, w)
            }
            K::Neg(a) => -self.ex1(fr, a, done)?,
            K::Com(a) => !self.ex1(fr, a, done)?,
            K::Zext(a) => self.ex1(fr, a, done)?,
            K::Sext(a) => sx(self.ex1(fr, a, done)?, 1),
            K::Lo(a) => self.ex1(fr, a, done)?,
            K::Hi(a) => self.ex1(fr, a, done)? >> 8,
            K::Elem { base, idx, signed, scale, .. } => {
                let b = self.ex1(fr, base, done)?;
                let i = self.ex1(fr, idx, done)?;
                b + if *signed { sx(i, idx.w) } else { i } * scale
            }
            K::Call(..) => unreachable!("calls are done"),
            K::Cmp(r, a, b) => r.holds(self.ex1(fr, a, done)?, self.ex1(fr, b, done)?, a.w) as i32,
            K::And(a, b) => (self.ex1(fr, a, done)? != 0 && self.ex1(fr, b, done)? != 0) as i32,
            K::Or(a, b) => (self.ex1(fr, a, done)? != 0 || self.ex1(fr, b, done)? != 0) as i32,
            K::Not(a) => (self.ex1(fr, a, done)? == 0) as i32,
            K::Bin(op, a, b) => {
                let (x, y) = (self.ex1(fr, a, done)?, self.ex1(fr, b, done)?);
                let (sa, sb) = (sx(x, w), sx(y, w));
                match op {
                    Op::Add => x + y,
                    Op::Sub => x - y,
                    Op::Mul => (x as i64 * y as i64) as i32,
                    Op::And => x & y,
                    Op::Or => x | y,
                    Op::Xor => x ^ y,
                    Op::DivU | Op::RemU | Op::DivS | Op::RemS if y == 0 => return Err("division by zero".into()),
                    Op::DivU => x / y,
                    Op::RemU => x % y,
                    Op::DivS => sa / sb,
                    Op::RemS => sa % sb,
                    // The count is a byte; long shifts leave nothing.
                    Op::Shl => if y > 15 { 0 } else { x << y },
                    Op::ShrU => if y > 15 { 0 } else { x >> y },
                    Op::ShrS => sa >> y.min(15),
                }
            }
        };
        Ok(mask(v, w))
    }
}
