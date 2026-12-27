//! The program between the stages of the compiler written in ku, as bytes. SPEC 22 has
//! the form; here it is written and read, so that each stage can stand in for ours.
use crate::codegen::{Pass, abi_of};
use crate::ir::*;
use std::collections::HashMap;

const INT: u8 = 1;
const LOCAL: u8 = 2;
const ADDR: u8 = 3;
const ADDR_OFF: u8 = 4;
const FRAME: u8 = 5;
const LOAD: u8 = 6;
const NEG: u8 = 7;
const COM: u8 = 8;
const ZEXT: u8 = 9;
const SEXT: u8 = 10;
const LO: u8 = 11;
const HI: u8 = 12;
const NOT: u8 = 13;
const ELEM: u8 = 14;
const CALL: u8 = 15;
const BIN: u8 = 16;
const CMP: u8 = 32;
const AND: u8 = 42;
const OR: u8 = 43;
/// A routine of the runtime, by name.
const HELP: u8 = 44;
const OPS: [Op; 13] = [Op::Add, Op::Sub, Op::Mul, Op::DivU, Op::DivS, Op::RemU, Op::RemS, Op::And, Op::Or, Op::Xor, Op::Shl, Op::ShrU, Op::ShrS];
const RELS: [Rel; 10] = [Rel::Eq, Rel::Ne, Rel::LtU, Rel::GeU, Rel::LeU, Rel::GtU, Rel::LtS, Rel::GeS, Rel::LeS, Rel::GtS];

struct Out<'a> {
    p: &'a Program,
    b: Vec<u8>,
    vars: &'a [Var],
    done: Vec<bool>,
}
impl Out<'_> {
    fn w(&mut self, v: i32) {
        self.b.extend((v as u16).to_be_bytes())
    }
    fn n(&mut self, v: usize) {
        if v < 128 { self.b.push(v as u8) } else { self.w(v as i32 | 0x8000) }
    }
    fn text(&mut self, s: &[u8]) {
        self.n(s.len());
        self.b.extend(s)
    }
    /// Functions, then globals, then strings.
    fn id(&self, b: Base) -> usize {
        match b {
            Base::Func(f) => f,
            Base::Global(g) => self.p.funcs.len() + g,
            Base::Str(s) => self.p.funcs.len() + self.p.globals.len() + s,
            _ => unreachable!(),
        }
    }
    fn ex(&mut self, e: &Ex) {
        let op = |s: &mut Self, o: u8| s.b.push(o | e.w << 6);
        match &e.k {
            K::Int(v) => {
                op(self, INT);
                if e.w == 1 { self.b.push(*v as u8) } else { self.w(*v) }
            }
            K::Local(v) => {
                op(self, LOCAL);
                self.n(*v)
            }
            K::Addr(Base::Local(v), o) => {
                op(self, FRAME);
                self.n(*v);
                self.w(*o)
            }
            K::Addr(Base::Help(n), _) => {
                op(self, HELP);
                self.text(n.as_bytes())
            }
            K::Addr(b, o) => {
                op(self, if *o == 0 { ADDR } else { ADDR_OFF });
                self.n(self.id(*b));
                if *o != 0 {
                    self.w(*o)
                }
            }
            K::Load(_) => op(self, LOAD),
            K::Neg(_) => op(self, NEG),
            K::Com(_) => op(self, COM),
            K::Zext(_) => op(self, ZEXT),
            K::Sext(_) => op(self, SEXT),
            K::Lo(_) => op(self, LO),
            K::Hi(_) => op(self, HI),
            K::Not(_) => op(self, NOT),
            K::And(..) => op(self, AND),
            K::Or(..) => op(self, OR),
            K::Bin(o, ..) => op(self, BIN + OPS.iter().position(|x| x == o).unwrap() as u8),
            K::Cmp(r, ..) => op(self, CMP + RELS.iter().position(|x| x == r).unwrap() as u8),
            K::Elem { signed, scale, len, .. } => {
                op(self, ELEM);
                self.b.push(*signed as u8);
                self.w(*scale);
                self.w(*len as i32)
            }
            K::Call(f, a) => {
                op(self, CALL);
                return self.call(*f, a);
            }
        }
        for k in e.kids() {
            self.ex(k)
        }
    }
    /// How the values go: 1 to 3 the one in X, 64 with the place of outer variables, 128
    /// through a value; both come last.
    fn call(&mut self, f: usize, a: &[Ex]) {
        let abi = match f < self.p.funcs.len() {
            true => crate::codegen::abi(&self.p.funcs[f]),
            false => abi_of(&self.p.sigs[f - self.p.funcs.len()]),
        };
        let mut m = abi.args.iter().position(|a| a.1 == Pass::X && a.0 == 2).map_or(0, |p| p as u8 + 1);
        if abi.args.iter().any(|a| a.1 == Pass::Env) {
            m |= 64
        }
        if abi.args.iter().any(|a| a.1 == Pass::Target) {
            m |= 128
        }
        if abi.ret_ptr {
            m |= 32
        }
        self.b.push(m);
        if f < self.p.funcs.len() {
            self.n(f)
        }
        self.n(a.len());
        for a in a {
            self.ex(a)
        }
    }
    fn block(&mut self, b: &[S]) {
        for s in b {
            self.stmt(s)
        }
        self.b.push(0)
    }
    fn stmt(&mut self, s: &S) {
        match s {
            S::Set(v, e) => {
                self.b.push(1);
                self.n(*v);
                self.ex(e)
            }
            S::Store(a, e) => {
                self.b.push(2);
                self.ex(a);
                self.ex(e)
            }
            S::Expr(e) => {
                self.b.push(3);
                self.ex(e)
            }
            S::If(c, t, e) => {
                self.b.push(4);
                self.ex(c);
                self.block(t);
                self.block(e)
            }
            S::Loop(l) => {
                self.b.push(5);
                self.b.push(l.top.is_some() as u8 | (l.bot.is_some() as u8) << 1 | (l.count.is_some() as u8) << 2);
                self.b.push(l.trips.min(255.0) as u8);
                if let Some((v, n)) = l.count {
                    self.n(v);
                    self.w(n)
                }
                if let Some(e) = &l.top {
                    self.ex(e)
                }
                self.block(&l.body);
                self.block(&l.step);
                if let Some(e) = &l.bot {
                    self.ex(e)
                }
            }
            S::Switch(e, arms, o, full) => {
                self.b.push(6);
                self.b.push(*full as u8);
                self.ex(e);
                self.n(arms.len());
                for (v, b) in arms {
                    self.n(v.len());
                    for v in v {
                        self.w(*v)
                    }
                    self.block(b)
                }
                self.block(o)
            }
            S::Break => self.b.push(7),
            S::Continue => self.b.push(8),
            S::Ret(None) => self.b.push(9),
            S::Ret(Some(e)) => {
                self.b.push(10);
                self.ex(e)
            }
            S::CallE(f, a, t, x) => {
                self.b.push(11);
                self.n(*t);
                self.n(*x);
                self.call(*f, a)
            }
            S::RetE(a, b) => {
                self.b.push(12 + b.is_some() as u8);
                self.ex(a);
                if let Some(b) = b {
                    self.ex(b)
                }
            }
            S::Wide(w, h, l, a) => {
                self.b.push(14);
                let (k, n) = match w {
                    W::Add => (0, 0),
                    W::Sub => (1, 0),
                    W::Shl(n) => (2, *n),
                    W::ShrU(n) => (3, *n),
                    W::ShrS(n) => (4, *n),
                };
                self.b.extend([k, n]);
                self.n(*h);
                self.n(*l);
                if k < 2 {
                    a.iter().for_each(|a| self.ex(a))
                }
            }
        }
    }
    /// What a part of the program mentions comes before it, unless they need each other.
    fn string(&mut self, s: usize) {
        let i = self.id(Base::Str(s));
        if !std::mem::replace(&mut self.done[i], true) {
            self.b.push(b'S');
            self.n(i);
            let p = self.p;
            self.text(&p.strs[s])
        }
    }
}
pub fn write(p: &Program, roots: &[String]) -> Vec<u8> {
    let on = crate::link::reach(p, roots);
    let all = p.funcs.len() + p.globals.len() + p.strs.len();
    let mut o = Out { p, b: vec![b'K', 1], vars: &[], done: vec![false; all] };
    o.w(all as i32);
    for s in (0..p.strs.len()).filter(|s| on[2][*s]) {
        o.string(s)
    }
    for (n, g) in p.globals.iter().enumerate().filter(|g| on[1][g.0]) {
        o.b.push(if g.init.is_some() { b'D' } else { b'G' });
        o.n(o.id(Base::Global(n)));
        o.text(g.name.as_bytes());
        o.w(g.size as i32);
        // Runs of bytes, and addresses.
        let v = g.init.as_deref().unwrap_or(&[]);
        let mut k = 0;
        while k < v.len() {
            match v[k] {
                Datum::Str(s) => {
                    o.b.push(255);
                    o.n(o.id(Base::Str(s)));
                    k += 1
                }
                Datum::Func(f) => {
                    o.b.push(255);
                    o.n(f);
                    k += 1
                }
                Datum::Byte(_) => {
                    let b: Vec<u8> = v[k..].iter().take(254).map_while(|d| if let Datum::Byte(b) = d { Some(*b) } else { None }).collect();
                    o.b.push(b.len() as u8);
                    o.b.extend(&b);
                    k += b.len()
                }
            }
        }
        if g.init.is_some() {
            o.b.push(0)
        }
    }
    for (n, f) in p.funcs.iter().enumerate().filter(|f| on[0][f.0]) {
        o.b.push(if f.text.is_some() { b'X' } else { b'F' });
        o.n(n);
        o.text(f.name.as_bytes());
        o.b.push(f.ret_w | (f.ret_ptr as u8) << 3 | (f.env as u8) << 4);
        if f.text.is_some() {
            o.n(f.params.len());
            for v in &f.params {
                o.b.push(f.vars[*v].w | (f.vars[*v].ptr as u8) << 2)
            }
            continue;
        }
        o.vars = &f.vars;
        o.n(f.vars.len());
        for v in &f.vars {
            o.b.push(v.w | (v.ptr as u8) << 2 | (v.addr_taken as u8) << 3 | ((v.agg != 0) as u8) << 4 | (v.range.is_some() as u8) << 5 | (!v.ty.is_empty() as u8) << 6);
            if v.agg != 0 {
                o.w(v.agg as i32)
            }
            if let Some((a, b)) = v.range {
                o.w(a);
                o.w(b)
            }
        }
        o.n(f.params.len());
        for v in &f.params {
            o.n(*v)
        }
        let _ = o.vars;
        o.block(&f.body)
    }
    o.b.push(0);
    o.b
}

struct In<'a> {
    b: &'a [u8],
    at: usize,
    /// Kinds of calls through values.
    sigs: Vec<Sig>,
}
#[derive(Clone, Copy)]
enum What {
    Func(usize),
    Global(usize),
    Str(usize),
}
impl In<'_> {
    fn b(&mut self) -> u8 {
        self.at += 1;
        self.b[self.at - 1]
    }
    fn w(&mut self) -> i32 {
        (self.b() as i32) << 8 | self.b() as i32
    }
    fn s(&mut self) -> i32 {
        self.w() as i16 as i32
    }
    fn n(&mut self) -> usize {
        let v = self.b() as usize;
        if v < 128 { v } else { (v & 127) << 8 | self.b() as usize }
    }
    fn text(&mut self) -> Vec<u8> {
        let n = self.n();
        self.at += n;
        self.b[self.at - n..self.at].to_vec()
    }
    fn bx(&mut self) -> Box<Ex> {
        Box::new(self.ex())
    }
    fn ex(&mut self) -> Ex {
        let o = self.b();
        let w = o >> 6;
        let k = match o & 63 {
            INT => K::Int(if w == 1 { self.b() as i32 } else { self.w() }),
            LOCAL => K::Local(self.n()),
            FRAME => K::Addr(Base::Local(self.n()), self.s()),
            // Sorted out when all is read.
            ADDR => K::Addr(Base::Func(self.n()), 0),
            ADDR_OFF => K::Addr(Base::Func(self.n()), self.s()),
            LOAD => K::Load(self.bx()),
            NEG => K::Neg(self.bx()),
            COM => K::Com(self.bx()),
            ZEXT => K::Zext(self.bx()),
            SEXT => K::Sext(self.bx()),
            LO => K::Lo(self.bx()),
            HI => K::Hi(self.bx()),
            NOT => K::Not(self.bx()),
            ELEM => {
                let (signed, scale, len) = (self.b() != 0, self.w(), self.w() as u32);
                K::Elem { signed, scale, len, base: self.bx(), idx: self.bx() }
            }
            CALL => {
                let (f, a) = self.call(w);
                K::Call(f, a)
            }
            HELP => {
                let n = String::from_utf8(self.text()).unwrap();
                K::Addr(Base::Help(crate::runtime::HELPERS.iter().find(|h| h.0 == n).unwrap().0), 0)
            }
            AND => K::And(self.bx(), self.bx()),
            OR => K::Or(self.bx(), self.bx()),
            o if o >= CMP => K::Cmp(RELS[(o - CMP) as usize], self.bx(), self.bx()),
            o => K::Bin(OPS[(o - BIN) as usize], self.bx(), self.bx()),
        };
        Ex { w, k }
    }
    fn call(&mut self, ret_w: u8) -> (usize, Vec<Ex>) {
        let m = self.b();
        let f = if m & 128 == 0 { self.n() } else { 0 };
        let n = self.n();
        let a: Vec<Ex> = (0..n).map(|_| self.ex()).collect();
        if m & 128 == 0 {
            return (f, a);
        }
        let env = m & 64 != 0;
        let params = a[..n - 1 - env as usize].iter().enumerate().map(|(i, a)| (a.w, (m & 31) as usize == i + 1)).collect();
        let s = Sig { params, ret_w, ret_ptr: m & 32 != 0, env };
        let k = self.sigs.iter().position(|x| *x == s).unwrap_or_else(|| {
            self.sigs.push(s);
            self.sigs.len() - 1
        });
        (SIG + k, a)
    }
    fn block(&mut self) -> Vec<S> {
        let mut v = vec![];
        loop {
            v.push(match self.b() {
                0 => return v,
                1 => S::Set(self.n(), self.ex()),
                2 => S::Store(self.ex(), self.ex()),
                3 => S::Expr(self.ex()),
                4 => S::If(self.ex(), self.block(), self.block()),
                5 => {
                    let (m, trips) = (self.b(), self.b() as f32);
                    let count = (m & 4 != 0).then(|| (self.n(), self.w()));
                    let top = (m & 1 != 0).then(|| self.ex());
                    let (body, step) = (self.block(), self.block());
                    S::Loop(Loop { top, body, step, bot: (m & 2 != 0).then(|| self.ex()), trips, guess: 0.0, count })
                }
                6 => {
                    let full = self.b() != 0;
                    let e = self.ex();
                    let n = self.n();
                    let arms = (0..n).map(|_| {
                        let n = self.n();
                        ((0..n).map(|_| self.w()).collect(), self.block())
                    }).collect();
                    S::Switch(e, arms, self.block(), full)
                }
                7 => S::Break,
                8 => S::Continue,
                9 => S::Ret(None),
                10 => S::Ret(Some(self.ex())),
                11 => {
                    let (t, x) = (self.n(), self.n());
                    // The width of the result comes from the first variable.
                    let (f, a) = self.call(0);
                    S::CallE(f, a, t, x)
                }
                12 => S::RetE(self.ex(), None),
                13 => S::RetE(self.ex(), Some(self.ex())),
                14 => {
                    let (k, n) = (self.b(), self.b());
                    let (h, l) = (self.n(), self.n());
                    let z = || Ex::int(2, 0);
                    let a = if k < 2 { [self.ex(), self.ex(), self.ex(), self.ex()] } else { [z(), z(), z(), z()] };
                    S::Wide([W::Add, W::Sub, W::Shl(n), W::ShrU(n), W::ShrS(n)][k as usize], h, l, Box::new(a))
                }
                k => panic!("statement {k} at {}", self.at),
            })
        }
    }
}
/// `texts` are the functions in assembly, by name.
pub fn read(b: &[u8], texts: &HashMap<String, std::rc::Rc<str>>) -> Program {
    let mut i = In { b, at: 2, sigs: vec![] };
    let all = i.w() as usize;
    let mut p = Program::default();
    let mut to: Vec<Option<What>> = vec![None; all];
    let mut data = vec![];
    loop {
        match i.b() {
            0 => break,
            b'S' => {
                to[i.n()] = Some(What::Str(p.strs.len()));
                p.strs.push(i.text())
            }
            k @ (b'D' | b'G') => {
                to[i.n()] = Some(What::Global(p.globals.len()));
                let name = String::from_utf8(i.text()).unwrap();
                let size = i.w() as u32;
                let mut v = vec![];
                while k == b'D' {
                    match i.b() {
                        0 => break,
                        255 => v.push((0, Some(i.n()))),
                        n => v.extend((0..n).map(|_| (i.b(), None))),
                    }
                }
                if k == b'D' {
                    data.push((p.globals.len(), v))
                }
                p.globals.push(Global { name, size, init: None })
            }
            k @ (b'X' | b'F') => {
                to[i.n()] = Some(What::Func(p.funcs.len()));
                let name = String::from_utf8(i.text()).unwrap();
                let r = i.b();
                if k == b'X' {
                    let text = Some(texts[&name].clone());
                    let vars: Vec<Var> = (0..i.n()).map(|n| {
                        let m = i.b();
                        Var { name: format!("v{n}"), w: m & 3, ptr: m & 4 != 0, agg: 0, addr_taken: false, range: None, ty: String::new() }
                    }).collect();
                    p.funcs.push(Func { name, params: (0..vars.len()).collect(), vars, ret_w: r & 7, ret_ptr: r & 8 != 0, env: false, body: vec![], text });
                    continue;
                }
                let vars = (0..i.n()).map(|n| {
                    let m = i.b();
                    let agg = if m & 16 != 0 { i.w() as u32 } else { 0 };
                    let range = (m & 32 != 0).then(|| (i.w(), i.w()));
                    Var { name: format!("v{n}"), w: m & 3, ptr: m & 4 != 0, agg, addr_taken: m & 8 != 0, range, ty: if m & 64 != 0 { "v".into() } else { String::new() } }
                }).collect();
                let params = (0..i.n()).map(|_| i.n()).collect();
                let body = i.block();
                p.funcs.push(Func { name, params, vars, ret_w: r & 7, ret_ptr: r & 8 != 0, env: r & 16 != 0, body, text: None })
            }
            k => panic!("record {k} at {}", i.at),
        }
    }
    let sigs = std::mem::take(&mut i.sigs);
    for (g, v) in data {
        p.globals[g].init = Some(v.into_iter().map(|(b, n)| match n.map(|n| to[n].unwrap()) {
            None => Datum::Byte(b),
            Some(What::Str(s)) => Datum::Str(s),
            Some(What::Func(f)) => Datum::Func(f),
            Some(What::Global(_)) => unreachable!(),
        }).collect())
    }
    let fid = |n: usize| if n >= SIG { n } else if let Some(What::Func(f)) = to[n] { f } else { panic!("call of {n}") };
    fn fix(e: &mut Ex, to: &[Option<What>], fid: &dyn Fn(usize) -> usize) {
        match &mut e.k {
            K::Addr(b, _) => {
                if let Base::Func(n) = *b {
                    *b = match to[n].unwrap() {
                        What::Func(f) => Base::Func(f),
                        What::Global(g) => Base::Global(g),
                        What::Str(s) => Base::Str(s),
                    }
                }
            }
            K::Call(f, _) => *f = fid(*f),
            _ => (),
        }
        for k in e.kids_mut() {
            fix(k, to, fid)
        }
    }
    let nf = p.funcs.len();
    let mut kinds: Vec<Sig> = sigs;
    let mut extra: Vec<Sig> = vec![];
    for f in &mut p.funcs {
        each_ex_mut(&mut f.body, &mut |e| fix(e, &to, &fid));
        let vars = &f.vars;
        each_s_mut(&mut f.body, &mut |s| {
            if let S::CallE(f, a, t, _) = s {
                *f = fid(*f);
                if *f >= SIG {
                    let s = Sig { ret_w: if vars[*t].w == 2 { 4 } else { 3 }, ..kinds[*f - SIG].clone() };
                    let _ = a;
                    extra.push(s);
                    *f = SIG + kinds.len() + extra.len() - 1
                }
            }
        })
    }
    kinds.extend(extra);
    // Calls through values come after the functions.
    fn shift(e: &mut Ex, nf: usize) {
        if let K::Call(f, _) = &mut e.k
            && *f >= SIG
        {
            *f = *f - SIG + nf
        }
        for k in e.kids_mut() {
            shift(k, nf)
        }
    }
    for f in &mut p.funcs {
        each_ex_mut(&mut f.body, &mut |e| shift(e, nf));
        each_s_mut(&mut f.body, &mut |s| {
            if let S::CallE(f, ..) = s
                && *f >= SIG
            {
                *f = *f - SIG + nf
            }
        })
    }
    p.sigs = kinds;
    p
}
