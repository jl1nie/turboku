//! What a program has to do, worked out from LANGUAGE.md and from nothing in either compiler.
use super::tree::*;

#[derive(Clone, Debug, PartialEq)]
pub enum V {
    /// Also `bool`.
    N(i64),
    /// The parts of an array, a struct or a tuple.
    A(Vec<V>),
    L(Vec<V>),
    /// A variant with what is in it.
    E(usize, Vec<V>),
    /// Where it is, where it starts and how long it is.
    S(Place, usize, usize),
    Text(std::rc::Rc<Vec<V>>),
    R(usize),
    Own(u8),
    Fun(String),
    /// The names in sight where it was made, and its place in `closures`.
    Closure(usize, usize),
    /// Lent.
    At(Place),
    /// Given away, or nothing.
    Gone,
}
#[derive(Clone, Debug, PartialEq)]
pub struct Place {
    node: bool,
    obj: usize,
    path: Vec<usize>,
}
impl Place {
    fn part(&self, n: usize) -> Place {
        let mut p = self.clone();
        p.path.push(n);
        p
    }
}
/// Why it does not go on to the next statement.
#[derive(Debug)]
pub enum Stop {
    /// An index outside, or a cut: the number of the expression.
    Range(u32),
    /// The number of an `assert`.
    Panic(u32),
    /// It took too long; which loop it was in.
    Long(u32),
    /// Too many calls inside each other.
    Deep,
    Break,
    Continue,
    Return(V),
    /// The tree makes no sense: what makes or cuts it is wrong.
    Bad(String),
}
type R<X> = Result<X, Stop>;
#[derive(Debug, PartialEq, Clone)]
pub enum End { Fine, Range(u32), Panic(u32), Long(u32), Deep, Bad(String) }
struct Frame {
    vars: Vec<(String, Place)>,
    /// What a closure sees besides.
    up: Option<usize>,
}
struct Run<'a> {
    p: &'a Prog,
    objs: Vec<V>,
    nodes: Vec<V>,
    globals: Vec<(String, Place)>,
    frames: Vec<Frame>,
    closures: Vec<(&'a [(String, T)], &'a [S])>,
    said: String,
    fuel: u32,
    zero: bool,
    /// The last loop that went on.
    now: u32,
}
pub struct Did {
    pub said: String,
    pub end: End,
    /// Whether a small number was divided by 0: what comes out is not said, and depends on how it is
    /// worked out.
    pub zero: bool,
}
const FUEL: u32 = 60_000;
pub fn run(p: &Prog) -> Did { run_for(p, FUEL) }
/// Not longer than that many steps.
pub fn run_for(p: &Prog, fuel: u32) -> Did {
    let mut r = Run { p, objs: vec![], nodes: vec![], globals: vec![], frames: vec![], closures: vec![], said: String::new(), fuel, now: 0, zero: false };
    let res = r.whole();
    let end = match res {
        Ok(()) => End::Fine,
        Err(Stop::Range(n)) => End::Range(n),
        Err(Stop::Panic(s)) => End::Panic(s),
        Err(Stop::Long(n)) => End::Long(n),
        Err(Stop::Deep) => End::Deep,
        Err(Stop::Bad(e)) => End::Bad(e),
        Err(s) => End::Bad(format!("{s:?}")),
    };
    Did { said: r.said, end, zero: r.zero }
}
pub fn wrap(t: &T, v: i64) -> i64 {
    match t {
        T::Int(8, false) => v as u8 as i64,
        T::Int(8, _) => v as i8 as i64,
        T::Int(16, false) => v as u16 as i64,
        T::Int(16, _) => v as i16 as i64,
        T::Int(_, false) => v as u32 as i64,
        T::Int(..) => v as i32 as i64,
        _ => v,
    }
}
/// LANGUAGE.md 25.
pub fn calc(op: Op, t: &T, a: i64, b: i64) -> i64 {
    let (bits, sign) = match t { T::Int(n, s) => (*n as i64, *s), _ => (8, false) };
    let v = match op {
        Op::Add => a + b,
        Op::Sub => a - b,
        Op::Mul => a.wrapping_mul(b),
        Op::Div if b == 0 => if a < 0 { 1 } else { -1 },
        Op::Div => a / b,
        Op::Rem if b == 0 => a,
        Op::Rem => a % b,
        Op::Shl if b >= bits => 0,
        Op::Shl => a << b,
        Op::Shr if b >= bits => if sign && a < 0 { -1 } else { 0 },
        Op::Shr => a >> b,
        Op::And => a & b,
        Op::Or => a | b,
        Op::Xor => a ^ b,
        Op::Eq => return (a == b) as i64,
        Op::Ne => return (a != b) as i64,
        Op::Lt => return (a < b) as i64,
        Op::Le => return (a <= b) as i64,
        Op::Gt => return (a > b) as i64,
        Op::Ge => return (a >= b) as i64,
        Op::All | Op::Any => unreachable!(),
    };
    wrap(t, v)
}
pub fn zero(p: &Prog, t: &T) -> V {
    match t {
        T::Int(..) | T::Bool => V::N(0),
        T::Arr(n, t) => V::A(vec![zero(p, t); *n]),
        T::Struct(_) | T::Tup(_) => V::A(p.fields(t).iter().map(|t| zero(p, t)).collect()),
        T::Enum(_) => V::E(0, p.variants(t)[0].iter().map(|t| zero(p, t)).collect()),
        T::Opt(_) => V::E(0, vec![]),
        T::List(..) => V::L(vec![]),
        T::Slice(..) => V::Text(vec![].into()),
        _ => V::Gone,
    }
}
fn bad<X>(s: impl Into<String>) -> R<X> { Err(Stop::Bad(s.into())) }
impl<'a> Run<'a> {
    fn whole(&mut self) -> R<()> {
        self.frames.push(Frame { vars: vec![], up: None });
        for (n, _, t, e) in &self.p.vars {
            let v = match e { Some(e) => self.ex(e)?, None => zero(self.p, t) };
            let p = self.new(v);
            self.globals.push((n.clone(), p))
        }
        let main = self.fun("main")?;
        self.call(main, vec![]).map(|_| ())
    }
    fn fun(&self, n: &str) -> R<&'a Fun> { self.p.funs.iter().find(|f| f.name == n).ok_or_else(|| Stop::Bad(format!("no {n}"))) }
    fn new(&mut self, v: V) -> Place {
        self.objs.push(v);
        Place { node: false, obj: self.objs.len() - 1, path: vec![] }
    }
    fn bind(&mut self, n: &str, v: V) {
        let p = match v { V::At(p) => p, v => self.new(v) };
        self.frames.last_mut().unwrap().vars.push((n.into(), p))
    }
    fn find(&self, n: &str) -> R<Place> {
        let mut f = Some(self.frames.len() - 1);
        while let Some(k) = f {
            if let Some(v) = self.frames[k].vars.iter().rev().find(|v| v.0 == n) { return Ok(v.1.clone()) }
            f = self.frames[k].up
        }
        match self.globals.iter().find(|v| v.0 == n) { Some(v) => Ok(v.1.clone()), None => bad(format!("no {n}")) }
    }
    fn at(&mut self, p: &Place) -> R<&mut V> {
        let mut v = match (if p.node { &mut self.nodes } else { &mut self.objs }).get_mut(p.obj) { Some(v) => v, None => return bad("gone") };
        for n in &p.path {
            v = match v {
                V::A(l) | V::L(l) | V::E(_, l) => match l.get_mut(*n) { Some(v) => v, None => return bad(format!("no part {n}")) },
                v => return bad(format!("no parts in {v:?}")),
            }
        }
        Ok(v)
    }
    fn tick(&mut self, id: u32) -> R<()> {
        if id != 0 { self.now = id }
        if self.fuel == 0 { return Err(Stop::Long(self.now)) }
        self.fuel -= 1;
        Ok(())
    }
    /// What has an owner is closed: elements and fields in their order.
    fn lost(&mut self, v: V) {
        match v {
            V::Own(n) => self.said += &format!("-{n} "),
            V::A(l) | V::L(l) | V::E(_, l) => for v in l { self.lost(v) },
            _ => (),
        }
    }
    /// Runs something whose names end with it.
    fn scope<X>(&mut self, f: impl FnOnce(&mut Self) -> R<X>) -> R<X> {
        let (n, objs) = (self.frames.last().unwrap().vars.len(), self.objs.len());
        let r = f(self);
        if matches!(r, Err(Stop::Range(_) | Stop::Panic(_) | Stop::Long(_) | Stop::Deep | Stop::Bad(_))) { return r }
        while self.frames.last().unwrap().vars.len() > n {
            let (_, p) = self.frames.last_mut().unwrap().vars.pop().unwrap();
            // Not what a name only leads to.
            if !p.node && p.obj >= objs && p.path.is_empty() {
                let v = std::mem::replace(&mut self.objs[p.obj], V::Gone);
                self.lost(v)
            }
        }
        self.objs.truncate(objs);
        r
    }
    fn call(&mut self, f: &'a Fun, args: Vec<V>) -> R<V> {
        self.inside(None, f.params.iter().map(|p| p.0.as_str()).collect(), &f.body, args)
    }
    fn inside(&mut self, up: Option<usize>, names: Vec<&str>, body: &'a [S], args: Vec<V>) -> R<V> {
        if self.frames.len() > 12 { return Err(Stop::Deep) }
        self.frames.push(Frame { vars: vec![], up });
        let r = self.scope(|s| {
            for (n, a) in names.iter().zip(args) { s.bind(n, a) }
            s.block(body)
        });
        match r {
            Ok(()) => { self.frames.pop(); Ok(V::Gone) }
            Err(Stop::Return(v)) => { self.frames.pop(); Ok(v) }
            Err(e) => Err(e),
        }
    }
    fn value(&mut self, f: V, args: Vec<V>) -> R<V> {
        match f {
            V::Fun(n) => { let f = self.fun(&n)?; self.call(f, args) }
            V::Closure(up, k) => {
                let (l, b) = self.closures[k];
                self.inside(Some(up), l.iter().map(|p| p.0.as_str()).collect(), b, args)
            }
            f => bad(format!("called: {f:?}")),
        }
    }
    fn block(&mut self, b: &'a [S]) -> R<()> {
        self.scope(|s| { for x in b { s.stmt(x)? } Ok(()) })
    }
    fn number(&mut self, e: &'a Ex) -> R<i64> {
        match self.ex(e)? { V::N(n) => Ok(n), v => bad(format!("a number: {v:?}")) }
    }
    fn holds(&mut self, e: &'a Ex) -> R<bool> { Ok(self.number(e)? != 0) }
    fn numbers(&mut self, l: &'a [Ex]) -> R<Vec<V>> { l.iter().map(|e| self.ex(e)).collect() }
    /// A place: that of a variable, or a new one for a value.
    fn place(&mut self, e: &'a Ex) -> R<Place> {
        Ok(match &e.k {
            K::Var(n) if self.find(n).is_ok() => self.find(n)?,
            K::Field(a, n) => {
                let p = self.place(a)?;
                match self.at(&p)? { V::R(k) => Place { node: true, obj: *k, path: vec![*n] }, _ => p.part(*n) }
            }
            K::Index(a, i) => {
                if let T::Slice(..) = a.t {
                    let s = self.ex(a)?;
                    let i = self.number(i)?;
                    match s {
                        V::S(p, at, len) if i >= 0 && (i as usize) < len => p.part(at + i as usize),
                        V::Text(l) if i >= 0 && (i as usize) < l.len() => { let v = l[i as usize].clone(); self.new(v) }
                        V::S(..) | V::Text(_) => return Err(Stop::Range(e.id)),
                        v => return bad(format!("a slice: {v:?}")),
                    }
                } else {
                    let p = self.place(a)?;
                    let i = self.number(i)?;
                    let len = match self.at(&p)? { V::A(l) | V::L(l) => l.len(), v => { let v = format!("{v:?}"); return bad(v) } };
                    if i < 0 || i as usize >= len { return Err(Stop::Range(e.id)) }
                    p.part(i as usize)
                }
            }
            _ => { let v = self.ex(e)?; self.new(v) }
        })
    }
    /// All of an array or a list as a slice.
    fn view(&mut self, e: &'a Ex) -> R<(V, usize)> {
        if let T::Slice(..) = e.t {
            let v = self.ex(e)?;
            let n = match &v { V::S(_, _, n) => *n, V::Text(l) => l.len(), v => return bad(format!("a slice: {v:?}")) };
            return Ok((v, n));
        }
        let p = self.place(e)?;
        let n = match self.at(&p)? { V::A(l) | V::L(l) => l.len(), v => { let v = format!("{v:?}"); return bad(v) } };
        Ok((V::S(p, 0, n), n))
    }
    fn part(&mut self, s: &V, i: usize) -> R<V> {
        match s {
            V::S(p, at, _) => { let p = p.part(at + i); self.at(&p).cloned() }
            V::Text(l) => Ok(l[i].clone()),
            _ => bad("no slice"),
        }
    }
    fn ex(&mut self, e: &'a Ex) -> R<V> {
        self.tick(0)?;
        Ok(match &e.k {
            K::Num(n) | K::Const(_, n) => V::N(*n),
            K::Text(s) => V::Text(s.bytes().map(|b| V::N(b as i64)).collect::<Vec<_>>().into()),
            K::Var(n) => match self.find(n) {
                Ok(p) => {
                    let own = owns(self.p, &e.t);
                    let v = self.at(&p)?;
                    if *v == V::Gone { return bad(format!("{n} is gone")) }
                    if own { std::mem::replace(v, V::Gone) } else { v.clone() }
                }
                Err(_) => V::Fun(n.clone()),
            },
            K::Field(..) | K::Index(..) => { let p = self.place(e)?; self.at(&p)?.clone() }
            K::Cut(a, x, y) => {
                let (s, n) = self.view(a)?;
                let x = match x { Some(x) => Some(self.number(x)?), None => None }.unwrap_or(0);
                // A list may have changed since.
                let n = if let T::List(..) = a.t && let V::S(p, ..) = &s { match self.at(p)? { V::L(l) => l.len(), _ => n } } else { n };
                let y = match y { Some(y) => self.number(y)?, None => n as i64 };
                if x < 0 || x > y || y > n as i64 { return Err(Stop::Range(e.id)) }
                match s { V::S(p, at, _) => V::S(p, at + x as usize, (y - x) as usize), V::Text(l) => V::Text(l[x as usize..y as usize].to_vec().into()), _ => unreachable!() }
            }
            K::Len(a) => V::N(self.view(a)?.1 as i64),
            K::Neg(a) => V::N(wrap(&e.t, -self.number(a)?)),
            K::Com(a) => V::N(wrap(&e.t, !self.number(a)?)),
            K::Not(a) => V::N(!self.holds(a)? as i64),
            K::Bin(Op::All, a, b) => V::N((self.holds(a)? && self.holds(b)?) as i64),
            K::Bin(Op::Any, a, b) => V::N((self.holds(a)? || self.holds(b)?) as i64),
            K::Bin(op, a, b) => { let (x, y) = (self.number(a)?, self.number(b)?); self.zero |= *op == Op::Div && y == 0 && x.abs() < 256; V::N(calc(*op, &a.t, x, y)) }
            K::Conv(_, a) => V::N(wrap(&e.t, self.number(a)?)),
            K::Min(a, b) => V::N(self.number(a)?.min(self.number(b)?)),
            K::Max(a, b) => V::N(self.number(a)?.max(self.number(b)?)),
            K::Abs(a) => V::N(wrap(&e.t, self.number(a)?.abs())),
            K::Call(f, a) => match (f.as_str(), self.p.owner) {
                ("open", true) => { let n = self.number(&a[0])?; self.said += &format!("+{n} "); V::Own(n as u8) }
                ("close", true) => { let v = self.ex(&a[0])?; self.lost(v); V::Gone }
                ("number", true) => { let V::At(p) = self.ex(&a[0])? else { return bad("lent") }; let V::Own(n) = *self.at(&p)? else { return bad("a file") }; V::N(n as i64) }
                ("renumber", true) => { let V::At(p) = self.ex(&a[0])? else { return bad("lent") }; let n = self.number(&a[1])?; *self.at(&p)? = V::Own(n as u8); V::Gone }
                _ => { let a = self.numbers(a)?; let f = self.fun(f)?; self.call(f, a)? }
            },
            // As a slice, or as what stands for the thing itself.
            K::Lend(a) => match (&e.t, &a.k) {
                (T::Slice(..), _) => self.view(a)?.0,
                (T::Lent(_, t), K::Var(n)) if matches!(**t, T::Fun(..)) => match self.find(n) { Ok(p) => self.at(&p)?.clone(), Err(_) => V::Fun(n.clone()) },
                _ => V::At(self.place(a)?),
            },
            K::Closure(l, b) => {
                self.closures.push((l, b));
                V::Closure(self.frames.len() - 1, self.closures.len() - 1)
            }
            K::Make(n, a) => match &e.t {
                T::Arr(n, _) if a.len() == 1 => V::A((0..*n).map(|_| self.ex(&a[0])).collect::<R<_>>()?),
                T::Arr(..) | T::Struct(_) | T::Tup(_) => V::A(self.numbers(a)?),
                T::List(..) => V::L(self.numbers(a)?),
                _ => V::E(*n, self.numbers(a)?),
            },
            K::New(n, a) => {
                let v = self.numbers(a)?;
                // As many as there is room for.
                if self.nodes.len() > 50 { return Err(Stop::Deep) }
                self.nodes.push(if let T::Ref(t) = &e.t && let T::Struct(_) = **t { V::A(v) } else { V::E(*n, v) });
                V::R(self.nodes.len() - 1)
            }
            K::If(c, a, b) => if self.holds(c)? { self.ex(a)? } else { self.ex(b)? },
            K::Match(a, l) => {
                let from = self.whole_of(a)?;
                for (p, e) in l {
                    if self.fits(p, &from)? {
                        return self.scope(|s| { s.name(p, &from, &a.t)?; s.ex(e) });
                    }
                }
                return bad("no arm")
            }
            K::Block(b, a) => self.scope(|s| { for x in b { s.stmt(x)? } s.ex(a) })?,
            K::Replace(a, b) => {
                let v = self.ex(b)?;
                let p = self.place(a)?;
                std::mem::replace(self.at(&p)?, v)
            }
            K::Push(a, b) => {
                let T::List(max, _) = a.t else { return bad("a list") };
                let p = self.place(a)?;
                let v = self.ex(b)?;
                let V::L(l) = self.at(&p)? else { return bad("a list") };
                if l.len() < max { l.push(v); V::N(1) } else { V::N(0) }
            }
            K::Pop(a) => {
                let p = self.place(a)?;
                let V::L(l) = self.at(&p)? else { return bad("a list") };
                match l.pop() { Some(v) => V::E(1, vec![v]), None => V::E(0, vec![]) }
            }
            K::Try(a) => match self.ex(a)? {
                V::E(0, _) => return Err(Stop::Return(V::E(0, vec![]))),
                V::E(_, mut l) => l.remove(0),
                v => return bad(format!("?: {v:?}")),
            },
            K::Chain(from, l, end) => {
                let mut acc = V::N((end.name == "all") as i64);
                // The first value of a fold stands behind what the chain goes over.
                let mut first = if end.name == "fold" { Some(&end.args[0]) } else { None };
                self.chain(from, l, e.id, &mut |s, v| {
                    if let Some(e) = first.take() { acc = s.ex(e)? }
                    let Some(v) = v else { return Ok(true) };
                    acc = match end.name {
                        "sum" => match (&acc, v) { (V::N(a), V::N(b)) => V::N(wrap(&e.t, a + b)), _ => return bad("sum") },
                        "count" => match &acc { V::N(a) => V::N(wrap(&U16, a + 1)), _ => return bad("count") },
                        "fold" => { let f = s.ex(&end.args[1])?; s.value(f, vec![acc.clone(), v])? }
                        "any" | "all" => { let f = s.ex(&end.args[0])?; s.value(f, vec![v])? }
                        n => return bad(n),
                    };
                    Ok(!(end.name == "any" && acc == V::N(1) || end.name == "all" && acc == V::N(0)))
                })?;
                acc
            }
        })
    }
    /// Gives the values one by one, until that says that it is enough; nothing first, when it is
    /// known what the chain goes over.
    fn chain(&mut self, from: &'a Ex, l: &'a [Link], id: u32, to: &mut dyn FnMut(&mut Self, Option<V>) -> R<bool>) -> R<()> {
        let source = |s: &mut Self, e: &'a Ex| -> R<(Option<i64>, V, usize)> {
            match &e.k {
                // A range stands in a cut of nothing.
                K::Cut(a, Some(x), Some(y)) if matches!(a.k, K::Text(_)) && a.t == T::None => {
                    let (x, y) = (s.number(x)?, s.number(y)?);
                    Ok((Some(x), V::Gone, (y - x).max(0) as usize))
                }
                _ => s.view(e).map(|(v, n)| (None, v, n)),
            }
        };
        let get = |s: &mut Self, f: &(Option<i64>, V, usize), i: usize| -> R<V> { match f.0 { Some(x) => Ok(V::N(x + i as i64)), None => s.part(&f.1, i) } };
        let first = source(self, from)?;
        let mut others = vec![];
        for s in l { if s.name == "zip" { others.push(source(self, &s.args[0])?) } }
        // `rev` and `step_by` come first, in any order.
        let mut order: Vec<usize> = (0..first.2).collect();
        for s in l {
            match s.name {
                "rev" => order.reverse(),
                "step_by" => { let n = self.number(&s.args[0])? as usize; order = order.into_iter().step_by(n).collect() }
                _ => (),
            }
        }
        to(self, None)?;
        let mut counts = vec![0; l.len()];
        'next: for i in order {
            self.tick(id)?;
            let mut v = get(self, &first, i)?;
            let mut z = 0;
            for (n, s) in l.iter().enumerate() {
                v = match s.name {
                    "map" => { let f = self.ex(&s.args[0])?; self.value(f, vec![v])? }
                    "filter" => { let f = self.ex(&s.args[0])?; if self.value(f, vec![v.clone()])? == V::N(0) { continue 'next } v }
                    "enumerate" => { counts[n] += 1; V::A(vec![V::N(counts[n] - 1), v]) }
                    "zip" => {
                        // How often something came as far as here.
                        let at = counts[n] as usize;
                        counts[n] += 1;
                        z += 1;
                        if at >= others[z - 1].2 { return Ok(()) }
                        let b = get(self, &others[z - 1], at)?;
                        V::A(vec![v, b])
                    }
                    _ => v,
                }
            }
            if !to(self, Some(v))? { break }
        }
        Ok(())
    }
    /// What is matched: where it is, so that names can stand for what is there. What has an owner
    /// leaves a variable when a pattern takes something out of it, which is seen to in `name`.
    fn whole_of(&mut self, e: &'a Ex) -> R<Place> {
        let p = self.place(e)?;
        Ok(match self.at(&p)? { V::R(k) => Place { node: true, obj: *k, path: vec![] }, _ => p })
    }
    fn fits(&mut self, p: &Pat, from: &Place) -> R<bool> {
        let v = self.at(from)?;
        Ok(match (p, &*v) {
            (Pat::Rest, _) => true,
            (Pat::Nums(l), V::N(n)) => l.contains(n),
            (Pat::Of(l, _), V::E(n, _)) => l.contains(n),
            (_, v) => return bad(format!("{p:?} of {v:?}")),
        })
    }
    fn name(&mut self, p: &'a Pat, from: &Place, t: &T) -> R<()> {
        let Pat::Of(l, names) = p else { return Ok(()) };
        let kinds = self.p.variants(t)[l[0]].clone();
        for (i, n) in names.iter().enumerate() {
            let Some((by, n)) = n else { continue };
            let part = from.part(i);
            let v = match by {
                By::Value if owns(self.p, &kinds[i]) => std::mem::replace(self.at(&part)?, V::Gone),
                By::Value => self.at(&part)?.clone(),
                _ => V::At(part),
            };
            self.bind(n, v)
        }
        Ok(())
    }
    fn turn(&mut self, r: R<()>) -> R<bool> {
        match r { Ok(()) | Err(Stop::Continue) => Ok(true), Err(Stop::Break) => Ok(false), Err(e) => Err(e) }
    }
    fn stmt(&mut self, s: &'a S) -> R<()> {
        self.tick(0)?;
        match &s.k {
            Sk::Let { name, e, .. } => { let v = self.ex(e)?; let p = self.new(v); self.frames.last_mut().unwrap().vars.push((name.clone(), p)) }
            Sk::Apart(l, e) => {
                let V::A(v) = self.ex(e)? else { return bad("a tuple") };
                for (n, v) in l.iter().zip(v) { match n { Some(n) => self.bind(n, v), None => self.lost(v) } }
            }
            Sk::Set(p, op, e) => {
                let v = self.ex(e)?;
                let p = self.place(p)?;
                let old = self.at(&p)?.clone();
                let mut zero = false;
                *self.at(&p)? = match (op, &old, v) {
                    (Some(op), V::N(a), V::N(b)) => { zero = *op == Op::Div && b == 0 && a.abs() < 256; V::N(calc(*op, &if let Sk::Set(p, ..) = &s.k { p.t.clone() } else { T::None }, *a, b)) }
                    (_, _, v) => v,
                };
                self.zero |= zero;
                self.lost(old)
            }
            Sk::Do(e) => { let v = self.ex(e)?; self.lost(v) }
            Sk::If(c, a, b) => { let b = if self.holds(c)? { a } else { b }; self.block(b)? }
            Sk::IfLet(p, e, c, a, b) => {
                let from = self.whole_of(e)?;
                let mut yes = self.fits(p, &from)?;
                if yes {
                    self.scope(|s| {
                        s.name(p, &from, &e.t)?;
                        if let Some(c) = c { yes = s.holds(c)? }
                        if yes { s.block(a) } else { Ok(()) }
                    })?
                }
                if !yes { self.block(b)? }
            }
            Sk::LetElse(p, e, b) => {
                let from = self.whole_of(e)?;
                if self.fits(p, &from)? { self.name(p, &from, &e.t)? } else { self.block(b)?; return bad("an else that goes on") }
            }
            Sk::While(c, b) => while self.holds(c)? {
                self.tick(s.id)?;
                let r = self.block(b);
                if !self.turn(r)? { break }
            },
            Sk::WhileLet(p, e, b) => loop {
                self.tick(s.id)?;
                let from = self.whole_of(e)?;
                if !self.fits(p, &from)? { break }
                let r = self.scope(|s| { s.name(p, &from, &e.t)?; s.block(b) });
                if !self.turn(r)? { break }
            },
            Sk::Loop(b) => loop {
                self.tick(s.id)?;
                let r = self.block(b);
                if !self.turn(r)? { break }
            },
            Sk::For(n, a, b, body) => {
                let (mut i, end) = (self.number(a)?, self.number(b)?);
                while i < end {
                    self.tick(s.id)?;
                    let r = self.scope(|s| { s.bind(n, V::N(i)); s.block(body) });
                    if !self.turn(r)? { break }
                    i += 1
                }
            }
            Sk::Each(n, places, e, body) => {
                if let K::Chain(from, l, _) = &e.k {
                    return self.chain(from, l, s.id, &mut |s, v| {
                        let Some(v) = v else { return Ok(true) };
                        let r = s.scope(|s| { s.names(n, v); s.block(body) });
                        s.turn(r)
                    });
                }
                let (v, len) = self.view(e)?;
                for i in 0..len {
                    self.tick(s.id)?;
                    let x = if *places { let V::S(p, at, _) = &v else { return bad("places of a text") }; V::At(p.part(at + i)) } else { self.part(&v, i)? };
                    let r = self.scope(|s| { s.bind(n, x); s.block(body) });
                    if !self.turn(r)? { break }
                }
            }
            Sk::Match(e, l) => {
                let from = self.whole_of(e)?;
                for (p, b) in l {
                    if self.fits(p, &from)? { return self.scope(|s| { s.name(p, &from, &e.t)?; s.block(b) }) }
                }
                return bad("no arm")
            }
            Sk::Block(b) => self.block(b)?,
            Sk::Break => return Err(Stop::Break),
            Sk::Continue => return Err(Stop::Continue),
            Sk::Return(None) => return Err(Stop::Return(V::Gone)),
            Sk::Return(Some(e)) => { let v = self.ex(e)?; return Err(Stop::Return(v)) }
            Sk::Print(l) => {
                for (i, (e, how)) in l.iter().enumerate() {
                    let n = self.number(e)?;
                    // Text takes long on the machine.
                    self.fuel = self.fuel.saturating_sub(20);
                    let t = match *how {
                        _ if e.t == T::Bool => (n != 0).to_string(),
                        ":5" => format!("{n:5}"),
                        ":05" => format!("{n:05}"),
                        ":x" => format!("{n:x}"),
                        ":04x" => format!("{n:04x}"),
                        _ => n.to_string(),
                    };
                    self.said += &t;
                    self.said += if i + 1 < l.len() { " " } else { "\n" }
                }
            }
            Sk::Assert(e) => if !self.holds(e)? { return Err(Stop::Panic(s.id)) },
        }
        Ok(())
    }
    /// `i`, or `(i, x)`.
    fn names(&mut self, n: &str, v: V) {
        match (n.strip_prefix('('), v) {
            (Some(n), V::A(l)) => for (n, v) in n.trim_end_matches(')').split(", ").zip(l) { self.bind(n, v) },
            (_, v) => self.bind(n, v),
        }
    }
}
pub fn owns(p: &Prog, t: &T) -> bool {
    match t {
        T::Own => true,
        T::Opt(t) | T::Arr(_, t) => owns(p, t),
        T::Tup(l) => l.iter().any(|t| owns(p, t)),
        T::Struct(_) => p.fields(t).iter().any(|t| owns(p, t)),
        T::Enum(_) => p.variants(t).iter().flatten().any(|t| owns(p, t)),
        _ => false,
    }
}
