//! Small functions put into their callers, and functions that take a closure put there
//! together with it. A pass of its own between checking and code generation: without it
//! every program means the same, so a compiler that cannot keep bodies may leave it out.
use crate::codegen::{self, Inline, Options};
use crate::ir::*;
use crate::opt;

/// Weight of the parts of a body, about bytes / 2.
fn nodes(b: &[S]) -> usize {
    fn ex(e: &Ex) -> usize {
        1 + e.kids().into_iter().map(ex).sum::<usize>()
    }
    let mut n = 0;
    each_ex(b, &mut |e| n += ex(e));
    each_s(b, &mut |_| n += 1);
    n
}
fn calls_in(e: &Ex, f: &mut dyn FnMut(usize)) {
    e.any(&mut |e| {
        if let K::Call(n, _) = &e.k {
            f(*n)
        }
        false
    });
}
fn each_call(b: &[S], f: &mut dyn FnMut(usize)) {
    each_ex(b, &mut |e| calls_in(e, f));
    each_s(b, &mut |s| {
        if let S::CallE(n, ..) = s {
            f(*n)
        }
    })
}
fn mentions(b: &[S], v: V) -> bool {
    let mut r = false;
    each_ex(b, &mut |e| r |= e.any(&mut |e| matches!(e.k, K::Local(x) | K::Addr(Base::Local(x), _) if x == v)));
    r
}
fn uses(b: &[S], v: V) -> usize {
    let mut n = 0;
    each_ex(b, &mut |e| n += count(e, v));
    n
}
fn count(e: &Ex, v: V) -> usize {
    (e.k == K::Local(v)) as usize + e.kids().into_iter().map(|k| count(k, v)).sum::<usize>()
}
fn sets(b: &[S], v: V) -> usize {
    let mut n = 0;
    each_s(b, &mut |s| match s {
        S::Set(x, _) if *x == v => n += 1,
        S::CallE(_, _, x, y) | S::Wide(_, x, y, _) if *x == v || *y == v => n += 1,
        _ => (),
    });
    n
}
fn var(w: u8, ptr: bool) -> Var {
    Var { name: String::new(), w, ptr, agg: 0, addr_taken: false, range: None, ty: String::new() }
}
fn new(vars: &mut Vec<Var>, mut v: Var) -> V {
    if v.name.is_empty() {
        v.name = format!("t{}", vars.len())
    }
    vars.push(v);
    vars.len() - 1
}
// ---- the end of a body ----
fn has_ret(s: &S) -> bool {
    let mut r = false;
    each_s(std::slice::from_ref(s), &mut |s| r |= matches!(s, S::Ret(_) | S::RetE(..)));
    r
}
/// A break of this loop itself, not of one inside.
fn breaks(b: &[S]) -> bool {
    b.iter().any(|s| match s {
        S::Break => true,
        S::If(_, t, e) => breaks(t) || breaks(e),
        S::Switch(_, a, o, _) => a.iter().any(|a| breaks(&a.1)) || breaks(o),
        _ => false,
    })
}
/// The list never reaches its end.
fn ends(b: &[S]) -> bool {
    b.iter().any(|s| match s {
        S::Ret(_) | S::RetE(..) | S::Break | S::Continue => true,
        S::If(_, t, e) => ends(t) && ends(e),
        S::Switch(_, a, o, all) => a.iter().all(|a| ends(&a.1)) && (*all || ends(o)),
        S::Loop(l) => forever(l),
        _ => false,
    })
}
fn forever(l: &Loop) -> bool {
    l.top.is_none() && l.bot.is_none() && !breaks(&l.body)
}
type Out<'a> = &'a dyn Fn(&S) -> Vec<S>;
/// Put `out` in place of every return, so that the body falls through at its end instead.
/// Without a jump over the rest this works for most bodies, not for all.
fn rets(b: &[S], early: &mut bool, out: Out) -> Option<Vec<S>> {
    let mut v = Vec::new();
    for (i, s) in b.iter().enumerate() {
        if !has_ret(s) {
            v.push(s.clone());
            if ends(std::slice::from_ref(s)) {
                return Some(v);
            }
            continue;
        }
        let rest = &b[i + 1..];
        // The rest goes where the statement can fall through; more than once only if small.
        let small = nodes(rest) <= 8;
        let with = |b: &[S]| -> Vec<S> { if ends(b) { b.to_vec() } else { [b, rest].concat() } };
        match s {
            S::Ret(_) | S::RetE(..) => v.extend(out(s)),
            S::If(c, t, e) => {
                if !ends(t) && !ends(e) && !small {
                    return None;
                }
                v.push(S::If(c.clone(), rets(&with(t), early, out)?, rets(&with(e), early, out)?))
            }
            S::Switch(c, a, o, all) => {
                let open = a.iter().filter(|a| !ends(&a.1)).count() + (!*all && !ends(o)) as usize;
                if open > 1 && !small {
                    return None;
                }
                let a = a.iter().map(|(k, b)| Some((k.clone(), rets(&with(b), early, out)?))).collect::<Option<_>>()?;
                let o = if *all { vec![] } else { rets(&with(o), early, out)? };
                v.push(S::Switch(c.clone(), a, o, *all))
            }
            S::Loop(l) => {
                if !forever(l) {
                    // Leaving the loop goes to its end: the last result must be known before.
                    match rest {
                        [] => (),
                        [s @ (S::Ret(None) | S::Ret(Some(Ex { k: K::Int(_) | K::Addr(..), .. })) | S::RetE(Ex { k: K::Int(_), .. }, None))] => v.extend(out(s)),
                        _ => return None,
                    }
                    *early = true
                }
                let mut l = l.clone();
                l.body = leave(&l.body, out)?;
                v.push(S::Loop(l));
            }
            _ => unreachable!(),
        }
        return Some(v);
    }
    Some(v)
}
/// Returns inside a loop: the result, then out of the loop.
fn leave(b: &[S], out: Out) -> Option<Vec<S>> {
    let mut v = Vec::new();
    for s in b {
        v.push(match s {
            s if !has_ret(s) => s.clone(),
            S::Ret(_) | S::RetE(..) => {
                v.extend(out(s));
                v.push(S::Break);
                return Some(v);
            }
            S::If(c, t, e) => S::If(c.clone(), leave(t, out)?, leave(e, out)?),
            S::Switch(c, a, o, all) => S::Switch(c.clone(), a.iter().map(|(k, b)| Some((k.clone(), leave(b, out)?))).collect::<Option<_>>()?, leave(o, out)?, *all),
            _ => return None,
        })
    }
    Some(v)
}
/// `if c { return true } return e` is one expression.
fn as_value(b: &[S]) -> Option<Ex> {
    fn flag(e: &Ex) -> bool {
        e.w == 1 && matches!(e.k, K::Int(0 | 1) | K::Cmp(..) | K::And(..) | K::Or(..) | K::Not(_))
    }
    let bx = |e: Ex| Box::new(e);
    match b {
        [S::Ret(Some(e)), ..] => Some(e.clone()),
        [S::If(c, t, e), rest @ ..] => {
            let with = |b: &[S]| if ends(b) { as_value(b) } else { as_value(&[b, rest].concat()) };
            let (t, e) = (with(t)?, with(e)?);
            if !flag(&t) || !flag(&e) {
                return None;
            }
            let not = |e: Ex| Ex::new(1, K::Not(bx(e)));
            Some(match (t.as_int(), e.as_int()) {
                (Some(1), Some(0)) => c.clone(),
                (Some(0), Some(1)) => not(c.clone()),
                (Some(1), _) => Ex::new(1, K::Or(bx(c.clone()), bx(e))),
                (Some(0), _) => Ex::new(1, K::And(bx(not(c.clone())), bx(e))),
                (_, Some(0)) => Ex::new(1, K::And(bx(c.clone()), bx(t))),
                (_, Some(1)) => Ex::new(1, K::Or(bx(not(c.clone())), bx(t))),
                _ => return None,
            })
        }
        _ => None,
    }
}
// ---- one function into another ----
#[derive(Clone)]
enum To {
    Var(V),
    Ex(Ex),
}
fn move_ex(e: &mut Ex, to: &[To]) {
    match &mut e.k {
        K::Local(v) => {
            match &to[*v] {
                To::Var(n) => *v = *n,
                To::Ex(x) => *e = x.clone(),
            }
            return;
        }
        K::Addr(Base::Local(v), _) => {
            let To::Var(n) = &to[*v] else { unreachable!() };
            *v = *n
        }
        _ => (),
    }
    for k in e.kids_mut() {
        move_ex(k, to)
    }
}
fn move_body(b: &mut [S], to: &[To]) {
    each_ex_mut(b, &mut |e| move_ex(e, to));
    let g = |v: &mut V| {
        let To::Var(n) = &to[*v] else { unreachable!() };
        *v = *n
    };
    each_s_mut(b, &mut |s| match s {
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
}
/// The expressions a statement works out itself, in the order of their calls.
fn direct(s: &mut S) -> Vec<&mut Ex> {
    match s {
        S::Set(_, e) | S::Expr(e) | S::Ret(Some(e)) | S::If(e, ..) | S::Switch(e, ..) => vec![e],
        S::Store(a, e) => vec![e, a],
        S::CallE(_, a, ..) => a.iter_mut().collect(),
        S::Wide(_, _, _, a) => a.iter_mut().collect(),
        S::RetE(a, b) => std::iter::once(a).chain(b).collect(),
        S::Loop(_) | S::Break | S::Continue | S::Ret(None) => vec![],
    }
}
struct Into<'a> {
    p: &'a Program,
    /// To be replaced, and of those the ones that fit anywhere, not only in 'return f(x)'.
    all: &'a dyn Fn(usize) -> bool,
    want: &'a dyn Fn(usize) -> bool,
    vars: Vec<Var>,
    /// Calls of the statement still to come, and how many of them are wanted.
    left: usize,
    wanted: usize,
    /// The variable of the latest result, whether it is set early, and where its body begins.
    last: Option<(V, bool, usize)>,
}
impl Into<'_> {
    fn temp(&mut self, w: u8, ptr: bool) -> V {
        new(&mut self.vars, var(w, ptr))
    }
    fn has_want(&self, e: &Ex) -> bool {
        let mut r = false;
        calls_in(e, &mut |n| r |= (self.want)(n));
        r
    }
    fn block(&mut self, b: Vec<S>) -> Vec<S> {
        let mut out = Vec::new();
        for mut s in b {
            if let S::Loop(l) = &mut s {
                if let Some(e) = &mut l.bot {
                    self.small(e)
                }
                if let Some(e) = &mut l.top {
                    self.small(e);
                    // Whatever needs statements of its own is tested inside the loop.
                    if self.has_want(e) && l.bot.is_none() {
                        let c = l.top.take().unwrap();
                        l.body.insert(0, S::If(Ex::new(1, K::Not(Box::new(c))), vec![S::Break], vec![]))
                    }
                }
                l.body = self.block(std::mem::take(&mut l.body));
                l.step = self.block(std::mem::take(&mut l.step));
                out.push(s);
                continue;
            }
            self.left = 0;
            self.last = None;
            self.wanted = 0;
            for e in direct(&mut s) {
                calls_in(e, &mut |n| {
                    self.left += 1;
                    self.wanted += (self.want)(n) as usize
                })
            }
            let mut root = None;
            if let S::CallE(f, ..) = &s
                && (self.want)(*f)
            {
                root = Some(*f)
            }
            // 'return f(x)' keeps the returns of f.
            if let S::Ret(Some(Ex { k: K::Call(f, a), .. })) = &mut s
                && (self.all)(*f)
            {
                self.wanted += !(self.want)(*f) as usize;
                for a in a.iter_mut() {
                    self.calls(a, &mut out)
                }
                let (f, a) = (*f, std::mem::take(a));
                let b = self.body(f, a, &mut out, None).0;
                out.extend(b);
                continue;
            }
            if self.wanted > 0 || root.is_some() {
                self.left += root.is_some() as usize;
                self.wanted += root.is_some() as usize;
                let several = matches!(s, S::RetE(..) | S::Wide(..));
                let mut later = 0;
                let mut list = direct(&mut s);
                let n = list.len();
                for (k, e) in list.iter().enumerate() {
                    if self.has_want(e) {
                        later = k
                    }
                }
                for (k, e) in list.iter_mut().enumerate().take(n) {
                    self.calls(e, &mut out);
                    if several && k < later && (e.has_load() || e.has_call()) {
                        let t = self.temp(e.w, false);
                        out.push(S::Set(t, std::mem::replace(*e, Ex::local(e.w, t))))
                    }
                }
                if let (Some(f), S::CallE(_, a, x, y)) = (root, &mut s) {
                    self.left -= 1;
                    self.wanted -= 1;
                    let (mut x1, mut y1) = (*x, *y);
                    let a = std::mem::take(a);
                    // The body must not see the results before it is done with their old values.
                    if a.iter().any(|a| a.uses(*x) || a.uses(*y)) {
                        (x1, y1) = (self.temp(self.vars[*x].w, false), self.temp(self.vars[*y].w, self.vars[*y].ptr))
                    }
                    let b = self.body(f, a, &mut out, Some(&|s| match s {
                        S::RetE(t, v) => {
                            let mut o = vec![S::Set(x1, t.clone())];
                            if let Some(v) = v {
                                o.push(S::Set(y1, v.clone()))
                            }
                            o
                        }
                        _ => unreachable!(),
                    })).0;
                    out.extend(b);
                    if x1 != *x {
                        out.extend([S::Set(*x, Ex::local(self.vars[*x].w, x1)), S::Set(*y, Ex::local(self.vars[*y].w, y1))])
                    }
                    continue;
                }
                // A value that is only stored in a variable goes there directly.
                if let (S::Set(v, Ex { k: K::Local(x), .. }), Some((t, early, from))) = (&s, self.last)
                    && *x == t
                    && self.vars[t].w == self.vars[*v].w
                    && (!early || !mentions(&out[from..], *v))
                {
                    let v = *v;
                    each_s_mut(&mut out[from..], &mut |s| if let S::Set(x, _) = s && *x == t { *x = v });
                    continue;
                }
            }
            match &mut s {
                S::If(_, t, e) => {
                    *t = self.block(std::mem::take(t));
                    *e = self.block(std::mem::take(e))
                }
                S::Switch(_, a, o, _) => {
                    for (_, b) in a {
                        *b = self.block(std::mem::take(b))
                    }
                    *o = self.block(std::mem::take(o))
                }
                _ => (),
            }
            out.push(s)
        }
        // What is left of calls without a result.
        out.retain(|s| !matches!(s, S::Expr(Ex { k: K::Int(_), .. })));
        out
    }
    /// Calls of an expression, in order; wanted ones become their bodies, before it.
    fn calls(&mut self, e: &mut Ex, pre: &mut Vec<S>) {
        if !e.has_call() {
            return;
        }
        match &mut e.k {
            K::And(a, b) | K::Or(a, b) => {
                self.calls(a, pre);
                calls_in(b, &mut |f| {
                    self.left = self.left.saturating_sub(1);
                    self.wanted -= (self.want)(f) as usize
                });
                self.small(b);
                self.flag(e, pre);
            }
            K::Not(a) => {
                self.calls(a, pre);
                self.flag(e, pre)
            }
            K::Call(f, a) => {
                for a in a.iter_mut() {
                    self.calls(a, pre)
                }
                self.left = self.left.saturating_sub(1);
                if !(self.want)(*f) {
                    if self.wanted > 0 {
                        self.keep(e, pre)
                    }
                    return;
                }
                self.wanted -= 1;
                let (f, a) = (*f, std::mem::take(a));
                let c = &self.p.funcs[f];
                if c.ret_w == 0 {
                    let b = self.body(f, a, pre, Some(&|_| vec![])).0;
                    pre.extend(b);
                    *e = Ex::int(1, 0);
                    return;
                }
                let t = self.temp(c.ret_w, c.ret_ptr);
                let (mut b, early) = self.body(f, a, pre, Some(&|s| match s {
                    S::Ret(Some(e)) => vec![S::Set(t, e.clone())],
                    _ => unreachable!(),
                }));
                // The value itself, when nothing can change it before it is used.
                if let Some(S::Set(x, v)) = b.last()
                    && *x == t
                    && sets(&b, t) == 1
                    && (self.left == 0 || !v.has_load() && !v.has_call())
                {
                    *e = v.clone();
                    b.pop();
                    pre.extend(b);
                    return;
                }
                self.last = Some((t, early, pre.len()));
                pre.extend(b);
                *e = Ex::local(e.w, t)
            }
            _ => {
                for k in e.kids_mut() {
                    self.calls(k, pre)
                }
            }
        }
    }
    fn keep(&mut self, e: &mut Ex, pre: &mut Vec<S>) {
        let ptr = matches!(&e.k, K::Call(f, _) if *f < self.p.funcs.len() && self.p.funcs[*f].ret_ptr);
        let t = self.temp(e.w, ptr);
        pre.push(S::Set(t, std::mem::replace(e, Ex::local(e.w, t))))
    }
    /// A condition with calls was worked out in their order; keep it there if others follow.
    fn flag(&mut self, e: &mut Ex, pre: &mut Vec<S>) {
        if self.wanted > 0 || self.left > 0 && (e.has_load() || e.has_call()) {
            self.keep(e, pre)
        }
    }
    /// Replace wanted calls where nothing can go before the expression.
    fn small(&self, e: &mut Ex) {
        for k in e.kids_mut() {
            self.small(k)
        }
        if let Some(v) = self.value(e) {
            *e = v
        }
    }
    fn value(&self, e: &Ex) -> Option<Ex> {
        let K::Call(f, a) = &e.k else { return None };
        if !(self.want)(*f) {
            return None;
        }
        let c = &self.p.funcs[*f];
        let mut v = as_value(&c.body)?;
        let mut to: Vec<To> = (0..c.vars.len()).map(To::Var).collect();
        for (p, a) in c.params.iter().zip(a) {
            let n = count(&v, *p);
            let cheap = matches!(a.k, K::Int(_) | K::Local(_) | K::Addr(..));
            if !(cheap || n == 1 && !a.has_call() && !a.has_io() || n == 0 && a.idle()) || a.w != c.vars[*p].w {
                return None;
            }
            // A load must not move behind a call.
            if a.has_load() && v.has_call() {
                return None;
            }
            to[*p] = To::Ex(a.clone())
        }
        let mut own = false;
        v.any(&mut |e| {
            own |= matches!(e.k, K::Local(x) | K::Addr(Base::Local(x), _) if !c.params.contains(&x)) || matches!(e.k, K::Addr(Base::Local(_), _));
            false
        });
        if own {
            return None;
        }
        move_ex(&mut v, &to);
        straight(self.p, &mut v);
        Some(v)
    }
    /// The body with fresh variables, its arguments set in `pre`. Says whether a result may
    /// be set before the end.
    fn body(&mut self, f: usize, args: Vec<Ex>, pre: &mut Vec<S>, out: Option<Out>) -> (Vec<S>, bool) {
        let c = &self.p.funcs[f];
        let mut early = false;
        // Results are marked first: they belong to the caller, whose variables differ.
        let mut b = c.body.clone();
        let mut to: Vec<To> = Vec::new();
        for v in &c.vars {
            to.push(To::Var(new(&mut self.vars, v.clone())))
        }
        for (p, a) in c.params.iter().zip(args) {
            let To::Var(me) = to[*p].clone() else { unreachable!() };
            if c.vars[*p].addr_taken {
                pre.push(S::Store(Ex::new(2, K::Addr(Base::Local(me), 0)), a));
                continue;
            }
            let fixed = sets(&c.body, *p) == 0 && a.w == c.vars[*p].w;
            let n = uses(&c.body, *p);
            if fixed && (matches!(a.k, K::Int(_) | K::Local(_) | K::Addr(..)) || n == 0 && a.idle()) {
                to[*p] = To::Ex(a);
                continue;
            }
            pre.push(S::Set(me, a))
        }
        move_body(&mut b, &to);
        straighten(self.p, &mut b);
        if let Some(out) = out {
            if let Some(v) = as_value(&b) {
                return (out(&S::Ret(Some(v))), false);
            }
            b = rets(&b, &mut early, out).unwrap()
        }
        (b, early)
    }
}
/// Calls through a value that is now known go straight to the function.
fn straight(p: &Program, e: &mut Ex) {
    for k in e.kids_mut() {
        straight(p, k)
    }
    if let K::Call(f, a) = &mut e.k {
        known(p, f, a)
    }
}
fn straighten(p: &Program, b: &mut [S]) {
    each_ex_mut(b, &mut |e| straight(p, e));
    each_s_mut(b, &mut |s| {
        if let S::CallE(f, a, ..) = s {
            known(p, f, a)
        }
    })
}
fn known(p: &Program, f: &mut usize, a: &mut Vec<Ex>) {
    if *f >= p.funcs.len() {
        let n = p.sigs[*f - p.funcs.len()].params.len();
        if let K::Addr(Base::Func(t), 0) = a[n].k {
            *f = t;
            let env = a.pop().filter(|_| a.len() > n);
            a.truncate(n);
            if p.funcs[t].env {
                a.push(env.unwrap())
            }
        }
    }
}
/// `g` with every call of `f` replaced, and the closures that become known with it.
fn into(p: &Program, g: &Func, f: usize) -> Option<Func> {
    let mut r = g.clone();
    let mut want: Box<dyn Fn(usize) -> bool> = Box::new(move |n| n == f);
    for _ in 0..6 {
        let fits: Vec<bool> = p.funcs.iter().enumerate().map(|(n, f)| want(n) && f.text.is_none() && rets(&f.body, &mut false, &|_| vec![]).is_some()).collect();
        let fit = |n: usize| fits.get(n) == Some(&true);
        let mut cx = Into { p, all: &*want, want: &fit, vars: std::mem::take(&mut r.vars), left: 0, wanted: 0, last: None };
        let b = cx.block(std::mem::take(&mut r.body));
        r.vars = cx.vars;
        r.body = b;
        clean(p, &mut r);
        let mut more = false;
        each_call(&r.body, &mut |n| more |= n < p.funcs.len() && p.funcs[n].env);
        if !more {
            return Some(r);
        }
        // A closure is called where its variables are: only its body fits there.
        let env: Vec<bool> = p.funcs.iter().map(|f| f.env).collect();
        want = Box::new(move |n| env.get(n) == Some(&true))
    }
    None
}
// ---- cleaning up ----
fn small_const(e: &Ex) -> bool {
    matches!(e.k, K::Int(_) | K::Addr(..))
}
pub fn clean(p: &Program, f: &mut Func) {
    for _ in 0..8 {
        straighten(p, &mut f.body);
        opt::map_body(&mut f.body, &mut opt::simplify);
        opt::fold_ifs(&mut f.body);
        let mut hit = consts(f);
        hit |= slots(f);
        hit |= dead(f);
        let whole = f.clone();
        hit |= forward(&mut f.body, &mut f.vars, &whole);
        hit |= counted(&mut f.body, &mut f.vars, &whole);
        hit |= turns(f);
        let whole = f.clone();
        hit |= thread(&mut f.body, &whole);
        if !hit {
            break;
        }
    }
    tidy(f)
}
/// `v = u` or `v = u + c`, where one statement alone writes to v, and one to u: whether v stays what
/// u is. In a loop that one gives u another value in each turn, while v may still be asked for
/// that of a turn before: the value in an Option is only written where there is one. So all that
/// reads v has to stand behind, in the same list.
fn lasting(b: &[S], inside: bool, f: &Func, n: &[i32], keeps: &mut [bool]) {
    for (i, s) in b.iter().enumerate() {
        match s {
            S::Set(v, e) if n[*v] == 1 => {
                let u = match &e.k {
                    K::Local(u) => *u,
                    K::Bin(Op::Add, a, _) if let K::Local(u) = a.k => u,
                    _ => continue,
                };
                let mut left = uses(&f.body, *v);
                keeps[*v] = !inside || f.params.contains(&u) || stays(&b[i + 1..], *v, u, &mut true, &mut left) && left == 0
            }
            S::If(_, t, e) => {
                lasting(t, inside, f, n, keeps);
                lasting(e, inside, f, n, keeps)
            }
            S::Switch(_, a, o, _) => {
                a.iter().for_each(|a| lasting(&a.1, inside, f, n, keeps));
                lasting(o, inside, f, n, keeps)
            }
            S::Loop(l) => {
                lasting(&l.body, true, f, n, keeps);
                lasting(&l.step, true, f, n, keeps)
            }
            _ => (),
        }
    }
}
/// Variables that are set once, to a constant.
fn consts(f: &mut Func) -> bool {
    let mut n = vec![0; f.vars.len()];
    let mut to: Vec<Option<Ex>> = vec![None; f.vars.len()];
    f.params.iter().for_each(|p| n[*p] = 2);
    each_s(&f.body, &mut |s| match s {
        S::Set(v, e) => {
            n[*v] += 1;
            to[*v] = Some(e.clone()).filter(|e| small_const(e) && e.w == f.vars[*v].w)
        }
        S::CallE(_, _, a, b) | S::Wide(_, a, b, _) => {
            n[*a] += 2;
            n[*b] += 2
        }
        _ => (),
    });
    // Not one whose address is somewhere: it may get another value there.
    each_ex(&f.body, &mut |e| {
        e.any(&mut |e| {
            if let K::Addr(Base::Local(v), _) = e.k {
                n[v] += 2
            }
            false
        });
    });
    for (v, x) in to.iter_mut().enumerate() {
        if n[v] != 1 {
            *x = None
        }
    }
    // Or to another variable that is set once: then both are the same for good, but for what a
    // loop does.
    let plain = |v: V| !f.vars[v].addr_taken && f.vars[v].agg == 0;
    let mut keeps = vec![false; n.len()];
    lasting(&f.body, false, f, &n, &mut keeps);
    let copies: Vec<Option<Ex>> = {
        let mut c = vec![None; n.len()];
        each_s(&f.body, &mut |s| {
            if let S::Set(v, e @ Ex { k: K::Local(u), .. }) = s
                && n[*v] == 1
                && keeps[*v]
                && n[*u] == 1 + f.params.contains(u) as i32
                && f.vars[*u].w == f.vars[*v].w
                && plain(*v)
                && plain(*u)
            {
                c[*v] = Some(e.clone())
            }
        });
        c
    };
    // Something near where another pointer goes, and only read and written there: an instruction
    // adds as little as that itself.
    let near = {
        let mut at = vec![0; n.len()];
        let mut see = |a: &Ex| match &a.k {
            K::Local(v) => at[*v] += 1,
            K::Bin(Op::Add, x, c) if let (K::Local(v), Some(_)) = (&x.k, c.as_int()) => at[*v] += 1,
            _ => (),
        };
        each_ex(&f.body, &mut |e| {
            e.any(&mut |e| {
                if let K::Load(a) = &e.k {
                    see(a)
                }
                false
            });
        });
        each_s(&f.body, &mut |s| if let S::Store(a, _) = s { see(a) });
        let mut c = vec![None; n.len()];
        each_s(&f.body, &mut |s| {
            if let S::Set(v, e @ Ex { k: K::Bin(Op::Add, a, k), w: 2 }) = s
                && let K::Local(u) = a.k
                && k.as_int().is_some_and(|k| k < 16)
                && n[*v] == 1
                && keeps[*v]
                && n[u] == 1 + f.params.contains(&u) as i32
                && f.vars[*v].w == 2
                && plain(*v)
                && plain(u)
                && at[*v] == uses(&f.body, *v)
                && uses(&f.body, u) > 1
            {
                c[*v] = Some((e.clone(), u))
            }
        });
        c
    };
    for v in 0..n.len() {
        // Not of one that goes away itself.
        let gone = |u: V, to: &[Option<Ex>]| copies[u].is_some() || near[u].is_some() || to[u].is_some();
        if let Some(Ex { k: K::Local(u), .. }) = &copies[v]
            && !gone(*u, &to)
        {
            to[v] = copies[v].clone()
        } else if let Some((e, u)) = &near[v]
            && !gone(*u, &to)
        {
            to[v] = Some(e.clone())
        }
    }
    if to.iter().all(|x| x.is_none()) {
        return false;
    }
    let map: Vec<To> = to.iter().enumerate().map(|(v, x)| x.clone().map_or(To::Var(v), To::Ex)).collect();
    drop_sets(&mut f.body, &|v| to[v].is_some());
    each_ex_mut(&mut f.body, &mut |e| move_ex(e, &map));
    true
}
fn drop_sets(b: &mut Vec<S>, f: &dyn Fn(V) -> bool) {
    b.retain_mut(|s| {
        match s {
            S::Set(v, e) if f(*v) => {
                if e.idle() {
                    return false;
                }
                *s = S::Expr(e.clone())
            }
            S::If(_, t, e) => {
                drop_sets(t, f);
                drop_sets(e, f)
            }
            S::Loop(l) => {
                drop_sets(&mut l.body, f);
                drop_sets(&mut l.step, f)
            }
            S::Switch(_, a, o, _) => {
                a.iter_mut().for_each(|a| drop_sets(&mut a.1, f));
                drop_sets(o, f)
            }
            _ => (),
        }
        true
    })
}
/// Variables that are set and never read.
fn dead(f: &mut Func) -> bool {
    let mut n = vec![0usize; f.vars.len()];
    each_ex(&f.body, &mut |e| {
        e.any(&mut |e| {
            if let K::Local(v) | K::Addr(Base::Local(v), _) = e.k {
                n[v] += 1
            }
            false
        });
    });
    let mut any = false;
    each_s(&f.body, &mut |s| match s {
        S::Set(v, _) => any |= n[*v] == 0,
        // A shift reads its own variables.
        S::Wide(_, a, b, _) => {
            n[*a] += 1;
            n[*b] += 1
        }
        _ => (),
    });
    let mut counts = Vec::new();
    each_s(&f.body, &mut |s| {
        if let S::Loop(l) = s
            && let Some(c) = l.count
        {
            counts.push(c.0)
        }
    });
    for c in counts {
        n[c] += 1
    }
    if any {
        let before = nodes(&f.body);
        drop_sets(&mut f.body, &|v| n[v] == 0);
        return nodes(&f.body) != before;
    }
    false
}
/// Parts of structs, and variables that were lent, which are only ever read and written
/// at fixed places, become variables of their own.
fn slots(f: &mut Func) -> bool {
    #[derive(Default, Clone)]
    struct At {
        out: bool,
        parts: Vec<(i32, u8, bool)>,
    }
    let mut at: Vec<At> = vec![At::default(); f.vars.len()];
    fn see(e: &Ex, at: &mut Vec<At>) {
        match &e.k {
            K::Load(a) if matches!(a.k, K::Addr(Base::Local(_), _)) => part(a, e.w, false, at),
            K::Addr(Base::Local(v), _) => at[*v].out = true,
            _ => e.kids().into_iter().for_each(|k| see(k, at)),
        }
    }
    fn part(a: &Ex, w: u8, ptr: bool, at: &mut [At]) {
        let K::Addr(Base::Local(v), o) = a.k else { unreachable!() };
        match at[v].parts.iter_mut().find(|p| p.0 == o && p.1 == w) {
            Some(p) => p.2 |= ptr,
            None => at[v].parts.push((o, w, ptr)),
        }
    }
    let pointer = |e: &Ex| matches!(e.k, K::Addr(..) | K::Elem { .. }) || matches!(e.k, K::Local(v) if f.vars[v].ptr);
    let mut stores = Vec::new();
    each_s(&f.body, &mut |s| {
        if let S::Store(a, e) = s
            && matches!(a.k, K::Addr(Base::Local(_), _))
        {
            stores.push(a as *const Ex);
            part(a, e.w, pointer(e), &mut at)
        }
    });
    each_ex(&f.body, &mut |e| {
        if !stores.contains(&(e as *const Ex)) {
            see(e, &mut at)
        }
    });
    let mut to: Vec<Vec<(i32, u8, V)>> = vec![vec![]; f.vars.len()];
    let mut any = false;
    for v in 0..at.len() {
        let a = &at[v];
        let x = f.vars[v].clone();
        if a.out || a.parts.is_empty() || x.agg == 0 && !x.addr_taken {
            continue;
        }
        if f.params.contains(&v) {
            if x.agg == 0 && a.parts.len() == 1 && a.parts[0].0 == 0 && a.parts[0].1 == x.w {
                to[v].push((0, x.w, v));
                any = true
            }
            continue;
        }
        for (o, w, ptr) in &a.parts {
            // Parts that overlap stay in memory.
            if a.parts.iter().filter(|p| p.0 < o + *w as i32 && *o < p.0 + p.1 as i32).count() == 1 {
                let name = if x.agg == 0 || a.parts.len() == 1 { x.name.clone() } else { format!("{}+{o}", x.name) };
                let n = new(&mut f.vars, Var { name, ptr: *ptr, range: if x.agg == 0 { x.range } else { None }, ..var(*w, false) });
                to[v].push((*o, *w, n));
                any = true
            }
        }
    }
    if !any {
        return false;
    }
    let find = |a: &Ex, w: u8| match a.k {
        K::Addr(Base::Local(v), o) => to[v].iter().find(|p| p.0 == o && p.1 == w).map(|p| p.2),
        _ => None,
    };
    fn put(e: &mut Ex, find: &dyn Fn(&Ex, u8) -> Option<V>) {
        if let K::Load(a) = &e.k
            && let Some(v) = find(a, e.w)
        {
            *e = Ex::local(e.w, v);
            return;
        }
        for k in e.kids_mut() {
            put(k, find)
        }
    }
    each_s_mut(&mut f.body, &mut |s| {
        if let S::Store(a, e) = s
            && let Some(v) = find(a, e.w)
        {
            *s = S::Set(v, e.clone())
        }
    });
    each_ex_mut(&mut f.body, &mut |e| put(e, &find));
    for p in &f.params {
        if !to[*p].is_empty() {
            f.vars[*p].addr_taken = false
        }
    }
    true
}
/// A value that is used once, soon after it is set, goes where it is used.
fn forward(b: &mut Vec<S>, vars: &mut [Var], f: &Func) -> bool {
    let mut hit = false;
    let mut i = 0;
    while i < b.len() {
        match &mut b[i] {
            S::If(_, t, e) => {
                hit |= forward(t, vars, f);
                hit |= forward(e, vars, f)
            }
            S::Loop(l) => {
                hit |= forward(&mut l.body, vars, f);
                hit |= forward(&mut l.step, vars, f)
            }
            S::Switch(_, a, o, _) => {
                for (_, b) in a {
                    hit |= forward(b, vars, f)
                }
                hit |= forward(o, vars, f)
            }
            // Both halves of a sum go on into two other variables.
            S::Wide(_, h, l, _) => {
                let (h, l) = (*h, *l);
                if let [S::Wide(op, _, _, a), S::Set(x, Ex { k: K::Local(p), .. }), S::Set(y, Ex { k: K::Local(q), .. }), ..] = &b[i..]
                    && ((*p, *q) == (h, l) || (*p, *q) == (l, h))
                    && matches!(op, W::Add | W::Sub)
                    && !f.params.contains(&h)
                    && [h, l].iter().all(|v| uses(&f.body, *v) == 1 && sets(&f.body, *v) == 1)
                    && x != y
                {
                    let (x, y) = if *p == h { (*x, *y) } else { (*y, *x) };
                    let w = S::Wide(*op, x, y, a.clone());
                    b.splice(i..i + 3, [w]);
                    // Without a type it would count as used once.
                    for v in [x, y] {
                        vars[v].ty = "part".into()
                    }
                    hit = true
                }
            }
            S::Set(v, e) => {
                let (v, e) = (*v, e.clone());
                if !f.params.contains(&v)
                    && sets(&f.body, v) == 1
                    && uses(&f.body, v) == 1
                    && e.w == vars[v].w
                    && let Some(j) = place(b, i, v, &e)
                {
                    let mut to: Vec<To> = (0..vars.len()).map(To::Var).collect();
                    to[v] = To::Ex(e);
                    for x in direct(&mut b[j]) {
                        move_ex(x, &to)
                    }
                    b.remove(i);
                    hit = true;
                    continue;
                }
            }
            _ => (),
        }
        i += 1
    }
    hit
}
/// The statement after `i` that can take the value of `v`.
fn place(b: &mut [S], i: usize, v: V, e: &Ex) -> Option<usize> {
    let (load, call) = (e.has_load(), e.has_call());
    for j in i + 1..b.len() {
        let calls = {
            let mut n = matches!(b[j], S::CallE(..)) as usize;
            direct(&mut b[j]).into_iter().for_each(|e| calls_in(e, &mut |_| n += 1));
            n
        };
        let several = matches!(b[j], S::RetE(..) | S::Wide(..));
        let mut n = 0;
        let mut always = true;
        for x in direct(&mut b[j]) {
            n += count(x, v);
            always &= !maybe(x, v)
        }
        if n == 1 {
            // Calls come first in a statement, so a load would move behind them, except into
            // the arguments of the only one.
            let own = calls == 1 && (matches!(b[j], S::CallE(..)) || direct(&mut b[j]).into_iter().any(|x| in_args(x, v)));
            let io = e.has_io() && direct(&mut b[j]).into_iter().any(|x| x.has_io());
            return ((calls == 0 || own || !load && !call) && (always || !call && !e.has_io()) && !(several && (call || load)) && !io).then_some(j);
        }
        match &b[j] {
            S::Set(x, y) if !y.has_call() && !(y.has_io() && e.has_io()) && !e.uses(*x) && !call => (),
            S::Store(..) | S::Expr(_) if calls == 0 && !load && !call => (),
            _ => return None,
        }
    }
    None
}
fn in_args(e: &Ex, v: V) -> bool {
    matches!(&e.k, K::Call(_, a) if a.iter().any(|a| a.uses(v))) || e.kids().into_iter().any(|k| in_args(k, v))
}
/// Used where it is not always worked out.
fn maybe(e: &Ex, v: V) -> bool {
    match &e.k {
        K::And(a, b) | K::Or(a, b) => maybe(a, v) || b.uses(v),
        _ => e.kids().into_iter().any(|k| maybe(k, v)),
    }
}
/// `if c { t = 1 } else { t = 0 }  match t { ... }`: each side goes on into its own arm.
fn thread(b: &mut Vec<S>, f: &Func) -> bool {
    let mut hit = false;
    let mut i = 0;
    while i < b.len() {
        match &mut b[i] {
            S::If(_, t, e) => hit |= thread(t, f) | thread(e, f),
            S::Loop(l) => hit |= thread(&mut l.body, f),
            S::Switch(_, a, o, _) => {
                for (_, b) in a {
                    hit |= thread(b, f)
                }
                hit |= thread(o, f)
            }
            _ => (),
        }
        // A copy of what both sides have set: they set the copy.
        if let [S::If(_, t, e), S::Set(x, Ex { k: K::Local(v), .. }), ..] = &mut b[i..]
            && f.vars[*x].w == f.vars[*v].w
            && !f.vars[*x].addr_taken
            && !f.vars[*v].addr_taken
            && !f.params.contains(x)
            && (sets(&f.body, *v), uses(&f.body, *v), sets(&f.body, *x)) == (2, 1, 1)
            && [&*t, &*e].iter().all(|b| b.iter().any(|s| matches!(s, S::Set(y, _) if y == v)))
        {
            for s in t.iter_mut().chain(e.iter_mut()) {
                if let S::Set(y, _) = s
                    && *y == *v
                {
                    *y = *x
                }
            }
            b.remove(i + 1);
            hit = true;
            continue;
        }
        if i + 1 < b.len()
            && matches!(b[i], S::If(..) | S::Switch(..))
            && let Some(v) = asks(&b[i + 1])
        {
            let before = b[..i].iter().rev().find_map(|s| match s {
                S::Set(x, e) if *x == v => Some(Some(e.clone())),
                s if sets(std::slice::from_ref(s), v) != 0 => Some(None),
                _ => None,
            }).flatten();
            let mut n = Vec::new();
            if arms(&b[i..=i], v, &before, &b[i + 1], None, &mut n).is_some() && n.iter().enumerate().all(|(k, a)| nodes(pick(&b[i + 1], *a)) <= 6 || !n[..k].contains(a)) {
                let next = b.remove(i + 1);
                let mut one = vec![b.remove(i)];
                let mut n = n.into_iter();
                put_arms(&mut one, &next, &mut n);
                // Where nobody reads it, it need not be set.
                if uses(&one, v) + 1 == uses(&f.body, v)
                    && !f.vars[v].addr_taken
                    && !hidden(&f.body, v)
                    && let Some(S::If(_, t, e)) = one.first_mut()
                {
                    for b in [t, e] {
                        if uses(b, v) == 0 {
                            drop_sets(b, &|x| x == v)
                        }
                    }
                }
                b.splice(i..i, one);
                hit = true;
                continue;
            }
        }
        i += 1
    }
    hit
}
/// The variable that alone decides where a statement goes.
fn asks(s: &S) -> Option<V> {
    let (S::If(c, ..) | S::Switch(c, ..)) = s else { return None };
    if c.has_load() || c.has_call() {
        return None;
    }
    let mut v = None;
    let mut other = false;
    c.any(&mut |e| {
        if let K::Local(x) = e.k {
            other |= v.is_some_and(|v| v != x);
            v = Some(x)
        }
        false
    });
    v.filter(|_| !other)
}
/// Which way `next` goes at each end of the list, in order; None where one is not known.
fn arms(b: &[S], v: V, before: &Option<Ex>, next: &S, some: Option<V>, out: &mut Vec<usize>) -> Option<()> {
    if ends(b) {
        return Some(());
    }
    if let Some(s @ (S::If(..) | S::Switch(..))) = b.last()
        && sets(std::slice::from_ref(s), v) != 0
    {
        let old = value_at(&b[..b.len() - 1], v, before);
        match s {
            S::If(c, t, e) => {
                // What was compared with 0 is not 0 on one of the sides.
                let (x, y) = match &c.k {
                    K::Cmp(r @ (Rel::Eq | Rel::Ne), a, z) if z.as_int() == Some(0) && let K::Local(n) = a.k => if *r == Rel::Ne { (Some(n), None) } else { (None, Some(n)) },
                    _ => (None, None),
                };
                arms(t, v, &old, next, x, out)?;
                arms(e, v, &old, next, y, out)?
            }
            S::Switch(_, a, o, all) => {
                for (_, b) in a {
                    arms(b, v, &old, next, None, out)?
                }
                if !*all {
                    arms(o, v, &old, next, None, out)?
                }
            }
            _ => unreachable!(),
        }
        return Some(());
    }
    let e = value_at(b, v, before)?;
    let (S::If(c, ..) | S::Switch(c, ..)) = next else { unreachable!() };
    let mut c = c.clone();
    fn put(c: &mut Ex, v: V, e: &Ex) {
        if c.k == K::Local(v) {
            *c = e.clone();
            return;
        }
        c.kids_mut().into_iter().for_each(|k| put(k, v, e))
    }
    put(&mut c, v, &e);
    let k = match (&c.k, opt::simplify(c.clone()).as_int()) {
        (_, Some(k)) => k,
        (K::Cmp(r @ (Rel::Eq | Rel::Ne), a, z), None) if z.as_int() == Some(0) && *a.as_ref() == e && not_0(b, v, &e, some) => (*r == Rel::Ne) as i32,
        _ => return None,
    };
    out.push(match next {
        S::If(..) => (k == 0) as usize,
        S::Switch(_, a, ..) => a.iter().position(|a| a.0.contains(&k)).unwrap_or(a.len()),
        _ => unreachable!(),
    });
    Some(())
}
/// Whether something reads it that `uses` does not see: a shift, or a loop that counts by it.
fn hidden(b: &[S], v: V) -> bool {
    let mut r = false;
    each_s(b, &mut |s| match s {
        S::Wide(_, x, y, _) => r |= *x == v || *y == v,
        S::Loop(l) => r |= l.count.is_some_and(|c| c.0 == v),
        _ => (),
    });
    r
}
/// Whether what the list puts into `v`, `e`, is an address or what was in `some` before it.
fn not_0(b: &[S], v: V, e: &Ex, some: Option<V>) -> bool {
    let (K::Local(u), Some(n)) = (&e.k, some) else { return matches!(e.k, K::Addr(..)) };
    // Whether u has that value, and whether n still has it.
    let (mut same, mut old) = (*u == n, true);
    for s in b {
        match s {
            S::Set(x, _) if *x == v => return same && sets(b, v) == 1,
            S::Set(x, y) if x == u => {
                same = old && y.k == K::Local(n);
                old &= *u != n
            }
            _ => {
                let s = std::slice::from_ref(s);
                old &= sets(s, n) == 0;
                same &= sets(s, *u) == 0
            }
        }
    }
    false
}
fn value_at(b: &[S], v: V, before: &Option<Ex>) -> Option<Ex> {
    for s in b.iter().rev() {
        match s {
            S::Set(x, e) if *x == v => return Some(e.clone()),
            s if sets(std::slice::from_ref(s), v) != 0 => return None,
            _ => (),
        }
    }
    before.clone()
}
fn pick(next: &S, n: usize) -> &[S] {
    match next {
        S::If(_, t, e) => if n == 0 { t } else { e },
        S::Switch(_, a, o, _) => a.get(n).map_or(o, |a| &a.1),
        _ => unreachable!(),
    }
}
fn put_arms(b: &mut Vec<S>, next: &S, n: &mut dyn Iterator<Item = usize>) {
    if ends(b) {
        return;
    }
    let v = asks(next).unwrap();
    if let Some(s @ (S::If(..) | S::Switch(..))) = b.last_mut()
        && sets(std::slice::from_ref(s), v) != 0
    {
        match s {
            S::If(_, t, e) => {
                put_arms(t, next, n);
                put_arms(e, next, n)
            }
            S::Switch(_, a, o, all) => {
                for (_, b) in a {
                    put_arms(b, next, n)
                }
                if !*all {
                    put_arms(o, next, n)
                }
            }
            _ => unreachable!(),
        }
        return;
    }
    b.extend_from_slice(pick(next, n.next().unwrap()))
}
/// A loop that starts with `if on { ... }` and `on = true`, where `on` is false before it: that is
/// what is done after each turn. An iterator that goes on when it is asked again is made so.
fn begun(b: &[S], i: usize, f: &Func) -> Option<Loop> {
    let S::Loop(l) = &b[i] else { return None };
    let (None, None, [S::If(c, then, other), S::Set(v, on), ..]) = (&l.top, &l.bot, &l.body[..]) else { return None };
    let asks = match &c.k {
        K::Cmp(Rel::Ne, x, n) if n.as_int() == Some(0) => &x.k,
        k => k,
    };
    let plain = !f.vars[*v].addr_taken && f.vars[*v].agg == 0 && !f.params.contains(v);
    if *asks != K::Local(*v) || !other.is_empty() || on.as_int().is_none_or(|n| n == 0) || !plain || sets(&f.body, *v) != 2 || uses(&f.body, *v) != 1 || breaks(then) || goes_on(then) {
        return None;
    }
    let first = b[..i].iter().rev().find_map(|s| match s {
        S::Set(x, e) if x == v => Some(e.as_int()),
        S::Loop(_) | S::If(..) | S::Switch(..) if sets(std::slice::from_ref(s), *v) != 0 => Some(None),
        _ => None,
    })?;
    if first != Some(0) {
        return None;
    }
    let mut l = l.clone();
    l.step.extend(then.iter().cloned());
    l.body.drain(..2);
    Some(l)
}
/// A continue of this loop itself, not of one inside.
fn goes_on(b: &[S]) -> bool {
    b.iter().any(|s| match s {
        S::Continue => true,
        S::If(_, t, e) => goes_on(t) || goes_on(e),
        S::Switch(_, a, o, _) => a.iter().any(|a| goes_on(&a.1)) || goes_on(o),
        _ => false,
    })
}
/// A turn that ends early when v is 0 need not ask again behind it.
fn asked(l: &mut Loop, f: &Func) -> bool {
    let zero = |e: &Ex, r: Rel| match &e.k {
        K::Cmp(q, x, n) if *q == r && n.as_int() == Some(0) => if let K::Local(v) = x.k { Some(v) } else { None },
        _ => None,
    };
    let (Some(S::If(c, a, b)), Some(S::If(d, then, other))) = (l.body.first(), l.step.first()) else { return false };
    let (v, b) = match (zero(c, Rel::Eq), zero(c, Rel::Ne)) {
        (Some(v), _) => (v, a),
        (_, Some(v)) => (v, b),
        _ => return false,
    };
    if zero(d, Rel::Ne) != Some(v) || !matches!(b[..], [S::Break, ..]) || !other.is_empty() || f.vars[v].addr_taken || sets(&l.body, v) != 0 {
        return false;
    }
    let then = then.clone();
    l.step.splice(..1, then);
    true
}
/// v is read nowhere in b where u has changed since. `kept`: it has not, so far; `left`: how
/// often v is read behind this.
fn stays(b: &[S], v: V, u: V, kept: &mut bool, left: &mut usize) -> bool {
    for s in b {
        if *left == 0 {
            return true;
        }
        let one = std::slice::from_ref(s);
        let changes = sets(one, u) != 0;
        let lists: Vec<&[S]> = match s {
            S::If(_, t, e) if changes && *kept => vec![t, e],
            S::Switch(_, a, o, _) if changes && *kept => a.iter().map(|a| &a.1[..]).chain([&o[..]]).collect(),
            _ => vec![],
        };
        if lists.is_empty() {
            let n = uses(one, v);
            if n != 0 && (!*kept || changes && matches!(s, S::Loop(_))) {
                return false;
            }
            *left -= n;
            *kept &= !changes;
            continue;
        }
        // What it asks comes first, then one of the lists.
        *left -= uses(one, v) - lists.iter().map(|b| uses(b, v)).sum::<usize>();
        let mut all = true;
        for b in lists {
            *kept = true;
            if !stays(b, v, u, kept, left) {
                return false;
            }
            all &= *kept
        }
        *kept = all
    }
    true
}
/// The first `v = u` where v is only another name.
fn name(b: &mut Vec<S>, f: &Func) -> Option<(V, V)> {
    for i in 0..b.len() {
        if let S::Set(v, Ex { k: K::Local(u), w }) = &b[i] {
            let (v, u) = (*v, *u);
            let plain = |v: V| !f.vars[v].addr_taken && f.vars[v].agg == 0 && f.vars[v].w == *w;
            let mut left = uses(&f.body, v);
            if v != u && plain(v) && plain(u) && !f.params.contains(&v) && sets(&f.body, v) == 1 && f.vars[v].range.is_none() && stays(&b[i + 1..], v, u, &mut true, &mut left) && left == 0 {
                b.remove(i);
                return Some((v, u));
            }
        }
        let r = match &mut b[i] {
            S::If(_, t, e) => name(t, f).or_else(|| name(e, f)),
            S::Loop(l) => name(&mut l.body, f).or_else(|| name(&mut l.step, f)),
            S::Switch(_, a, o, _) => a.iter_mut().find_map(|a| name(&mut a.1, f)).or_else(|| name(o, f)),
            _ => None,
        };
        if r.is_some() {
            return r;
        }
    }
    None
}
/// `t = a`, `if t { ...; t = b }`, `if t { ... }`, where t is needed for nothing else: what
/// `a && let ...` becomes. One inside the other they need no t.
fn nested(b: &mut Vec<S>, i: usize, f: &Func) -> bool {
    let S::Set(t, a) = &b[i] else { return false };
    let t = *t;
    let on = |c: &Ex| match &c.k {
        K::Cmp(Rel::Ne, x, n) => x.k == K::Local(t) && n.as_int() == Some(0),
        k => *k == K::Local(t),
    };
    let n = b[i + 1..].iter().take_while(|s| matches!(s, S::If(c, _, o) if on(c) && o.is_empty())).count();
    if n < 2 || f.vars[t].addr_taken || f.params.contains(&t) || uses(&f.body, t) != n || sets(&f.body, t) != n {
        return false;
    }
    let mut asks = vec![a.clone()];
    let mut then = Vec::new();
    for (k, s) in b[i + 1..=i + n].iter().enumerate() {
        let S::If(_, l, _) = s else { return false };
        let mut l = l.clone();
        if k + 1 < n {
            let Some(S::Set(v, e)) = l.pop() else { return false };
            if v != t {
                return false;
            }
            asks.push(e)
        }
        then.push(l)
    }
    let mut inner = Vec::new();
    while let (Some(c), Some(mut l)) = (asks.pop(), then.pop()) {
        l.append(&mut inner);
        inner.push(S::If(c, l, vec![]))
    }
    b.splice(i..=i + n, inner);
    true
}
fn turns(f: &mut Func) -> bool {
    fn go(b: &mut Vec<S>, f: &Func) -> bool {
        let mut hit = false;
        let mut i = 0;
        while i < b.len() {
            hit |= nested(b, i, f);
            if let Some(l) = begun(b, i, f) {
                b[i] = S::Loop(l);
                hit = true
            }
            match &mut b[i] {
                S::If(_, t, e) => hit |= go(t, f) | go(e, f),
                S::Loop(l) => hit |= asked(l, f) | go(&mut l.body, f) | go(&mut l.step, f),
                S::Switch(_, a, o, _) => hit |= a.iter_mut().fold(false, |h, a| go(&mut a.1, f) | h) | go(o, f),
                _ => (),
            }
            i += 1
        }
        hit
    }
    let whole = f.clone();
    go(&mut f.body, &whole) | names(f)
}
/// Variables that are only another name for one.
pub fn names(f: &mut Func) -> bool {
    let mut hit = false;
    loop {
        let whole = f.clone();
        let Some((v, u)) = name(&mut f.body, &whole) else { return hit };
        let mut map: Vec<To> = (0..f.vars.len()).map(To::Var).collect();
        map[v] = To::Var(u);
        each_ex_mut(&mut f.body, &mut |e| move_ex(e, &map));
        hit = true
    }
}
/// Loops whose ends became constants.
fn counted(b: &mut Vec<S>, vars: &mut [Var], all: &Func) -> bool {
    let mut hit = false;
    let mut i = 0;
    while i < b.len() {
        match &mut b[i] {
            S::If(_, t, e) => {
                hit |= counted(t, vars, all);
                hit |= counted(e, vars, all)
            }
            S::Switch(_, a, o, _) => {
                for (_, b) in a {
                    hit |= counted(b, vars, all)
                }
                hit |= counted(o, vars, all)
            }
            S::Loop(l) => {
                hit |= counted(&mut l.body, vars, all);
                hit |= counted(&mut l.step, vars, all);
                // In the loop that counts by it, the ends of a variable are known.
                if let Some((v, _)) = l.count
                    && let Some((lo, hi)) = vars[v].range
                    && lo >= 0
                {
                    each_ex_mut(&mut l.body, &mut |e| hit |= below(e, v, hi))
                }
            }
            _ => (),
        }
        let known = |b: &[S]| -> Option<(V, i32, i32, u8)> {
            let S::Loop(l) = &b[i] else { return None };
            let K::Cmp(r @ (Rel::LtU | Rel::LtS), x, n) = &l.top.as_ref()?.k else { return None };
            let (K::Local(v), Some(n), None, [S::Set(s, st)]) = (&x.k, n.as_int(), &l.bot, &l.step[..]) else { return None };
            if s != v || *st != Ex::bin(Op::Add, (**x).clone(), Ex::int(x.w, 1)) || sets(&l.body, *v) != 0 || vars[*v].addr_taken {
                return None;
            }
            let from = b[..i].iter().rev().map_while(|s| match s {
                S::Set(x, e) if x == v => Some(e.as_int().or(Some(i32::MIN))),
                S::Set(..) | S::Store(..) | S::Expr(_) => Some(None),
                _ => None,
            }).flatten().next().filter(|x| *x != i32::MIN)?;
            let ext = |k| if *r == Rel::LtS { sx(k, x.w) } else { k };
            Some((*v, ext(from), ext(n), x.w))
        };
        if let Some((v, a, z, w)) = known(b)
            && let S::Loop(l) = &mut b[i]
        {
            hit = true;
            l.top = None;
            if a >= z {
                b.remove(i);
                continue;
            }
            l.bot = Some(Ex::cmp(Rel::Ne, Ex::local(w, v), Ex::int(w, z)));
            if l.guess == 0.0 {
                l.guess = l.trips
            }
            l.trips = (z - a) as f32;
            l.count = Some((v, z - a));
            vars[v].range = (sets(&all.body, v) == 2 && !all.params.contains(&v)).then_some((a, z - 1))
        }
        i += 1
    }
    hit
}
/// i < n, or its contrary, where no i of the loop comes to n.
fn below(e: &mut Ex, v: V, hi: i32) -> bool {
    if let K::Cmp(r @ (Rel::LtU | Rel::GeU), a, n) = &e.k
        && a.k == K::Local(v)
        && n.as_int().is_some_and(|n| hi < n)
    {
        *e = Ex::int(1, (*r == Rel::LtU) as i32);
        return true;
    }
    e.kids_mut().into_iter().fold(false, |hit, k| below(k, v, hi) | hit)
}
// ---- what to put where ----
/// Goes over all loops.
fn each_loop(b: &mut [S], f: &mut dyn FnMut(&mut Loop)) {
    for s in b {
        match s {
            S::If(_, t, e) => {
                each_loop(t, f);
                each_loop(e, f)
            }
            S::Switch(_, a, o, _) => {
                a.iter_mut().for_each(|a| each_loop(&mut a.1, f));
                each_loop(o, f)
            }
            S::Loop(l) => {
                f(l);
                each_loop(&mut l.body, f)
            }
            _ => (),
        }
    }
}
/// Hardly more than a name for something.
const SMALL: usize = 8;
/// Worth a try, and where a caller is large enough.
const LIMIT: usize = 120;
const FULL: usize = 1500;
/// Functions that a function calls or hands on.
fn refs(p: &Program, n: usize) -> Vec<usize> {
    let mut to = Vec::new();
    let mut add = |f: usize| if f < p.funcs.len() && !to.contains(&f) { to.push(f) };
    each_call(&p.funcs[n].body, &mut add);
    each_ex(&p.funcs[n].body, &mut |e| {
        e.any(&mut |e| {
            if let K::Addr(Base::Func(f), _) = e.k {
                add(f)
            }
            false
        });
    });
    to
}
/// Which functions can come back to themselves (those are left alone), and an order in
/// which the used ones come first.
fn cyclic(refs: &[Vec<usize>]) -> (Vec<bool>, Vec<usize>) {
    fn go(refs: &[Vec<usize>], n: usize, seen: &mut [bool], order: &mut Vec<usize>) {
        if !std::mem::replace(&mut seen[n], true) {
            refs[n].iter().for_each(|f| go(refs, *f, seen, order));
            order.push(n)
        }
    }
    let k = refs.len();
    let (mut seen, mut order) = (vec![false; k], vec![]);
    (0..k).for_each(|n| go(refs, n, &mut seen, &mut order));
    let bad = (0..k).map(|n| {
        let mut seen = vec![false; k];
        refs[n].iter().for_each(|f| go(refs, *f, &mut seen, &mut vec![]));
        seen[n]
    }).collect();
    (bad, order)
}
/// Functions that nothing but `g` uses.
fn only(p: &Program, on: &[bool], roots: &[String], g: usize, f: usize) -> bool {
    !roots.contains(&p.funcs[f].name)
        && !p.globals.iter().flat_map(|g| g.init.iter().flatten()).any(|d| matches!(d, Datum::Func(x) if *x == f))
        && (0..on.len()).all(|k| k == g || k == f || !on[k] || !refs(p, k).contains(&f))
}
pub fn program(p: &Program, on: &[bool], roots: &[String], o: &Options) -> Program {
    let mut p = p.clone();
    // A closure that uses nothing from outside is an ordinary function.
    for f in p.funcs.iter_mut().filter(|f| f.env) {
        if !mentions(&f.body, *f.params.last().unwrap()) {
            f.params.pop();
            f.env = false
        }
    }
    let (bad, order) = cyclic(&(0..p.funcs.len()).map(|n| refs(&p, n)).collect::<Vec<_>>());
    let abis = codegen::abis(&p);
    let quick = Options { trial: true, effort: 3_000, ..o.clone() };
    // Cycles and bytes of each finished function, the cycles with what it calls.
    let mut cyc = vec![(0.0f32, 0.0f32); p.funcs.len()];
    // What is used only here and disappears with the calls.
    let mut on = on.to_vec();
    for g in order {
        if !on[g] {
            continue;
        }
        if let Some(t) = &p.funcs[g].text {
            // A guess: an instruction a line.
            let n = t.lines().count() as f32;
            cyc[g] = (n * 5.0, n * 2.0);
            continue;
        }
        let mut now = codegen::measure(&p, &abis, g, &quick, &cyc);
        let mut h = p.funcs[g].clone();
        clean(&p, &mut h);
        let old = std::mem::replace(&mut p.funcs[g], h);
        // From here on these numbers are the known ones.
        let known = |b: &mut Vec<S>| each_loop(b, &mut |l| l.guess = 0.0);
        let then = codegen::measure(&p, &abis, g, &quick, &cyc);
        let env = |f: &Func| {
            let mut r = false;
            each_call(&f.body, &mut |n| r |= n < p.funcs.len() && p.funcs[n].env);
            r
        };
        if !env(&p.funcs[g]) && (o.inline == Inline::All || then.0 + then.1 * o.size < now.0 + now.1 * o.size) {
            now = then
        } else {
            p.funcs[g] = old
        }
        known(&mut p.funcs[g].body);
        let mut tried = Vec::new();
        loop {
            // The first call that has not been tried.
            let mut next = None;
            each_call(&p.funcs[g].body, &mut |f| {
                if next.is_none() && f < p.funcs.len() && f != g && !bad[f] && p.funcs[f].text.is_none() && !tried.contains(&f) {
                    next = Some(f)
                }
            });
            let Some(f) = next.filter(|_| nodes(&p.funcs[g].body) < FULL) else { break };
            tried.push(f);
            if o.inline == Inline::Small && nodes(&p.funcs[f].body) > SMALL {
                continue;
            }
            if nodes(&p.funcs[f].body) > LIMIT && !only(&p, &on, roots, g, f) {
                continue;
            }
            let Some(h) = into(&p, &p.funcs[g], f) else { continue };
            let before = refs(&p, g);
            let mut old = std::mem::replace(&mut p.funcs[g], h);
            // Functions that were handed on may now be called here; with them it may pay.
            let mut more: Vec<usize> = Vec::new();
            each_call(&p.funcs[g].body, &mut |k| if k < p.funcs.len() && before.contains(&k) && !bad[k] && p.funcs[k].text.is_none() && !more.contains(&k) { more.push(k) });
            each_call(&old.body, &mut |k| more.retain(|x| *x != k));
            loop {
                let after = refs(&p, g);
                let gone: Vec<usize> = before.iter().copied().filter(|k| !after.contains(k) && only(&p, &on, roots, g, *k)).collect();
                // A loop may be known to go around more often than was thought. That makes nothing
                // slower: both sides are counted with the old number.
                let real = p.funcs[g].clone();
                let mut news = false;
                each_loop(&mut p.funcs[g].body, &mut |l| {
                    if l.guess != 0.0 {
                        l.trips = l.guess;
                        news = true
                    }
                });
                let then = codegen::measure(&p, &abis, g, &quick, &cyc);
                p.funcs[g] = real;
                let saved: f32 = gone.iter().map(|k| cyc[*k].1).sum();
                if o.inline == Inline::All || then.0 + (then.1 - saved) * o.size < now.0 + now.1 * o.size {
                    known(&mut p.funcs[g].body);
                    now = if news { codegen::measure(&p, &abis, g, &quick, &cyc) } else { then };
                    gone.iter().for_each(|k| on[*k] = false);
                    old = p.funcs[g].clone()
                }
                let Some(k) = more.pop() else { break };
                if let Some(h) = into(&p, &p.funcs[g], k) {
                    p.funcs[g] = h
                }
            }
            p.funcs[g] = old
        }
        cyc[g] = now
    }
    p
}
