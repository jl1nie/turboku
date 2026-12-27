//! Tree rewriting: constants, narrowing to bytes, and loop variables turned into pointers.
use crate::ir::*;

fn bx(e: Ex) -> Box<Ex> {
    Box::new(e)
}
pub fn lo(e: Ex) -> Ex {
    if e.w == 1 {
        return e;
    }
    let k = match e.k {
        K::Int(v) => return Ex::int(1, v),
        K::Zext(a) | K::Sext(a) => return *a,
        K::Load(a) if !a.is_io() => return Ex::load(1, add_const(*a, 1)),
        K::Bin(op @ (Op::Add | Op::Sub | Op::Mul | Op::And | Op::Or | Op::Xor), a, b) => K::Bin(op, bx(lo(*a)), bx(lo(*b))),
        K::Bin(Op::Shl, a, b) if b.as_int().is_some() => {
            if b.as_int().unwrap() >= 8 {
                return Ex::int(1, 0);
            }
            K::Bin(Op::Shl, bx(lo(*a)), b)
        }
        K::Neg(a) => K::Neg(bx(lo(*a))),
        K::Com(a) => K::Com(bx(lo(*a))),
        k => K::Lo(bx(Ex::new(2, k))),
    };
    simp(Ex::new(1, k))
}
pub fn hi(e: Ex) -> Ex {
    let k = match e.k {
        K::Int(v) => return Ex::int(1, v >> 8),
        K::Zext(_) => return Ex::int(1, 0),
        K::Load(a) if !a.is_io() => return Ex::load(1, *a),
        K::Bin(op @ (Op::And | Op::Or | Op::Xor), a, b) => K::Bin(op, bx(hi(*a)), bx(hi(*b))),
        k => K::Hi(bx(Ex::new(2, k))),
    };
    simp(Ex::new(1, k))
}
pub fn zext(e: Ex) -> Ex {
    match e.k {
        K::Int(v) => Ex::int(2, v),
        _ => Ex::new(2, K::Zext(bx(e))),
    }
}
pub fn add_const(a: Ex, c: i32) -> Ex {
    if c & 0xffff == 0 {
        return a;
    }
    match a.k {
        K::Int(v) => Ex::int(2, v + c),
        K::Addr(b, o) => Ex::new(2, K::Addr(b, o + c)),
        K::Bin(Op::Add, x, y) if y.as_int().is_some() => {
            let k = mask(y.as_int().unwrap() + c, 2);
            if k == 0 { *x } else { Ex::bin(Op::Add, *x, Ex::int(2, k)) }
        }
        _ => Ex::bin(Op::Add, a, Ex::int(2, c)),
    }
}
/// Simplify bottom-up. Keeps `Elem` symbolic; `finish` lowers it.
pub fn simplify(mut e: Ex) -> Ex {
    for k in e.kids_mut() {
        let x = std::mem::replace(k, Ex::int(1, 0));
        *k = simplify(x)
    }
    simp(e)
}
fn simp(e: Ex) -> Ex {
    let w = e.w;
    match e.k {
        K::Bin(op, a, b) => simp_bin(w, op, *a, *b),
        K::Neg(a) => match a.k {
            K::Int(v) => Ex::int(w, -v),
            K::Neg(x) => *x,
            k => Ex::new(w, K::Neg(bx(Ex::new(w, k)))),
        },
        K::Com(a) => match a.k {
            K::Int(v) => Ex::int(w, !v),
            k => Ex::new(w, K::Com(bx(Ex::new(w, k)))),
        },
        K::Zext(a) => zext(*a),
        K::Sext(a) => match a.k {
            K::Int(v) => Ex::int(2, sx(v, 1)),
            k => Ex::new(2, K::Sext(bx(Ex::new(1, k)))),
        },
        K::Lo(a) => match a.k {
            K::Local(_) | K::Call(..) | K::Addr(..) => Ex::new(1, K::Lo(a)),
            K::Load(ref p) if p.is_io() => Ex::new(1, K::Lo(a)),
            K::Bin(Op::ShrU | Op::ShrS, x, s) if s.as_int() == Some(8) => hi(*x),
            K::Bin(Op::ShrU, x, s) if s.as_int().is_some_and(|s| s > 8) => {
                let c = s.as_int().unwrap() - 8;
                simp_bin(1, Op::ShrU, hi(*x), Ex::int(1, c))
            }
            K::Int(_) | K::Zext(_) | K::Sext(_) | K::Load(_) | K::Neg(_) | K::Com(_) => lo(*a),
            K::Bin(Op::Add | Op::Sub | Op::Mul | Op::And | Op::Or | Op::Xor, ..) => lo(*a),
            K::Bin(Op::Shl, _, ref s) if s.as_int().is_some() => lo(*a),
            _ => Ex::new(1, K::Lo(a)),
        },
        K::Hi(a) => match a.k {
            K::Int(_) | K::Zext(_) | K::Bin(Op::And | Op::Or | Op::Xor, ..) => hi(*a),
            K::Load(ref p) if !p.is_io() => hi(*a),
            _ => Ex::new(1, K::Hi(a)),
        },
        K::Elem { base, idx, signed, scale, len } => {
            if let K::Int(v) = idx.k {
                let v = if signed { sx(v, idx.w) } else { v };
                return add_const(*base, v * scale);
            }
            Ex::new(2, K::Elem { base, idx, signed, scale, len })
        }
        K::Cmp(r, a, b) => simp_cmp(r, *a, *b),
        K::Not(a) => match a.k {
            K::Cmp(r, x, y) => simp_cmp(r.not(), *x, *y),
            K::Not(x) => *x,
            K::And(x, y) => Ex::new(1, K::Or(bx(simp(Ex::new(1, K::Not(x)))), bx(simp(Ex::new(1, K::Not(y)))))),
            K::Or(x, y) => Ex::new(1, K::And(bx(simp(Ex::new(1, K::Not(x)))), bx(simp(Ex::new(1, K::Not(y)))))),
            K::Int(v) => Ex::int(1, (v == 0) as i32),
            k => Ex::new(1, K::Not(bx(Ex::new(1, k)))),
        },
        K::And(a, b) => match (a.as_int(), b.as_int()) {
            (Some(0), _) => *a,
            (Some(_), _) => *b,
            (_, Some(v)) if v != 0 => *a,
            _ => Ex::new(1, K::And(a, b)),
        },
        K::Or(a, b) => match (a.as_int(), b.as_int()) {
            (Some(0), _) => *b,
            (Some(_), _) => *a,
            (_, Some(0)) => *a,
            _ => Ex::new(1, K::Or(a, b)),
        },
        k => Ex::new(w, k),
    }
}
fn simp_bin(w: u8, op: Op, a: Ex, b: Ex) -> Ex {
    let (ca, cb) = (a.as_int(), b.as_int());
    if let (Some(x), Some(y)) = (ca, cb) {
        let (sa, sb) = (sx(x, w), sx(y, w));
        let v = match op {
            Op::Add => x + y,
            Op::Sub => x - y,
            Op::Mul => (x as i64 * y as i64) as i32,
            Op::DivU if y != 0 => x / y,
            Op::RemU if y != 0 => x % y,
            Op::DivS if y != 0 => sa / sb,
            Op::RemS if y != 0 => sa % sb,
            Op::And => x & y,
            Op::Or => x | y,
            Op::Xor => x ^ y,
            Op::Shl => if y > 15 { 0 } else { x << y },
            Op::ShrU => if y > 15 { 0 } else { x >> y },
            Op::ShrS => sa >> y.min(15),
            _ => return Ex::new(w, K::Bin(op, bx(a), bx(b))),
        };
        return Ex::int(w, v);
    }
    if ca.is_some() && op.commutes() {
        return simp_bin(w, op, b, a);
    }
    let all = mask(-1, w);
    if let Some(c) = cb {
        let bits = w as i32 * 8;
        match op {
            Op::Sub => return simp_bin(w, Op::Add, a, Ex::int(w, -c)),
            Op::Add | Op::Or | Op::Xor | Op::Shl | Op::ShrU | Op::ShrS if c == 0 => return a,
            Op::And if c == all => return a,
            Op::And | Op::Mul if c == 0 && a.idle() => return Ex::int(w, 0),
            Op::Mul | Op::DivU | Op::DivS if c == 1 => return a,
            Op::Mul if c & (c - 1) == 0 && c > 0 => return simp_bin(w, Op::Shl, a, Ex::int(1, c.trailing_zeros() as i32)),
            Op::DivU if c & (c - 1) == 0 && c > 0 => return simp_bin(w, Op::ShrU, a, Ex::int(1, c.trailing_zeros() as i32)),
            Op::RemU if c & (c - 1) == 0 && c > 0 => return simp_bin(w, Op::And, a, Ex::int(w, c - 1)),
            Op::Shl | Op::ShrU if c >= bits && !a.has_call() => return Ex::int(w, 0),
            _ => (),
        }
        // Merge with an inner constant.
        if let K::Bin(o2, x, y) = &a.k
            && let Some(c2) = y.as_int()
        {
            match (op, o2) {
                (Op::Add, Op::Add) => return simp_bin(w, Op::Add, (**x).clone(), Ex::int(w, c + c2)),
                (Op::And, Op::And) => return simp_bin(w, Op::And, (**x).clone(), Ex::int(w, c & c2)),
                (Op::Or, Op::Or) => return simp_bin(w, Op::Or, (**x).clone(), Ex::int(w, c | c2)),
                (Op::Xor, Op::Xor) => return simp_bin(w, Op::Xor, (**x).clone(), Ex::int(w, c ^ c2)),
                (Op::Shl, Op::Shl) | (Op::ShrU, Op::ShrU) => {
                    return simp_bin(w, op, (**x).clone(), Ex::int(1, c + c2));
                }
                _ => (),
            }
        }
        if op == Op::Add
            && let K::Addr(..) = a.k
        {
            return add_const(a, c);
        }
        if w == 2 {
            match op {
                Op::ShrU if c >= 8 => return zext(simp_bin(1, Op::ShrU, hi(a), Ex::int(1, c - 8))),
                Op::And if c < 256 => return zext(simp_bin(1, Op::And, lo(a), Ex::int(1, c))),
                _ => (),
            }
            if let K::Zext(x) = &a.k {
                let x = (**x).clone();
                match op {
                    Op::ShrU => return zext(simp_bin(1, Op::ShrU, x, Ex::int(1, c))),
                    Op::Or | Op::Xor if c < 256 => return zext(simp_bin(1, op, x, Ex::int(1, c))),
                    Op::DivU | Op::RemU if c < 256 => return zext(simp_bin(1, op, x, Ex::int(1, c))),
                    _ => (),
                }
            }
        }
    }
    if w == 2 {
        match (op, &a.k, &b.k) {
            (Op::And, K::Zext(x), _) => return zext(simp_bin(1, op, (**x).clone(), lo(b))),
            (Op::And, _, K::Zext(y)) => return zext(simp_bin(1, op, lo(a), (**y).clone())),
            (Op::Or | Op::Xor | Op::DivU | Op::RemU, K::Zext(x), K::Zext(y)) => {
                return zext(simp_bin(1, op, (**x).clone(), (**y).clone()));
            }
            _ => (),
        }
    }
    // x - (-y), x + (-y)
    if let K::Neg(y) = &b.k {
        match op {
            Op::Add => return simp_bin(w, Op::Sub, a, (**y).clone()),
            Op::Sub => return simp_bin(w, Op::Add, a, (**y).clone()),
            _ => (),
        }
    }
    Ex::new(w, K::Bin(op, bx(a), bx(b)))
}
fn simp_cmp(r: Rel, a: Ex, b: Ex) -> Ex {
    use Rel::*;
    let w = a.w;
    let mk = |r, a, b| Ex::cmp(r, a, b);
    if let (Some(x), Some(y)) = (a.as_int(), b.as_int()) {
        return Ex::int(1, r.holds(x, y, w) as i32);
    }
    if a.as_int().is_some() {
        return simp_cmp(r.swap(), b, a);
    }
    if w == 2 {
        match (&a.k, &b.k) {
            (K::Zext(x), K::Zext(y)) => return simp_cmp(r.unsigned(), (**x).clone(), (**y).clone()),
            (K::Sext(x), K::Sext(y)) => return simp_cmp(r, (**x).clone(), (**y).clone()),
            (K::Zext(x), K::Int(c)) => {
                let (c, sg) = (*c, matches!(r, LtS | LeS | GtS | GeS));
                let sc = if sg { sx(c, 2) } else { c };
                if (0..256).contains(&sc) {
                    return simp_cmp(r.unsigned(), (**x).clone(), Ex::int(1, c));
                }
                if x.idle() {
                    // Any value from 0 to 255 answers the same.
                    return Ex::int(1, match r { Eq => 0, Ne => 1, LtU | LeU | LtS | LeS => (sc > 0) as i32, _ => (sc < 0) as i32 });
                }
            }
            (K::Sext(x), K::Int(c)) => {
                let sc = sx(*c, 2);
                if (-128..128).contains(&sc) && !matches!(r, LtU | LeU | GtU | GeU) {
                    return simp_cmp(r, (**x).clone(), Ex::int(1, sc));
                }
            }
            _ => (),
        }
    }
    if let Some(c) = b.as_int() {
        let (max, smin) = (mask(-1, w), if w == 1 { -128 } else { -32768 });
        let sc = sx(c, w);
        let (r2, c2) = match r {
            GtU if c == 0 => (Ne, 0),
            LeU if c == 0 => (Eq, 0),
            LtU if c == 1 => (Eq, 0),
            GeU if c == 1 => (Ne, 0),
            LtU if c == 0 && a.idle() => return Ex::int(1, 0),
            GeU if c == 0 && a.idle() => return Ex::int(1, 1),
            GtU if c == max && a.idle() => return Ex::int(1, 0),
            LeU if c == max && a.idle() => return Ex::int(1, 1),
            GtS if sc == -1 => (GeS, 0),
            LeS if sc == -1 => (LtS, 0),
            GeS if sc == 1 => (GtS, 0),
            LtS if sc == 1 => (LeS, 0),
            // One relation per boundary, so equal tests look equal.
            LeU => (LtU, c + 1),
            GtU => (GeU, c + 1),
            LeS if sc != 0 && sc < -smin - 1 => (LtS, c + 1),
            GtS if sc != 0 && sc < -smin - 1 => (GeS, c + 1),
            _ => (r, c),
        };
        let b = Ex::int(w, c2);
        if c2 == 0
            && matches!(r2, Eq | Ne)
            && let K::Bin(Op::And, x, m) = &a.k
            && let Some(m) = m.as_int()
        {
            if w == 2 && m & 0xff == 0 {
                return simp_cmp(r2, simp_bin(1, Op::And, hi((**x).clone()), Ex::int(1, m >> 8)), Ex::int(1, 0));
            }
            if w == 1 && m == 0x80 {
                return simp_cmp(if r2 == Eq { GeS } else { LtS }, (**x).clone(), Ex::int(1, 0));
            }
        }
        // The sign is in the high byte.
        if c2 == 0
            && w == 2
            && matches!(r2, LtS | GeS)
            && !a.has_call()
            && matches!(a.k, K::Local(_) | K::Load(_))
        {
            return Ex::cmp(r2, hi(a), Ex::int(1, 0));
        }
        return mk(r2, a, b);
    }
    mk(r, a, b)
}
/// Lower array addressing: constant parts move into the base, small arrays index with a byte.
pub fn finish(mut e: Ex, vars: &[Var]) -> Ex {
    for k in e.kids_mut() {
        let x = std::mem::replace(k, Ex::int(1, 0));
        *k = finish(x, vars)
    }
    let K::Elem { base, idx, mut signed, scale, len } = e.k else { return simp(e) };
    let (mut base, mut idx, mut len) = (*base, *idx, len);
    // The widening is part of the indexing itself.
    match idx.k {
        K::Zext(i) => {
            idx = *i;
            signed = false
        }
        K::Sext(i) => {
            idx = *i;
            signed = true
        }
        _ => (),
    }
    let range = |e: &Ex| match &e.k {
        K::Local(v) => vars[*v].range,
        K::Lo(a) => if let K::Local(v) = a.k { vars[v].range } else { None },
        _ => None,
    };
    if let K::Bin(Op::Add, x, c) = &idx.k
        && let Some(c) = c.as_int()
    {
        let c = sx(c, idx.w);
        let r = range(x);
        let top = if signed { 127 } else { 255 };
        let ok = if idx.w == 2 {
            true
        } else if c < 0 {
            r.is_some_and(|r| r.0 >= -c) || (len != 0 && len as i32 <= 256 + c && !signed)
        } else {
            r.is_some_and(|r| r.1 + c <= top)
        };
        // Afterwards the index alone may be negative; only keep what is known.
        let nonneg = c < 0 || r.is_some_and(|r| r.0 >= 0);
        if ok && (nonneg || len == 0 || len as i32 * scale > 256) {
            base = add_const(base, c * scale);
            len = if !nonneg || len == 0 { 0 } else { (len as i32 - c).max(1) as u32 };
            idx = (**x).clone();
        }
    }
    if len != 0 && len as i32 * scale <= 256 {
        idx = lo(idx);
        signed = false
    }
    if let K::Int(v) = idx.k {
        return add_const(base, if signed { sx(v, idx.w) } else { v } * scale);
    }
    Ex::new(2, K::Elem { base: bx(base), idx: bx(idx), signed, scale, len })
}
pub fn map_body(b: &mut [S], f: &mut dyn FnMut(Ex) -> Ex) {
    each_ex_mut(b, &mut |e| {
        let x = std::mem::replace(e, Ex::int(1, 0));
        *e = f(x)
    })
}
pub fn fold_ifs(b: &mut Vec<S>) {
    let old = std::mem::take(b);
    for mut s in old {
        match &mut s {
            S::If(c, t, e) => {
                fold_ifs(t);
                fold_ifs(e);
                if let Some(v) = c.as_int() {
                    b.extend(std::mem::take(if v != 0 { t } else { e }));
                    continue;
                }
                if t.is_empty() && !e.is_empty() {
                    let c2 = simp(Ex::new(1, K::Not(bx(c.clone()))));
                    b.push(S::If(c2, std::mem::take(e), vec![]));
                    continue;
                }
            }
            S::Loop(l) => {
                if l.top.as_ref().and_then(|t| t.as_int()) == Some(0) {
                    continue;
                }
                if l.top.as_ref().and_then(|t| t.as_int()).is_some() {
                    l.top = None
                }
                fold_ifs(&mut l.body);
                fold_ifs(&mut l.step)
            }
            S::Switch(_, a, o, _) => {
                for (_, b) in a {
                    fold_ifs(b)
                }
                fold_ifs(o)
            }
            _ => (),
        }
        b.push(s)
    }
}
// ---- loops ----
/// A possible rewrite of one loop, tried by the code generator's search.
#[derive(Debug, Clone, PartialEq)]
pub enum Change {
    /// Loop number, index variable, base address, scale: walk with a pointer.
    Walk(usize, V, Ex, i32),
    /// Loop number: end the loop by comparing the pointer.
    EndPtr(usize),
    /// Loop number: count down in a variable of its own.
    Down(usize),
    /// Keep a loop variable with a small range in one byte.
    Narrow(V),
}
fn loops<'a>(b: &'a [S], out: &mut Vec<&'a Loop>) {
    for s in b {
        match s {
            S::Loop(l) => {
                out.push(l);
                loops(&l.body, out);
                loops(&l.step, out)
            }
            S::If(_, t, e) => {
                loops(t, out);
                loops(e, out)
            }
            S::Switch(_, a, o, _) => {
                for (_, b) in a {
                    loops(b, out)
                }
                loops(o, out)
            }
            _ => (),
        }
    }
}
fn assigned(b: &[S], v: V) -> bool {
    let mut r = false;
    each_s(b, &mut |s| r |= matches!(s, S::Set(x, _) if *x == v) || matches!(s, S::CallE(_, _, t, x) | S::Wide(_, t, x, _) if *t == v || *x == v));
    r
}
/// The constant of `v = v + c`, if that is what the statement does.
fn stride(s: &S, v: V) -> Option<i32> {
    if let S::Set(x, e) = s
        && *x == v
        && let K::Bin(Op::Add, a, c) = &e.k
        && a.k == K::Local(v)
        && let Some(c) = c.as_int()
    {
        return Some(sx(c, e.w));
    }
    None
}
/// idx = v or v + c, through width changes that lose nothing.
fn on_var(idx: &Ex) -> Option<(V, i32, u8)> {
    match &idx.k {
        K::Local(v) => Some((*v, 0, idx.w)),
        K::Zext(a) | K::Sext(a) => on_var(a),
        K::Bin(Op::Add, a, c) => match (&a.k, c.as_int()) {
            (K::Local(v), Some(c)) => Some((*v, sx(c, idx.w), idx.w)),
            _ => None,
        },
        _ => None,
    }
}
fn invariant(l: &Loop, e: &Ex) -> bool {
    !e.any(&mut |x| match &x.k {
        K::Local(v) => assigned(&l.body, *v) || assigned(&l.step, *v),
        K::Load(_) | K::Call(..) => true,
        _ => false,
    })
}
/// The walking pointer must follow the variable exactly.
fn steps_ok(l: &Loop, v: V, w: u8, vars: &[Var]) -> bool {
    let mut all = true;
    let mut n = 0;
    let mut down = true;
    for b in [&l.body, &l.step] {
        each_s(b, &mut |s| {
            if let S::Set(x, _) = s
                && *x == v
            {
                n += 1;
                match stride(s, v) {
                    Some(c) => down &= c == -1,
                    None => all = false,
                }
            }
        });
    }
    if !all || n == 0 {
        return false;
    }
    if w == 2 || vars[v].range.is_some() {
        return true;
    }
    // A byte could wrap: allow only 'while v > 0 { ... v -= 1 }'.
    let guarded = l.top.as_ref().is_some_and(|t| {
        let mut ok = false;
        fn conj(e: &Ex, f: &mut dyn FnMut(&Ex)) {
            if let K::And(a, b) = &e.k {
                conj(a, f);
                conj(b, f)
            } else {
                f(e)
            }
        }
        conj(t, &mut |e| ok |= matches!(&e.k, K::Cmp(Rel::Ne | Rel::GtS, a, b) if a.k == K::Local(v) && b.as_int() == Some(0)));
        ok
    });
    n == 1 && down && guarded && l.body.iter().chain(&l.step).any(|s| stride(s, v).is_some())
}
/// Everything worth trying on this body.
pub fn changes(f: &Func) -> Vec<Change> {
    let mut ls = Vec::new();
    loops(&f.body, &mut ls);
    let mut out = Vec::new();
    for (n, l) in ls.iter().enumerate() {
        let parts: Vec<&[S]> = vec![&l.body, &l.step];
        let mut see = |e: &Ex| {
            e.any(&mut |x| {
                if let K::Elem { base, idx, scale, .. } = &x.k
                    && let Some((v, c, w)) = on_var(idx)
                    && (w == 2 || c == 0 || f.vars[v].range.is_some_and(|r| r.0 + c >= 0 && r.1 + c < 256)
                        || c < 0 && steps_ok(l, v, 1, &f.vars))
                    && invariant(l, base)
                    && steps_ok(l, v, f.vars[v].w, &f.vars)
                {
                    let ch = Change::Walk(n, v, (**base).clone(), *scale);
                    if !out.contains(&ch) {
                        out.push(ch)
                    }
                }
                false
            });
        };
        for p in &parts {
            each_ex(p, &mut see)
        }
        for t in l.top.iter().chain(&l.bot) {
            see(t)
        }
        if let Some((v, _)) = l.count {
            let mut used = false;
            each_ex(&l.body, &mut |e| used |= e.uses(v));
            if !used {
                out.push(Change::Down(n));
                out.push(Change::EndPtr(n))
            }
        }
    }
    for (v, x) in f.vars.iter().enumerate() {
        if x.w == 2 && !x.ptr && x.range.is_some_and(|r| r.0 >= 0 && r.1 < 256) {
            out.push(Change::Narrow(v))
        }
    }
    out
}
fn new_var(f: &mut Func, w: u8, ptr: bool) -> V {
    f.vars.push(Var {
        name: format!("t{}", f.vars.len()), w, ptr, agg: 0, addr_taken: false, range: None, ty: String::new(),
    });
    f.vars.len() - 1
}
/// Find loop number n and the list that holds it.
fn at_loop<T>(b: &mut Vec<S>, n: &mut usize, f: &mut dyn FnMut(&mut Vec<S>, usize) -> T) -> Option<T> {
    let mut i = 0;
    while i < b.len() {
        if matches!(b[i], S::Loop(_)) {
            if *n == 0 {
                return Some(f(b, i));
            }
            *n -= 1
        }
        let r = match &mut b[i] {
            S::Loop(l) => at_loop(&mut l.body, n, f).or_else(|| at_loop(&mut l.step, n, f)),
            S::If(_, t, e) => at_loop(t, n, f).or_else(|| at_loop(e, n, f)),
            S::Switch(_, a, o, _) => {
                let mut r = None;
                for (_, b) in a {
                    r = at_loop(b, n, f);
                    if r.is_some() {
                        break;
                    }
                }
                r.or_else(|| at_loop(o, n, f))
            }
            _ => None,
        };
        if r.is_some() {
            return r;
        }
        i += 1
    }
    None
}
/// Value of v just before statement i, when the list sets it to a constant.
fn known_before(b: &[S], i: usize, v: V) -> Option<i32> {
    for s in b[..i].iter().rev() {
        match s {
            S::Set(x, e) if *x == v => return e.as_int(),
            S::Set(..) | S::Store(..) | S::Expr(_) => (),
            _ => return None,
        }
    }
    None
}
pub fn apply(f: &Func, c: &Change) -> Option<Func> {
    let mut f = f.clone();
    match c {
        Change::Narrow(v) => {
            let v = *v;
            f.vars[v].w = 1;
            fn sub(e: Ex, v: V) -> Ex {
                let mut e = e;
                if e.k == K::Local(v) && e.w == 2 {
                    return zext(Ex::local(1, v));
                }
                for k in e.kids_mut() {
                    let x = std::mem::replace(k, Ex::int(1, 0));
                    *k = sub(x, v)
                }
                e
            }
            fn stmts(b: &mut [S], v: V) {
                for s in b {
                    match s {
                        S::Set(x, e) if *x == v => *e = lo(sub(std::mem::replace(e, Ex::int(1, 0)), v)),
                        S::Loop(l) => {
                            stmts(&mut l.body, v);
                            stmts(&mut l.step, v);
                            if let Some(e) = &mut l.top {
                                *e = sub(std::mem::replace(e, Ex::int(1, 0)), v)
                            }
                            if let Some(e) = &mut l.bot {
                                // 'v != end' on the byte; an end of 256 is 0.
                                if let (Some((x, _)), K::Cmp(Rel::Ne, a, b)) = (l.count, &e.k)
                                    && x == v
                                    && a.k == K::Local(v)
                                {
                                    *e = Ex::cmp(Rel::Ne, Ex::local(1, v), lo((**b).clone()))
                                } else {
                                    *e = sub(std::mem::replace(e, Ex::int(1, 0)), v)
                                }
                            }
                        }
                        S::If(c, t, e) => {
                            *c = sub(std::mem::replace(c, Ex::int(1, 0)), v);
                            stmts(t, v);
                            stmts(e, v)
                        }
                        S::Switch(c, a, o, _) => {
                            let c2 = sub(c.clone(), v);
                            *c = c2;
                            for (_, b) in a {
                                stmts(b, v)
                            }
                            stmts(o, v)
                        }
                        S::Set(_, e) | S::Expr(e) | S::Ret(Some(e)) => *e = sub(std::mem::replace(e, Ex::int(1, 0)), v),
                        S::Store(a, e) => {
                            *a = sub(std::mem::replace(a, Ex::int(1, 0)), v);
                            *e = sub(std::mem::replace(e, Ex::int(1, 0)), v)
                        }
                        S::CallE(_, a, ..) => a.iter_mut().for_each(|e| *e = sub(e.clone(), v)),
                        S::Wide(_, _, _, a) => a.iter_mut().for_each(|e| *e = sub(e.clone(), v)),
                        S::RetE(a, b) => {
                            *a = sub(a.clone(), v);
                            *b = b.clone().map(|b| sub(b, v))
                        }
                        S::Break | S::Continue | S::Ret(None) => (),
                    }
                }
            }
            stmts(&mut f.body, v);
        }
        Change::Walk(n, v, base, scale) => {
            let p = new_var(&mut f, 2, true);
            let (v, scale, w) = (*v, *scale, f.vars[*v].w);
            let mut n = *n;
            at_loop(&mut f.body, &mut n, &mut |b, i| {
                let start = match known_before(b, i, v) {
                    Some(k) => add_const(base.clone(), k * scale),
                    None => Ex::new(2, K::Elem { base: bx(base.clone()), idx: bx(Ex::local(w, v)), signed: false, scale, len: 0 }),
                };
                let S::Loop(l) = &mut b[i] else { return };
                let mut rep = |e: Ex| walk(e, v, base, scale, p);
                map_body(&mut l.body, &mut rep);
                map_body(&mut l.step, &mut rep);
                l.top = l.top.take().map(&mut rep);
                l.bot = l.bot.take().map(&mut rep);
                follow(&mut l.body, v, scale, p);
                follow(&mut l.step, v, scale, p);
                b.insert(i, S::Set(p, start))
            })?;
            // What was the address of an element is only another name for the pointer now.
            crate::inline::names(&mut f);
        }
        Change::Down(n) => {
            let mut n = *n;
            let t = new_var(&mut f, 1, false);
            let mut wide = false;
            at_loop(&mut f.body, &mut n, &mut |b, i| {
                let S::Loop(l) = &mut b[i] else { return };
                let (v, c) = l.count.take().unwrap();
                wide = c > 256;
                let w = if wide { 2 } else { 1 };
                l.step.retain(|s| stride(s, v).is_none());
                l.step.push(S::Set(t, Ex::bin(Op::Add, Ex::local(w, t), Ex::int(w, -1))));
                l.bot = Some(Ex::cmp(Rel::Ne, Ex::local(w, t), Ex::int(w, 0)));
                b.insert(i, S::Set(t, Ex::int(w, c)))
            })?;
            if wide {
                f.vars[t].w = 2
            }
        }
        Change::EndPtr(n) => {
            let mut n = *n;
            at_loop(&mut f.body, &mut n, &mut |b, i| {
                // Needs a pointer that starts at a fixed address and steps once a pass.
                let S::Loop(l) = &b[i] else { return false };
                let (v, c) = l.count.unwrap();
                let mut found = None;
                for s in &l.step {
                    if let S::Set(p, _) = s
                        && *p != v
                        && let Some(k) = stride(s, *p)
                    {
                        let mut sets = 0;
                        each_s(&l.body, &mut |s| sets += matches!(s, S::Set(x, _) if x == p) as i32);
                        let init = b[..i].iter().rev().find_map(|s| if let S::Set(x, e) = s && x == p { Some(e.clone()) } else { None });
                        if sets == 0
                            && let Some(e) = init
                            && matches!(e.k, K::Addr(..))
                        {
                            found = Some((*p, add_const(e, k * c)))
                        }
                    }
                }
                let Some((p, end)) = found else { return false };
                let S::Loop(l) = &mut b[i] else { return false };
                l.step.retain(|s| stride(s, v).is_none());
                l.bot = Some(Ex::cmp(Rel::Ne, Ex::local(2, p), end));
                l.count = None;
                true
            })?
            .then_some(())?;
        }
    }
    Some(f)
}
fn walk(mut e: Ex, v: V, base: &Ex, scale: i32, p: V) -> Ex {
    if let K::Elem { base: b, idx, scale: s, .. } = &e.k
        && *s == scale
        && **b == *base
        && let Some((x, c, _)) = on_var(idx)
        && x == v
    {
        return add_const(Ex::local(2, p), c * scale);
    }
    for k in e.kids_mut() {
        let x = std::mem::replace(k, Ex::int(1, 0));
        *k = walk(x, v, base, scale, p)
    }
    e
}
/// After each `v += c` add `p += c * scale`.
fn follow(b: &mut Vec<S>, v: V, scale: i32, p: V) {
    let mut i = 0;
    while i < b.len() {
        if let Some(c) = stride(&b[i], v) {
            b.insert(i + 1, S::Set(p, Ex::bin(Op::Add, Ex::local(2, p), Ex::int(2, c * scale))));
            i += 1
        }
        match &mut b[i] {
            S::If(_, t, e) => {
                follow(t, v, scale, p);
                follow(e, v, scale, p)
            }
            S::Loop(l) => {
                follow(&mut l.body, v, scale, p);
                follow(&mut l.step, v, scale, p)
            }
            S::Switch(_, a, o, _) => {
                for (_, b) in a {
                    follow(b, v, scale, p)
                }
                follow(o, v, scale, p)
            }
            _ => (),
        }
        i += 1
    }
}
// ---- variables that are never needed at the same time ----
/// Gives such variables one place, so that they can also have one register.
pub fn share(f: &Func) -> Func {
    let n = f.vars.len();
    // First and last use, in statement order; within a statement reads come before writes.
    let mut at: Vec<Option<(usize, usize)>> = vec![None; n];
    let mut pos = 0;
    fn hit(at: &mut [Option<(usize, usize)>], v: V, p: usize) {
        let r = at[v].get_or_insert((p, p));
        *r = (r.0.min(p), r.1.max(p))
    }
    fn reads(at: &mut [Option<(usize, usize)>], e: &Ex, p: usize) {
        e.any(&mut |e| {
            if let K::Local(v) = e.k {
                hit(at, v, p)
            }
            false
        });
    }
    fn go(b: &[S], at: &mut Vec<Option<(usize, usize)>>, pos: &mut usize) {
        for s in b {
            *pos += 2;
            let p = *pos;
            match s {
                S::Set(v, e) => {
                    reads(at, e, p);
                    hit(at, *v, p + 1)
                }
                S::Store(a, e) => {
                    reads(at, a, p);
                    reads(at, e, p)
                }
                S::Expr(e) | S::Ret(Some(e)) => reads(at, e, p),
                S::CallE(_, a, x, y) => {
                    a.iter().for_each(|e| reads(at, e, p));
                    for v in [x, y] {
                        hit(at, *v, p);
                        hit(at, *v, p + 1)
                    }
                }
                S::Wide(_, x, y, a) => {
                    a.iter().for_each(|e| {
                        reads(at, e, p);
                        reads(at, e, p + 1)
                    });
                    for v in [x, y] {
                        hit(at, *v, p);
                        hit(at, *v, p + 1)
                    }
                }
                S::RetE(a, b) => {
                    reads(at, a, p);
                    b.iter().for_each(|e| reads(at, e, p))
                }
                S::If(c, t, e) => {
                    reads(at, c, p);
                    go(t, at, pos);
                    go(e, at, pos)
                }
                S::Switch(c, a, o, _) => {
                    reads(at, c, p);
                    a.iter().for_each(|a| go(&a.1, at, pos));
                    go(o, at, pos)
                }
                S::Loop(l) => {
                    let mut own = vec![None; at.len()];
                    l.top.iter().for_each(|e| reads(&mut own, e, p));
                    let first = *pos;
                    go(&l.body, &mut own, pos);
                    go(&l.step, &mut own, pos);
                    *pos += 2;
                    l.bot.iter().for_each(|e| reads(&mut own, e, *pos));
                    if let Some(c) = l.count {
                        hit(&mut own, c.0, *pos)
                    }
                    *pos += 1;
                    for (v, r) in own.iter().enumerate() {
                        let Some(r) = r else { continue };
                        // Set anew in every pass, and used nowhere else so far: see below for later.
                        let anew = r.0 > first && l.body.iter().find(|s| in_stmt(s, v)).is_some_and(|s| matches!(s, S::Set(x, e) if *x == v && !e.uses(v)));
                        if anew && at[v].is_none() {
                            hit(at, v, r.0);
                            hit(at, v, r.1);
                        } else {
                            hit(at, v, p);
                            hit(at, v, *pos)
                        }
                    }
                }
                S::Break | S::Continue | S::Ret(None) => (),
            }
        }
    }
    go(&f.body, &mut at, &mut pos);
    // What a loop sets and later statements read must last through the whole loop.
    fn through(b: &[S], at: &mut [Option<(usize, usize)>], pos: &mut usize) {
        for s in b {
            *pos += 2;
            let p = *pos;
            match s {
                S::If(_, t, e) => {
                    through(t, at, pos);
                    through(e, at, pos)
                }
                S::Switch(_, a, o, _) => {
                    a.iter().for_each(|a| through(&a.1, at, pos));
                    through(o, at, pos)
                }
                S::Loop(l) => {
                    through(&l.body, at, pos);
                    through(&l.step, at, pos);
                    *pos += 3;
                    for r in at.iter_mut().flatten() {
                        if r.0 >= p && r.0 <= *pos && r.1 > *pos {
                            r.0 = p
                        }
                    }
                }
                _ => (),
            }
        }
    }
    let mut again = 0;
    through(&f.body, &mut at, &mut again);
    debug_assert_eq!(again, pos);
    let mut to: Vec<V> = (0..n).collect();
    let mut busy: Vec<Vec<(usize, usize)>> = at.iter().map(|r| r.iter().copied().collect()).collect();
    let mut f = f.clone();
    let mut any = false;
    let mut order: Vec<V> = (0..n).filter(|v| at[*v].is_some() && f.vars[*v].agg == 0 && !f.vars[*v].addr_taken && !f.params.contains(v)).collect();
    order.sort_by_key(|v| at[*v]);
    for (k, &v) in order.iter().enumerate() {
        let r = at[v].unwrap();
        let x = &f.vars[v];
        let host = order[..k].iter().copied().find(|h| {
            let y = &f.vars[*h];
            to[*h] == *h && y.w == x.w && y.ptr == x.ptr && y.ty.is_empty() == x.ty.is_empty() && y.range.is_some() == x.range.is_some() && busy[*h].iter().all(|b| b.1 < r.0 || r.1 < b.0)
        });
        if let Some(h) = host {
            to[v] = h;
            busy[h].push(r);
            if let (Some(a), Some(b)) = (f.vars[h].range, f.vars[v].range) {
                f.vars[h].range = Some((a.0.min(b.0), a.1.max(b.1)))
            }
            any = true
        }
    }
    if !any {
        return f;
    }
    fn ren(e: &mut Ex, to: &[V]) {
        if let K::Local(v) = &mut e.k {
            *v = to[*v]
        }
        e.kids_mut().into_iter().for_each(|k| ren(k, to))
    }
    each_ex_mut(&mut f.body, &mut |e| ren(e, &to));
    each_s_mut(&mut f.body, &mut |s| match s {
        S::Set(v, _) => *v = to[*v],
        S::CallE(_, _, a, b) | S::Wide(_, a, b, _) => (*a, *b) = (to[*a], to[*b]),
        S::Loop(l) => {
            if let Some(c) = &mut l.count {
                c.0 = to[c.0]
            }
        }
        _ => (),
    });
    f
}
fn in_stmt(s: &S, v: V) -> bool {
    let b = std::slice::from_ref(s);
    let mut r = false;
    each_ex(b, &mut |e| r |= e.uses(v));
    r || assigned(b, v)
}
