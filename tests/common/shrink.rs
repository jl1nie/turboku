//! Cuts a program down as long as something about it stays true.
use super::tree::*;

fn ids(p: &mut Prog) -> (Vec<u32>, Vec<u32>) {
    let (mut l, mut m) = (vec![], vec![]);
    for f in &mut p.funs {
        walk(&mut f.body, &mut |e| { l.push(e.id); false }, &mut |b| { m.extend(b.iter().map(|s| s.id)); false });
    }
    (m, l)
}
/// Every part gets a number of its own.
fn number(p: &mut Prog) {
    let n = std::cell::Cell::new(0);
    let next = || { n.set(n.get() + 1); n.get() };
    for f in &mut p.funs {
        walk(&mut f.body, &mut |e| { e.id = next(); false }, &mut |b| { for s in b { s.id = next() } false });
    }
    for v in &mut p.vars { if let Some(e) = &mut v.3 { walk_ex(e, &mut |e| { e.id = next(); false }, &mut |_| false); } }
    p.ids = n.get()
}
/// In place of a statement: nothing, or what is inside it.
fn stmt(p: &mut Prog, id: u32, how: usize) -> bool {
    p.funs.iter_mut().any(|f| walk(&mut f.body, &mut |_| false, &mut |b| {
        let Some(n) = b.iter().position(|s| s.id == id) else { return false };
        if how == 0 { b.remove(n); return true }
        if how == 1 { b.truncate(n); return true }
        let (_, l) = parts(&mut b[n]);
        let Some(inner) = l.into_iter().nth(how - 2) else { return false };
        let inner = std::mem::take(inner);
        if how > 2 && inner.is_empty() { return false }
        b.splice(n..=n, inner);
        true
    }))
}
/// In place of an expression: a number, or a part of it with the same type.
fn expr(p: &mut Prog, id: u32, how: usize) -> bool {
    p.funs.iter_mut().any(|f| walk(&mut f.body, &mut |e| {
        if e.id != id { return false }
        let int = matches!(e.t, T::Int(..) | T::Bool);
        match how {
            0 | 1 => {
                if !int || matches!(e.k, K::Num(n) if n == how as i64 || n == 0) { return false }
                e.k = K::Num(how as i64)
            }
            2 => match &mut e.k {
                K::Num(n) if int && *n / 2 != 0 => *n /= 2,
                K::Cut(_, a, _) if a.is_some() => *a = None,
                K::Chain(_, l, _) if !l.is_empty() => { l.pop(); }
                K::Match(_, l) if l.len() > 1 => { l.remove(0); }
                _ => return false,
            },
            3 => match &mut e.k {
                K::Cut(_, _, a) if a.is_some() => *a = None,
                K::Num(n) if int && *n != 0 => *n -= n.signum(),
                K::Chain(_, l, _) if !l.is_empty() => { l.remove(0); }
                _ => return false,
            },
            _ => {
                let t = e.t.clone();
                let Some(k) = kids(e).into_iter().filter(|k| k.t == t).nth(how - 4) else { return false };
                let k = std::mem::replace(k, Ex { t: T::None, k: K::Num(0), id: 0 });
                *e = k
            }
        }
        true
    }, &mut |_| false))
}
/// Without one of the parameters of a function.
fn param(p: &mut Prog, f: usize, n: usize) {
    p.funs[f].params.remove(n);
    let name = p.funs[f].name.clone();
    for f in &mut p.funs {
        walk(&mut f.body, &mut |e| { if let K::Call(g, l) = &mut e.k && *g == name { l.remove(n); } false }, &mut |_| false);
    }
}
pub fn shrink(p: &Prog, good: &mut dyn FnMut(&Prog) -> bool) -> Prog {
    let mut p = p.clone();
    number(&mut p);
    loop {
        let before = p.text().len();
        // Whole functions, and what is outside of them.
        for n in (0..p.funs.len().saturating_sub(1)).rev() { let mut q = p.clone(); q.funs.remove(n); if good(&q) { p = q } }
        for how in [1, 0, 2, 3, 4] {
            let mut l = ids(&mut p).0;
            // Those at the end first: nothing needs them.
            l.reverse();
            for id in l { let mut q = p.clone(); if stmt(&mut q, id, how) && good(&q) { p = q } }
        }
        for n in (0..p.vars.len()).rev() { let mut q = p.clone(); q.vars.remove(n); if good(&q) { p = q } }
        for n in (0..p.consts.len()).rev() { let mut q = p.clone(); q.consts.remove(n); if good(&q) { p = q } }
        for f in 0..p.funs.len() {
            for n in (0..p.funs[f].params.len()).rev() { let mut q = p.clone(); param(&mut q, f, n); if good(&q) { p = q } }
            let mut q = p.clone();
            if (q.funs[f].open, q.funs[f].from.take().is_some()) != (false, false) { q.funs[f].open = false; if good(&q) { p = q } }
        }
        for how in [0, 1, 4, 5, 6, 7, 2, 3] {
            for id in ids(&mut p).1 { let mut q = p.clone(); if expr(&mut q, id, how) && good(&q) { p = q } }
        }
        for how in [(true, false), (false, true)] {
            let mut q = p.clone();
            if how.0 { q.owner = false }
            if how.1 && !q.nodes.is_empty() { q.nodes.clear() }
            if (q.owner, q.nodes.len()) != (p.owner, p.nodes.len()) && good(&q) { p = q }
        }
        // Types from behind, so that the names of the others stay.
        while let Some(_) = p.types.last() { let mut q = p.clone(); q.types.pop(); let n = q.types.len(); q.nodes.retain(|k| *k < n); if good(&q) { p = q } else { break } }
        if p.text().len() >= before { return p }
    }
}
/// The same for a text, line by line and block by block.
pub fn lines(src: &str, good: &mut dyn FnMut(&str) -> bool) -> String {
    let mut l: Vec<String> = src.lines().map(|l| l.to_string()).collect();
    // Whole functions first, then what is right inside them, then everything.
    let mut far = 1;
    loop {
        let before = l.len();
        let mut n = l.len();
        while n > 0 {
            n -= 1;
            if n >= l.len() || l[n].starts_with(&" ".repeat(far)) || far < 9 && l[n].trim_start().starts_with('}') { continue }
            // From here to where the brackets are even again.
            let (mut deep, mut end) = (0i32, n);
            for (k, s) in l.iter().enumerate().skip(n) {
                deep += s.matches(['{', '(']).count() as i32 - s.matches(['}', ')']).count() as i32;
                end = k;
                if deep <= 0 { break }
            }
            let mut tries = vec![[&l[..n], &l[end + 1..]].concat()];
            if end > n { tries.push([&l[..n], &l[n + 1..end], &l[end + 1..]].concat()) }
            for q in tries { if q.len() < l.len() && good(&(q.join("\n") + "\n")) { l = q; break } }
        }
        if far < 9 { far += 4 } else if l.len() == before { return l.join("\n") + "\n" }
        if far == 9 { far = 99 }
    }
}
