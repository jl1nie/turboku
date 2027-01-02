//! The typed trees as text, for the tests that ask the proven core (`verify/core`) about the same program:
//! `verify/core/examples/tocore.py` reads them. While they are wanted only the eight rules are asked, as the core
//! has nothing else.
//!
//! A line for each struct, enum, global variable and heading (`YS`, `YE`, `YG`, `YF`), then for each function its
//! tree before (`Y`) and after (`Z`) the points are in it where something may be cleaned up, and what that is (`YA`).
use super::own::Act;
use crate::moves::{inside_of, parts_of};
use crate::sema::{FnCx, TE, TEK, TS};
use std::cell::RefCell;
use std::collections::HashMap;
use std::fmt::{Debug, Write};

thread_local! { static OUT: RefCell<Option<String>> = const { RefCell::new(None) }; }
pub(crate) fn show<T>(f: impl FnOnce() -> T) -> (T, String) {
    OUT.set(Some(String::new()));
    let r = f();
    (r, OUT.take().unwrap())
}
pub(crate) fn wanted() -> bool {
    OUT.with_borrow(|o| o.is_some())
}
fn out(key: &str, t: &impl Debug) {
    OUT.with_borrow_mut(|o| if let Some(o) = o { writeln!(o, "{key} {}", words(t)).unwrap() })
}
/// As `{:?}` writes it, in words with a space between them.
fn words(t: &impl Debug) -> String {
    let (mut o, mut text, mut behind) = (String::new(), false, false);
    for c in format!("{t:?}").chars() {
        match c {
            '"' if !text => {
                text = true;
                o.push('"')
            }
            '"' if !behind => {
                text = false;
                o.push(' ')
            }
            ' ' if text => o.push('~'),
            '(' | ')' | '[' | ']' | '{' | '}' | ',' | ':' if !text => write!(o, " {c} ").unwrap(),
            c => o.push(c),
        }
        behind = text && c == '\\' && !behind
    }
    o
}
/// A program is gone over from its beginning.
pub(crate) fn begin() {
    OUT.with_borrow_mut(|o| if let Some(o) = o { o.clear() })
}
pub(crate) fn heads(f: &FnCx) {
    if !wanted() || OUT.with_borrow(|o| o.as_ref().unwrap().contains("\nYF ")) {
        return;
    }
    let cx = &f.cx;
    cx.structs.iter().for_each(|s| out("YS", s));
    cx.enums.iter().for_each(|s| out("YE", s));
    cx.globals.iter().for_each(|s| out("YG", s));
    for (n, s) in cx.sigs.iter().enumerate() {
        out("YF", &(cx.fn_name(n), s, (cx.never.contains(&n), false, cx.roots.contains(&n), cx.is_extern(n)), &cx.froms[n]))
    }
}
pub(crate) fn body(f: &FnCx, me: usize, body: &[TS], key: &str) {
    if !wanted() {
        return;
    }
    heads(f);
    let known = |b: &[TS]| {
        let mut b = b.to_vec();
        resolve(f, &mut b);
        b
    };
    let vars: Vec<_> = f.vars.iter().map(|v| (v.name.clone(), v.kind, f.res(&v.ty), v.is_mutable(), v.lent, v.level, v.param, v.caught)).collect();
    let clos: Vec<_> = f.clos.iter().map(|k| (0, k.params.clone(), known(&k.body), k.kind(), k.caught.iter().map(|x| x.0).collect::<Vec<_>>())).collect();
    out(key, &(me, f.cx.sigs[me].params.len(), vars, known(body), clos, f.cx.texts()))
}
pub(crate) fn acts(me: usize, acts: &HashMap<usize, Vec<Act>>) {
    if wanted() {
        let mut l: Vec<_> = acts.iter().filter(|a| !a.1.is_empty()).collect();
        l.sort_by_key(|a| *a.0);
        out("YA", &(me, l))
    }
}
/// All types in it are known.
fn resolve(f: &FnCx, b: &mut [TS]) {
    fn ex(f: &FnCx, e: &mut TE) {
        if let TEK::Do(b, _) = &mut e.k {
            resolve(f, b)
        }
        e.ty = f.res(&e.ty);
        parts_of(e).into_iter().for_each(|e| ex(f, e))
    }
    for s in b {
        let (e, b) = inside_of(s);
        e.into_iter().for_each(|e| ex(f, e));
        b.into_iter().for_each(|b| resolve(f, b))
    }
}

// DEBUG
pub(crate) fn brief(f: &FnCx, body: &[TS]) -> String {
    let mut b = body.to_vec();
    resolve(f, &mut b);
    fn e(f: &FnCx, x: &TE) -> String {
        let y = |x: &TE| e(f, x);
        let l = |l: &[TE]| l.iter().map(|x| e(f, x)).collect::<Vec<_>>().join(", ");
        match &x.k {
            TEK::Int(n) => format!("{n}"),
            TEK::Local(v) => format!("{}#{v}", f.vars[*v].name),
            TEK::Global(v) => format!("g{v}"),
            TEK::Str(v) => format!("s{v}"),
            TEK::Deref(a) => format!("{}.*", y(a)),
            TEK::Index(a, b, c) => format!("{}[{}]{}", y(a), y(b), if *c { "" } else { "p" }),
            TEK::Field(a, n) => format!("{}.{n}", y(a)),
            TEK::Bin(o, a, b) => format!("({} {o:?} {})", y(a), y(b)),
            TEK::Un(o, a) => format!("{o:?}({})", y(a)),
            TEK::Cast(a) => format!("({} as {})", y(a), f.cx.show(&x.ty)),
            TEK::Call(n, a) => format!("{}({})", f.cx.fn_name(*n), l(a)),
            TEK::Addr(a, m) => format!("&{}{}:{}", if *m { "mut " } else { "" }, y(a), f.cx.show(&x.ty)),
            TEK::Make(n, a) => format!("{}{n:?}({})", f.cx.show(&x.ty), l(a)),
            TEK::Replace(a, b) => format!("replace({}, {})", y(a), y(b)),
            TEK::CallP(a, b) => format!("{}(*{})", y(a), l(b)),
            TEK::Do(b, a) => format!("do {{\n{}}} {}", s(f, b), y(a)),
            TEK::Slice(a, b) => format!("slice:{}({}, {})", f.cx.show(&x.ty), y(a), y(b)),
            TEK::Half(a, b) => format!("{}.{}", y(a), if *b { "ptr" } else { "len" }),
            TEK::Plain(a) => format!("plain({})", y(a)),
            TEK::Panic(a) => format!("panic({})", y(a)),
            TEK::Check(a, b, c) => format!("check({} {} {})", y(a), if *c { "<=" } else { "<" }, y(b)),
            TEK::Show(a, n, b) => format!("show({}, {n:?}, {})", y(a), l(b)),
            TEK::Func(_) | TEK::Closure(_) | TEK::At(_) | TEK::Is(..) | TEK::Empty => format!("{:?}", x.k),
        }
    }
    fn s(f: &FnCx, b: &[TS]) -> String {
        b.iter().map(|x| {
            let t = match x {
                TS::Update(a, b) => format!("update {} = {}", e(f, a), e(f, b)),
                TS::Init(a, b) => format!("let {}: {} = {}", e(f, a), f.cx.show(&a.ty), e(f, b)),
                TS::Set(a, b) => format!("{} = {}", e(f, a), e(f, b)),
                TS::Expr(a) => e(f, a),
                TS::If(c, a, b) => format!("if {} {{\n{}}} else {{\n{}}}", e(f, c), s(f, a), s(f, b)),
                TS::While(c, a) => format!("while {} {{\n{}}}", e(f, c), s(f, a)),
                TS::Loop(a, n) => format!("loop({n}) {{\n{}}}", s(f, a)),
                TS::Steps(c, n, a, b) => format!("steps({n}) {} {{\n{}}} next {{\n{}}}", c.as_ref().map_or(String::new(), |c| e(f, c)), s(f, a), s(f, b)),
                TS::For(v, a, b, c) => format!("for {v} in {}..{} {{\n{}}}", e(f, a), e(f, b), s(f, c)),
                TS::Each(v, x, a, n, c) => format!("each {v} {x:?} in {} ({n}) {{\n{}}}", e(f, a), s(f, c)),
                TS::Match(a, arms, o, full) => format!("match {} {{\n{}else({full}) {{\n{}}}}}", e(f, a), arms.iter().map(|a| format!("{:?} => {{\n{}}}\n", a.0, s(f, &a.1))).collect::<String>(), s(f, o)),
                TS::MatchE(a, arms, o, full) => format!("matche {} {{\n{}else({full}) {{\n{}}}}}", e(f, a), arms.iter().map(|a| format!("{:?} {:?} => {{\n{}}}\n", a.0, a.1, s(f, &a.2))).collect::<String>(), s(f, o)),
                TS::Return(a) => format!("return {}", a.as_ref().map_or(String::new(), |c| e(f, c))),
                TS::Take(a, b) => format!("take {} {b:?}", e(f, a)),
                TS::Break | TS::Continue | TS::Never | TS::Fail | TS::Decl(_) | TS::End(_) | TS::Point(_) => format!("{x:?}"),
            };
            t.lines().map(|l| format!("  {l}\n")).collect::<String>()
        }).collect()
    }
    s(f, &b) + &f.clos.iter().enumerate().map(|(n, c)| format!(" closure {n} {:?}:\n{}", c.params, { let mut b = c.body.clone(); resolve(f, &mut b); s(f, &b) })).collect::<String>()
}
