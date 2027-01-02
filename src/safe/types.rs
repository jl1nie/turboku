//! What a type says of its values. Nothing here looks at a program.
use crate::sema::{Cx, Giver, Ty, subst};
use crate::{Res, ast, err};
use std::collections::BTreeSet;

/// The types right inside of this one: of the parts that are in it, not of what they lead to.
fn inside(cx: &Cx, t: &Ty) -> Vec<Ty> {
    match t {
        Ty::Struct(i, a) => cx.structs[*i].fields.iter().map(|f| subst(&f.1, a)).collect(),
        Ty::Enum(i, a) => cx.enums[*i].variants.iter().flat_map(|v| &v.1).map(|f| subst(f, a)).collect(),
        Ty::Arr(_, t) | Ty::List(_, t) => vec![(**t).clone()],
        Ty::U8 | Ty::I8 | Ty::U16 | Ty::I16 | Ty::U32 | Ty::I32 | Ty::Usize | Ty::Bool | Ty::Void => vec![],
        Ty::Ptr(_) | Ty::Lent(..) | Ty::Ref(_) | Ty::Slice(..) | Ty::Fn(_) | Ty::Clo(_) => vec![],
        Ty::Param(_) | Ty::Var(_) => vec![],
    }
}
/// Whether there is something in it that views: a slice, a reference, or a closure, which uses what is around it.
pub(crate) fn views(cx: &Cx, t: &Ty) -> bool {
    matches!(t, Ty::Slice(..) | Ty::Lent(..) | Ty::Clo(_)) || inside(cx, t).iter().any(|t| views(cx, t))
}
/// There is no reference in it (`Ty.plain` of the proof, and so are those that follow).
pub(crate) fn plain(cx: &Cx, t: &Ty) -> bool {
    !views(cx, t)
}
/// Behind a reference in it there are references.
pub(crate) fn deep(cx: &Cx, t: &Ty) -> bool {
    match t {
        Ty::Lent(t, _) | Ty::Slice(t, _) => views(cx, t),
        Ty::Clo(_) => true,
        t => inside(cx, t).iter().any(|t| deep(cx, t)),
    }
}
/// Whoever has it can put references where it leads.
pub(crate) fn stores(cx: &Cx, t: &Ty) -> bool {
    match t {
        Ty::Lent(t, m) | Ty::Slice(t, m) => *m && views(cx, t),
        Ty::Clo(_) => true,
        t => inside(cx, t).iter().any(|t| stores(cx, t)),
    }
}
/// Nothing but integers: whatever bits lie there, they are a value of it. What has an owner is none.
pub(crate) fn numbers(cx: &Cx, t: &Ty) -> bool {
    match t {
        Ty::Arr(_, t) => numbers(cx, t),
        Ty::Struct(i, _) => !cx.structs[*i].own && inside(cx, t).iter().all(|t| numbers(cx, t)),
        t => t.int() || *t == Ty::Void,
    }
}
/// An enum with nothing but integers in all its variants.
pub(crate) fn loose(cx: &Cx, t: &Ty) -> bool {
    matches!(t, Ty::Enum(..)) && inside(cx, t).iter().all(|t| numbers(cx, t))
}
/// The enums in it that carry values: another variant, and they are something else.
pub(crate) fn turns(cx: &Cx, t: &Ty, out: &mut Vec<Ty>) {
    if let Ty::Enum(i, _) = t && cx.enums[*i].variants.iter().any(|v| !v.1.is_empty()) && !out.contains(t) {
        out.push(t.clone())
    }
    inside(cx, t).iter().for_each(|t| turns(cx, t, out))
}
/// The functions that clean up what is in it, and whether one of them gets a view.
pub(crate) fn drops(cx: &Cx, t: &Ty, out: &mut Vec<usize>) -> bool {
    if !cx.own(t) {
        return false;
    }
    let by = if let Ty::Struct(i, _) = t { cx.structs[*i].drop } else { None };
    out.extend(by);
    let mut some = by.is_some() && views(cx, t);
    for t in inside(cx, t) {
        some |= drops(cx, &t, out)
    }
    some
}
/// That of `arena`, or one that says by `from` which memory goes with it.
fn is_mark(cx: &Cx, i: usize) -> bool {
    cx.structs[i].own && (cx.structs[i].room.is_some() || Some(i) == cx.comes("Mark"))
}
/// Whether this is a mark; gives its type.
pub(crate) fn mark(cx: &Cx, t: &Ty) -> Option<usize> {
    if let Ty::Struct(i, _) = t && is_mark(cx, *i) { Some(*i) } else { None }
}
/// The type of the mark that is in it, if there is one.
pub(crate) fn has_mark(cx: &Cx, t: &Ty) -> Option<usize> {
    mark(cx, t).or_else(|| inside(cx, t).iter().find_map(|t| has_mark(cx, t)))
}
/// The functions that arenas are named by: who gives the memory that goes with a mark, and who takes it back.
pub(crate) fn rooms(cx: &Cx) -> BTreeSet<usize> {
    let room = |i: usize| if let Some(Giver::Fn(f)) = cx.structs[i].room { Some(f) } else { None };
    (0..cx.structs.len()).filter(|i| is_mark(cx, *i)).flat_map(|i| [room(i), cx.structs[i].drop]).flatten().collect()
}
/// Whether a `Shared` is in it.
pub(crate) fn shares(cx: &Cx, t: &Ty) -> bool {
    matches!(t, Ty::Ref(_)) || inside(cx, t).iter().any(|t| shares(cx, t))
}
/// Nodes of a type that is not known.
pub(crate) const ANY: usize = usize::MAX;
/// A type of nodes: even for structs, odd for enums.
fn node_of(t: &Ty) -> Option<usize> {
    if let Ty::Struct(i, _) = t { Some(i * 2) } else if let Ty::Enum(i, _) = t { Some(i * 2 + 1) } else { None }
}
pub(crate) fn room(cx: &Cx, node: usize) -> Option<Giver> {
    if node.is_multiple_of(2) { cx.structs[node / 2].room } else { cx.enums[node / 2].room }
}
/// The nodes that a ref leads to.
pub(crate) fn nodes(t: &Ty) -> Option<usize> {
    if let Ty::Ref(t) = t { node_of(t) } else { None }
}
/// The nodes that a ref, or an Option of one, leads to, if somebody gave the memory for them.
pub(crate) fn giver(cx: &Cx, t: &Ty) -> Option<usize> {
    let of = if let (Ty::Enum(i, a), Some(n)) = (t, cx.niche(t)) { nodes(&subst(&cx.enums[*i].variants[n].1[0], a)) } else { nodes(t) };
    of.filter(|n| room(cx, *n).is_some())
}
/// What gave the memory of a node of this type, and of all nodes that one leads to by the types of its fields.
pub(crate) fn givers(cx: &Cx, node: usize) -> Vec<Giver> {
    fn go(cx: &Cx, t: &Ty, seen: &mut Vec<Ty>, out: &mut BTreeSet<Giver>) {
        if let Ty::Ref(t) | Ty::Slice(t, _) = t {
            return go(cx, t, seen, out);
        }
        if let Some(n) = node_of(t) {
            if seen.contains(t) {
                return;
            }
            seen.push(t.clone());
            if cx.node(t) {
                out.extend(room(cx, n))
            }
        }
        inside(cx, t).iter().for_each(|t| go(cx, t, seen, out))
    }
    let mut out = BTreeSet::new();
    if node == ANY {
        return cx.structs.iter().filter(|s| s.node).filter_map(|s| s.room).chain(cx.enums.iter().filter(|e| e.node).filter_map(|e| e.room)).collect();
    }
    let none = std::rc::Rc::new(vec![]);
    go(cx, &if node.is_multiple_of(2) { Ty::Struct(node / 2, none) } else { Ty::Enum(node / 2, none) }, &mut vec![], &mut out);
    out.into_iter().collect()
}

/// Into which parameters the result leads.
pub(crate) fn leads(cx: &Cx, f: &ast::Func, t: &crate::sema::FnTy) -> Res<Option<Vec<usize>>> {
    let some: Vec<usize> = (0..t.params.len()).filter(|i| views(cx, &t.params[*i])).collect();
    if let Some(v) = &f.from {
        if !views(cx, &t.ret) {
            return err(f.line, "'from' stands behind a result that is a slice or has one in it");
        }
        let mut out = vec![];
        for (n, l) in v {
            let Some(i) = f.params.iter().position(|p| p.0 == *n) else { return err(*l, format!("'{n}' is not a parameter")) };
            if !some.contains(&i) {
                return err(*l, format!("nothing can lead into '{n}': it is neither lent nor a slice"));
            }
            out.push(i)
        }
        return Ok(Some(out));
    }
    if !views(cx, &t.ret) {
        return Ok(Some(vec![]));
    }
    if some.len() > 1 {
        let n: Vec<&str> = some.iter().map(|i| f.params[*i].0.as_str()).collect();
        cx.mistake(Some(5), f.line, format!("'{}' has to say into which of {} it leads", f.name, n.join(", ")))
    }
    Ok(Some(some))
}
