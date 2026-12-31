//! What a type says of its values. Nothing here looks at a program.
use crate::sema::{Cx, Ty, subst};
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
/// Whether there is an enum in it, or where it leads, that carries values: another variant, and they are something else.
pub(crate) fn turns(cx: &Cx, t: &Ty) -> bool {
    if let Ty::Enum(i, _) = t {
        cx.enums[*i].variants.iter().any(|v| !v.1.is_empty())
    } else if let Ty::Slice(t, _) | Ty::Lent(t, _) = t {
        turns(cx, t)
    } else {
        inside(cx, t).iter().any(|t| turns(cx, t))
    }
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
/// Whether this is a mark; gives its type.
pub(crate) fn mark(cx: &Cx, t: &Ty) -> Option<usize> {
    if let Ty::Struct(i, _) = t && cx.structs[*i].own && cx.structs[*i].room.is_some() { Some(*i) } else { None }
}
/// A type of nodes: even for structs, odd for enums.
fn node_of(t: &Ty) -> Option<usize> {
    if let Ty::Struct(i, _) = t { Some(i * 2) } else if let Ty::Enum(i, _) = t { Some(i * 2 + 1) } else { None }
}
fn room(cx: &Cx, node: usize) -> Option<usize> {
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
pub(crate) fn givers(cx: &Cx, node: usize) -> Vec<usize> {
    fn go(cx: &Cx, t: &Ty, seen: &mut Vec<Ty>, out: &mut BTreeSet<usize>) {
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
    let none = std::rc::Rc::new(vec![]);
    go(cx, &if node.is_multiple_of(2) { Ty::Struct(node / 2, none) } else { Ty::Enum(node / 2, none) }, &mut vec![], &mut out);
    out.into_iter().collect()
}
