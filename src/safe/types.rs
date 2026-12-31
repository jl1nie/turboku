//! What a type says of its values. Nothing here looks at a program.
use crate::sema::{Cx, Ty, subst};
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
/// Whether this is a mark; gives its type.
pub(crate) fn mark(cx: &Cx, t: &Ty) -> Option<usize> {
    if let Ty::Struct(i, _) = t && cx.structs[*i].own && cx.structs[*i].room.is_some() { Some(*i) } else { None }
}
/// The type of the mark that is in it, if there is one.
pub(crate) fn has_mark(cx: &Cx, t: &Ty) -> Option<usize> {
    mark(cx, t).or_else(|| inside(cx, t).iter().find_map(|t| has_mark(cx, t)))
}
/// The same behind a reference by which another one can be put there.
pub(crate) fn lent_mark(cx: &Cx, t: &Ty) -> Option<usize> {
    has_mark(cx, if let Ty::Lent(t, true) = t { t } else { t })
}
/// Whether who gets such a value can put something else in the place of what is like this: by a reference, or by a
/// closure.
fn reaches(cx: &Cx, t: &Ty, is: fn(&Cx, &Ty) -> bool) -> bool {
    match t {
        Ty::Lent(t, true) | Ty::Slice(t, true) => is(cx, t) || reaches(cx, t, is),
        Ty::Clo(_) => true,
        Ty::Lent(_, false) | Ty::Slice(_, false) | Ty::Ptr(_) | Ty::Ref(_) | Ty::Fn(_) => false,
        Ty::U8 | Ty::I8 | Ty::U16 | Ty::I16 | Ty::U32 | Ty::I32 | Ty::Usize | Ty::Bool | Ty::Void | Ty::Arr(..) | Ty::Struct(..) | Ty::Enum(..) | Ty::List(..)
        | Ty::Param(_) | Ty::Var(_) => inside(cx, t).iter().any(|t| reaches(cx, t, is)),
    }
}
/// In the place of a mark.
pub(crate) fn sets_marks(cx: &Cx, t: &Ty) -> bool {
    reaches(cx, t, |cx, t| has_mark(cx, t).is_some())
}
/// In the place of a view, or of a `Shared`.
pub(crate) fn puts(cx: &Cx, t: &Ty) -> bool {
    reaches(cx, t, |cx, t| views(cx, t) || shares(cx, t))
}
/// Whether this is something that nodes are made of, or leads to one: what the functions are lent that give memory.
pub(crate) fn leads_to_arena(cx: &Cx, t: &Ty) -> bool {
    let is = |t: &Ty| cx.structs.iter().filter_map(|s| s.room.filter(|_| s.own)).any(|f| matches!(cx.sigs[f].params.first(), Some(Ty::Lent(a, _)) if **a == *t));
    is(t) || match t {
        Ty::Lent(t, _) | Ty::Slice(t, _) => leads_to_arena(cx, t),
        Ty::Clo(_) => true,
        _ => inside(cx, t).iter().any(|t| leads_to_arena(cx, t)),
    }
}
/// The functions that arenas are named by: who gives the memory that goes with a mark, and who takes it back.
pub(crate) fn rooms(cx: &Cx) -> BTreeSet<usize> {
    cx.structs.iter().filter(|s| s.own && s.room.is_some()).flat_map(|s| [s.room, s.drop]).flatten().collect()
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
pub(crate) fn room(cx: &Cx, node: usize) -> Option<usize> {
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
        cx.view(f.line, format!("'{}' has to say into which of {} it leads", f.name, n.join(", ")))
    }
    Ok(Some(some))
}
