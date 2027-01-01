import Ku.EventNicheMatch
import Ku.EventScope
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def nichePlaceUses (x : Nat) (p : Place) : Bool :=
  p.root == .var x || p.way.any (fun | .elem (.var y _) => x == y | _ => false)

def nicheNumUses (x : Nat) : NumE → Bool
  | .at_ p | .len p => nichePlaceUses x p
  | .bin _ a b => nicheNumUses x a || nicheNumUses x b
  | .cut _ _ a => nicheNumUses x a
  | _ => false

def nichePartUses (x : Nat) : Part → Bool
  | .num n => nicheNumUses x n
  | .take p _ | .lend p .. => nichePlaceUses x p
  | _ => false

def nicheEventUses (x : Nat) (e : Mean.Node) : Bool :=
  (match e.what with
    | .def_ _ how ps => ps.any (nichePartUses x) ||
        (match how with | .clo _ ys => ys.contains x | _ => false)
    | .put p y | .fill p y | .swap _ p y => nichePlaceUses x p || x == y
    | .look p _ | .aim p | .tag p => nichePlaceUses x p
    | .change p n => nichePlaceUses x p || nicheNumUses x n
    | .check a b .. => nicheNumUses x a || nicheNumUses x b
    | .size y n => x == y || nicheNumUses x n
    | .open_ p ns _ => nichePlaceUses x p || ns.any (fun (_,q) => nichePartUses x q)
    | .call _ who args => args.contains x || (match who with | .val y => x == y | _ => false)
    | .drop y => x == y
    | .end_ l | .turn l | .fail l => l.contains x
    | .ret y => y == some x
    | _ => false) ||
  match e.by_ with
    | .when l _ n => l.any (fun (y,_) => x == y) || nicheNumUses x n
    | _ => false

def nicheResets (x : Nat) (e : Mean.Node) : Bool :=
  match e.what with | .begin_ y _ | .def_ y .. => x == y | _ => false

-- Conservative checked exploration of the false side, ending before
-- a subsequent binding. Even a read in the rebinding RHS is rejected.
def nicheFalseSafe (f : FunI) (x start : Nat) : Bool :=
  let next (i : Nat) := let e := f.evs.getD i default
    if nicheResets x e then [] else e.to
  let xs := scopeClose f.evs.size next f.evs.size [start]
  closedScope f.evs.size [start] next xs &&
    xs.all (fun i => !nicheEventUses x (f.evs.getD i default))

def nicheShapeWorld (p : Loaded) : World :=
  let f (k : Nat) := p.fs.getD k default
  let ty (k x : Nat) := (f k).types.getD x .void
  { D := p.D, ty, params := fun k => (f k).params.map (ty k),
    ret := fun k => ((f k).sig.map (·.ret)).getD .void,
    globs := p.case.pr.globs.length, glob := fun g => (p.D.globals.getD (g-1) default).ty }

/-- Replace exactly an adjacent def-bare/look-positive pair. The Some
branch uses open rather than an uncached second read: St.find reuses
the requested tag location even through .to/field/index. Both old
indices are preserved; no unrelated CFG edge is redirected. -/
def nichePair (S : World) (k : Nat) (f : FunI) (i : Nat) : Option (Nat × Mean.Node × Mean.Node) := do
  let e ← f.evs[i]?
  let .def_ x (.bare tag) [.take p false] := e.what | none
  let [j] := e.to | none
  let q ← f.evs[j]?
  let .look place true := q.what | none
  let [yes,no] := q.to | none
  let .when [(y,true)] true _ := q.by_ | none
  if x != y || place != ⟨.var x,[]⟩ || i == j || yes == i || no == i ||
      (List.range f.evs.size).filter (fun n => (f.evs.getD n default).to.contains j) != [i] ||
      !nicheFalseSafe f x no then none else do
    let (u,false,_) ← Shape.place S k p | none
    let t := S.ty k x
    if !nicheDestination t || S.D.moves u || S.D.niche u != some tag ||
        ! (match Shape.variant S tag u with | some [v] => same v t | _ => false) then none else do
      let field := {p with way := p.way ++ [.in_ tag 0 none]}
      if Shape.part S k t (.take field false) then
        some (j,{ e with what := .tag p, to := [j,no], by_ := .tag [[tag]], extra := false },
          { q with what := .open_ p [(x,.take field false)] false, to := [yes], by_ := .any, extra := false })
      else none

def nicheEvents (S : World) (k : Nat) (f : FunI) : Array Mean.Node :=
  (List.range f.evs.size).foldl (fun es i =>
    match nichePair S k f i with
    | some (j,e,q) => (es.setIfInBounds i e).setIfInBounds j q
    | none => es) f.evs

def normalizeBareEvents (p : Loaded) : Loaded :=
  let S := nicheShapeWorld p
  {p with fs := p.fs.mapIdx (fun k f => {f with evs := nicheEvents S k f})}

def loadNicheEventCandidate (c : String) (mode : Nat) : Except String Loaded := do
  let p ← load c mode
  return if mode == 1 then normalizeBareEvents p else p

theorem niche_false_no_use {f : FunI} {x start i : Nat}
    (check : nicheFalseSafe f x start = true)
    (reachable : ScopeReach [start] (fun j =>
      let e := f.evs.getD j default
      if nicheResets x e then [] else e.to) i) :
    nicheEventUses x (f.evs.getD i default) = false := by
  unfold nicheFalseSafe at check
  simp only [Bool.and_eq_true,List.all_eq_true] at check
  have member := scope_reachable check.1 reachable
  simpa using check.2 i member

theorem niche_false_no_use_before_reset {f : FunI} {x start : Nat}
    (check : nicheFalseSafe f x start = true) :
    ∀ i, ScopeReach [start] (fun j => let e := f.evs.getD j default
          if nicheResets x e then [] else e.to) i →
      nicheEventUses x (f.evs.getD i default) = false :=
  fun _ hr => niche_false_no_use check hr

theorem niche_pair_checked {S : World} {k : Nat} {f : FunI} {i j : Nat}
    {e q : Mean.Node} (h : nichePair S k f i = some (j,e,q)) :
    ∃ x tag p yes no,
      (f.evs.getD i default).what = .def_ x (.bare tag) [.take p false] ∧
      e.what = .tag p ∧ e.to = [j,no] ∧
      q.what = .open_ p [(x,.take {p with way := p.way ++ [.in_ tag 0 none]} false)] false ∧
      q.to = [yes] ∧ nicheFalseSafe f x no = true := by
  unfold nichePair at h
  simp only [bind,Option.bind_eq_some_iff] at h
  obtain ⟨old,ho,h⟩ := h
  split at h
  · rename_i x tag p he
    split at h
    · rename_i next ht
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨look,hl,h⟩ := h
      split at h
      · split at h
        · split at h
          · split at h
            · simp at h
            · rename_i checked
              simp only [Option.bind_eq_some_iff] at h
              obtain ⟨z,hz,h⟩ := h
              split at h
              · split at h
                · simp at h
                  obtain ⟨_,_,rfl,rfl,rfl⟩ := h
                  simp at checked
                  refine ⟨x,tag,p,_,_,?_,rfl,rfl,rfl,rfl,?_⟩
                  · simpa [ho] using he
                  · exact checked.2
                · simp_all
              · simp at h
          · simp at h
        · simp at h
      · simp at h
    · simp at h
  · simp at h

#print axioms niche_pair_checked
#print axioms niche_false_no_use
#print axioms niche_false_no_use_before_reset
end Ku.Event.Revised
