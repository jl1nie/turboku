import Ku.EventPutTyped
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- Actual put cleanup carries its source value through clean/stands;
unlike ordinary doneE, this cleanup precedes the memory write. -/
def putCleanJ (gone : List (Nat × Bool)) (G : Judge.Got) : J Unit := do
  modify fun w => {w with gone}
  modify fun w => {w with held := [G.v]}
  gone.forM fun (x,m) => clean x m
  modify fun w => {w with held := []}
  stands G

def putPrepJ (c : Cx) (r : Found) : J Unit := do
  if ← isOwned r.ty then err "R2 what was there is lost"
  if arenaTy c.D r.ty then anew

def putWritesJ (r : Found) (G : Judge.Got) : J Unit := do
  let turn ← ofD (turns · r.ty)
  bringing [G.v] (for a in r.at_ do write a (.of turn) r.by_)

def putBaseJ (c : Cx) (p : Place) (r : Found) : J Judge.Base := do
  match p.root with
  | .var z =>
    if r.nodes == 1 && r.hops == 1 then
      let ms := (← get).f.marks
      return {loc := if (c.f.params ++ c.f.caught).contains z && !views c.D (← ty z) then .out z 1 else .node, young := ms.map (fun m => (m.var,m.young.contains (.var z))), sure := ms.filterMap fun m => if m.sure.contains z then some m.var else none}
    else return {}
  | _ => return {}

def putStoresJ (r : Found) (G : Judge.Got) (base : Judge.Base) : J Unit := do
  for a in r.at_ do store a G r.ty false (r.at_.length == 1 && a.way.isEmpty) base

def putMoreJ (p : Place) : J Unit := do
  if p.way.getLast? == some (.elem .last) then
    upd fun f => {f with more := some {p with way := p.way.dropLast}}

def putNestedJ (p : Place) (x : Nat) (gone : List (Nat × Bool)) : J Unit := do
  let c ← read
  let _known := (← get : W).f.nums
  let G ← hand x
  putCleanJ gone G
  let r ← find p
  putPrepJ c r
  putWritesJ r G
  let base ← putBaseJ c p r
  putStoresJ r G base
  putMoreJ p

theorem judge_bind_ite {α β : Type} {p : Prop} [Decidable p]
    {x y : J α} {f : α → J β} :
    ((if p then x else y) >>= f) = (if p then x >>= f else y >>= f) := by
  split <;> rfl

set_option maxHeartbeats 1000000 in
theorem put_nested_judge {node : Ku.Mean.Node} {p : Place} {x : Nat}
    (h : node.what = .put p x) (nested : p.way ≠ []) (l : List (Nat × Bool)) :
    Ku.Judge.does node (some l) = putNestedJ p x l := by
  unfold Ku.Judge.does putNestedJ putCleanJ putPrepJ putWritesJ putBaseJ putStoresJ putMoreJ
  rw [h]
  cases p with
  | mk root way =>
    cases way with
    | nil => exact (nested rfl).elim
    | cons y ys =>
      cases root <;>
      simp only [bind_assoc,judge_bind_ite,pure_bind] <;> rfl

def putHand (c : Cx) (w : W) (x : Nat) := hand x c w
def putCleanW (c : Cx) (w : W) (x : Nat) (gone : List (Nat × Bool)) :=
  (putCleanJ gone (putHand c w x).1 c (putHand c w x).2).2
def putFind (c : Cx) (w : W) (x : Nat) (gone : List (Nat × Bool)) (p : Place) :=
  find p false c (putCleanW c w x gone)
def putPrepW (c : Cx) (r : Found) (w : W) := (putPrepJ c r c w).2
def putWritesW (c : Cx) (r : Found) (G : Judge.Got) (w : W) := (putWritesJ r G c w).2
def putBaseW (c : Cx) (p : Place) (r : Found) (w : W) := (putBaseJ c p r c w)
def putStoresW (c : Cx) (r : Found) (G : Judge.Got) (b : Judge.Base) (w : W) :=
  (putStoresJ r G b c w).2
def putPost (c : Cx) (w : W) (x : Nat) (gone : List (Nat × Bool)) (p : Place) :=
  let r := (putFind c w x gone p).1
  let f := (putFind c w x gone p).2
  let G := (putHand c w x).1
  let fw := putWritesW c r G (putPrepW c r f)
  let b := putBaseW c p r fw
  (putMoreJ p c (putStoresW c r G b.1 b.2)).2

theorem put_after {c : Cx} {i : Nat} {w : W} {e : Ev} {p : Place} {x : Nat}
    (hj : (c.f.evs.getD i default).what = .put p x) (nested : p.way ≠ [])
    (gone : c.f.gone.map (·.getD i []) = some e.gone) :
    judgeAfter c i w = putPost c (reset w i) x e.gone p := by
  unfold judgeAfter
  rw [gone,put_nested_judge hj nested]
  rfl

theorem put_more_fact {p : Place} {c : Cx} {w : W}
    (last : p.way.getLast? = some (.elem .last)) :
    (putMoreJ p c w).2.f = {w.f with more := some {p with way := p.way.dropLast}} := by
  simp only [putMoreJ,last,beq_self_eq_true,ite_true]
  rfl

#print axioms put_nested_judge
#print axioms put_after
#print axioms put_more_fact
end Ku.Event.Revised
