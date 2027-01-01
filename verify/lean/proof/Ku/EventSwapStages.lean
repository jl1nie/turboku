import Ku.EventSwapTail
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 500000

def swapWhole (c : Cx) (p : Place) : Option Nat :=
  match p.root, p.way with
  | .var y, [] => if c.f.mine.getD y true then some y else none
  | _, _ => none

def swapTailJ (c : Cx) (old : Nat) (r : Found) (G was : Judge.Got) (whole : Option Nat) (gone : List (Nat × Bool)) : J Unit := do
  if arenaTy c.D r.ty then anew
  let turn ← ofD (turns · r.ty)
  match whole with
  | some y =>
    -- The mark that it had goes with what it had: what comes now is another one.
    if was.marks.contains y then renames y old
    bringing [was.v] (gets y G)
  | none =>
    bringing [G.v, was.v] (for a in r.at_ do write a (.of turn) r.by_)
    for a in r.at_ do store a G r.ty false (r.at_.length == 1 && a.way.isEmpty)
    -- A mark that lies in something is known by the variable that this is in; there may be others beside it.
    if ← ofD (marky · r.ty) then
      for a in r.at_ do match a.loc.mark with
        | none => err "R5 a mark is taken out of what nobody follows"
        | some y =>
          if !(← mine a.loc) then tell fun s => { s with swaps := un s.swaps [a.loc] }
          let was ← pure ((← get).f.marks.find? (·.var == y))
          if let some m := was then
            let m := { m with var := old }
            upd fun f => { f with marks := m :: (if a.way.isEmpty then f.marks.filter (·.var != y) else f.marks) }
          G.marks.forM fun n => renames n y
  gets old { was with marks := if whole.any was.marks.contains then [old] else was.marks }
  cleanJ gone

def swapWasWholeJ (p : Place) (G : Judge.Got) : J Judge.Got := do
  let held := (← get).held
  modify fun w => {w with held := held ++ [G.v]}
  let was ← take p true false
  modify fun w => {w with held := held}
  pure was

def swapWasWholeContJ (p : Place) (G : Judge.Got) (F : Judge.Got → J Unit) : J Unit := do
  let held := (← get).held
  modify fun w => {w with held := held ++ [G.v]}
  let was ← take p true false
  modify fun w => {w with held := held}
  F was

theorem swapWasWholeCont_eq (p : Place) (G : Judge.Got) (F : Judge.Got → J Unit) :
    swapWasWholeContJ p G F = (swapWasWholeJ p G >>= F) := by
  unfold swapWasWholeContJ swapWasWholeJ
  simp only [bind_assoc,pure_bind]

def swapContJ (old : Nat) (p : Place) (x : Nat) (gone : List (Nat × Bool)) : J Unit := do
  let c ← read
  let G ← hand x
  let r ← there p
  let whole := swapWhole c p
  let F := fun was => swapTailJ c old r G was whole gone
  match whole with
  | some _ => swapWasWholeContJ p G F
  | none => swapWasOtherContJ r F

theorem swap_cont_eq (old : Nat) (p : Place) (x : Nat) (gone : List (Nat × Bool)) :
    swapJ old p x gone = swapContJ old p x gone := by
  unfold swapJ swapContJ swapWhole swapWasWholeContJ swapWasOtherContJ swapTailJ
  rfl

def swapWasJ (p : Place) (r : Found) (G : Judge.Got) (whole : Option Nat) : J Judge.Got :=
  match whole with
  | some _ => swapWasWholeJ p G
  | none => swapWasOtherJ r

theorem swapJ_stages {c : Cx} {w : W} {old x : Nat} {p : Place}
    {gone : List (Nat × Bool)} :
    swapJ old p x gone c w =
      (let h := hand x c w
       let r := there p false c h.2
       let whole := swapWhole c p
       let was := swapWasJ p r.1 h.1 whole c r.2
       swapTailJ c old r.1 h.1 was.1 whole gone c was.2) := by
  rw [swap_cont_eq]
  change (match swapWhole c p with
    | some _ => swapWasWholeContJ p (hand x c w).1
        (fun was => swapTailJ c old (there p false c (hand x c w).2).1 (hand x c w).1 was (swapWhole c p) gone)
    | none => swapWasOtherContJ (there p false c (hand x c w).2).1
        (fun was => swapTailJ c old (there p false c (hand x c w).2).1 (hand x c w).1 was (swapWhole c p) gone)) c
          (there p false c (hand x c w).2).2 = _
  generalize eq : swapWhole c p = whole
  cases whole
  · rw [swapWasOtherCont_eq,swapWas_other_actual]
    rfl
  · rw [swapWasWholeCont_eq]
    rfl

#print axioms swapJ_stages
#print axioms swapWasWholeCont_eq
#print axioms swap_cont_eq
end Ku.Event.Revised
