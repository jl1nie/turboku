import Ku.EventPutCapturedLive
import Ku.EventSwap
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 400000

def swapJ (old : Nat) (p : Place) (x : Nat) (gone : List (Nat × Bool)) : J Unit := do
  let c ← read
  let g ← hand x
  let r ← there p
  -- A variable outside of a closure is a place like any other.
  let whole := match p.root, p.way with | .var y, [] => if c.f.mine.getD y true then some y else none | _, _ => none
  let was ← match whole with
    | some y => do
      -- What goes there may lead into what was there.
      let held := (← get).held
      modify fun w => { w with held := held ++ [g.v] }
      let was ← take p true false
      modify fun w => { w with held := held }
      pure was
    | none => do
      let mut loans : List Loan := []; let mut codes : List Nat := []
      for a in r.at_ do let (l, k) ← inLoc a.loc; loans := un loans l; codes := un codes k
      if ← ofD (shares · r.ty) then loans := un loans [loan (.node) (true)]
      fit r.ty { v := { has := .full, loans, codes }, young := ← ages r.via }
  if arenaTy c.D r.ty then anew
  let turn ← ofD (turns · r.ty)
  match whole with
  | some y =>
    -- The mark that it had goes with what it had: what comes now is another one.
    if was.marks.contains y then renames y old
    bringing [was.v] (gets y g)
  | none =>
    bringing [g.v, was.v] (for a in r.at_ do write a (.of turn) r.by_)
    for a in r.at_ do store a g r.ty false (r.at_.length == 1 && a.way.isEmpty)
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
          g.marks.forM fun n => renames n y
  gets old { was with marks := if whole.any was.marks.contains then [old] else was.marks }
  cleanJ gone

theorem swap_judge {node : Ku.Mean.Node} {old x : Nat} {p : Place}
    (hw : node.what = .swap old p x) (gone : List (Nat × Bool)) :
    Ku.Judge.does node (some gone) = swapJ old p x gone := by
  unfold Ku.Judge.does swapJ cleanJ
  rw [hw]
  rfl

#print axioms swap_judge
end Ku.Event.Revised
