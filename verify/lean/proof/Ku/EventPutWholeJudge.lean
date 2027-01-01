import Ku.EventPutWholeRest
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 200000

def wholePutJ (y x : Nat) (l : List (Nat × Bool)) : J Unit := do
  let c ← read
  let known := (← get).f.nums
  let G ← hand x
  putCleanJ l G
  wholePutTail c known y x G

theorem put_whole_judge {node : Ku.Mean.Node} {y x : Nat}
    (h : node.what = .put ⟨.var y,[]⟩ x) (l : List (Nat × Bool)) :
    Ku.Judge.does node (some l) = wholePutJ y x l := by
  unfold Ku.Judge.does wholePutJ putCleanJ wholePutTail wholePutRest
  rw [h]
  rfl

#print axioms put_whole_judge
end Ku.Event.Revised
