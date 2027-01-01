import Ku.EventPutWholeJudge
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 200000

def wholePutPost (c : Cx) (w : W) (y x : Nat) (l : List (Nat × Bool)) :=
  (wholePutTail c w.f.nums y x (putHand c w x).1 c (putCleanW c w x l)).2

theorem whole_run_generic (c : Cx) (w : W) (m : J Judge.Got)
    (clean : Judge.Got → J Unit) (tail : Cx → Num.State → Judge.Got → J Unit) :
    ((do
      let c ← read
      let known := (← get : W).f.nums
      let G ← m
      clean G
      tail c known G) c w).2 =
      (tail c w.f.nums (m c w).1 c (clean (m c w).1 c (m c w).2).2).2 := by
  rfl

theorem whole_put_run {c : Cx} {w : W} {y x : Nat} {l : List (Nat × Bool)} :
    (wholePutJ y x l c w).2 = wholePutPost c w y x l :=
  whole_run_generic c w (hand x) (putCleanJ l) (fun c n G => wholePutTail c n y x G)

theorem put_whole_after {c : Cx} {i : Nat} {w : W} {e : Ev} {y x : Nat}
    (hj : (c.f.evs.getD i default).what = .put ⟨.var y,[]⟩ x)
    (gone : c.f.gone.map (·.getD i []) = some e.gone) :
    judgeAfter c i w = wholePutPost c (reset w i) y x e.gone := by
  unfold judgeAfter
  rw [gone,put_whole_judge hj]
  exact whole_put_run

#print axioms whole_put_run
#print axioms put_whole_after
end Ku.Event.Revised
