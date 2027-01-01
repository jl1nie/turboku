import Ku.EventSwapWholeBind
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def swapRenamedW (c : Cx) (w : W) (y old : Nat) (was : Judge.Got) :=
  (swapWholeRenameJ y old was c w).2
def swapReplacedW (c : Cx) (w : W) (y old : Nat) (G was : Judge.Got) :=
  (swapWholeGetsJ y G was c (swapRenamedW c w y old was)).2
def swapWholeBoundW (c : Cx) (w : W) (y old : Nat) (G was : Judge.Got) :=
  (swapBindJ old was (some y) c (swapReplacedW c w y old G was)).2

theorem swapTail_whole_noarena {c : Cx} {old y : Nat} {r : Found} {G was : Judge.Got}
    {gone : List (Nat × Bool)} (ha : arenaTy c.D r.ty = false) (w : W) :
    swapTailJ c old r G was (some y) gone c w =
      cleanJ gone c (swapWholeBoundW c w y old G was) := by
  unfold swapTailJ swapWholeBoundW swapReplacedW swapRenamedW swapWholeRenameJ swapWholeGetsJ
  rw [swapBind_whole]
  unfold swapWholeOld
  simp only [ha,Bool.false_eq_true,ite_false,bind,ReaderT.bind,StateT.bind,ofD,read,readThe,
    MonadReaderOf.read,ReaderT.read,pure,ReaderT.pure,StateT.pure]
  by_cases h : was.marks.contains y = true <;>
    simp only [Option.any,h,Bool.false_eq_true,ite_true,ite_false,bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure] <;> rfl

def swapWasWholeW (c : Cx) (w : W) (x y : Nat) :=
  swapWasWholeJ ⟨.var y,[]⟩ (swapHandW c w x).1 c
    (swapThereW c w x ⟨.var y,[]⟩).2

def swapMidWholeW (c : Cx) (w : W) (old x y : Nat) :=
  swapWholeBoundW c (swapWasWholeW c w x y).2 y old (swapHandW c w x).1
    (swapWasWholeW c w x y).1

theorem swap_after_whole {c : Cx} {i : Nat} {w : W} {e : Ev} {old x y : Nat}
    (hj : (c.f.evs.getD i default).what = .swap old ⟨.var y,[]⟩ x)
    (gone : c.f.gone.map (·.getD i []) = some e.gone)
    (mine : c.f.mine.getD y true = true)
    (ha : arenaTy c.D (swapThereW c (reset w i) x ⟨.var y,[]⟩).1.ty = false) :
    judgeAfter c i w = (cleanJ e.gone c (swapMidWholeW c (reset w i) old x y)).2 := by
  unfold judgeAfter
  rw [gone,swap_judge hj]
  change (swapJ old ⟨.var y,[]⟩ x e.gone c (reset w i)).2 = _
  rw [swapJ_stages]
  have hwhole : swapWhole c ⟨.var y,[]⟩ = some y := by simp [swapWhole,mine]
  rw [hwhole]
  simp only [swapWasJ]
  unfold swapThereW swapHandW at ha
  rw [swapTail_whole_noarena ha]
  rfl

#print axioms swapTail_whole_noarena
#print axioms swap_after_whole
end Ku.Event.Revised
