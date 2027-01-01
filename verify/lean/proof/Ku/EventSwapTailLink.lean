import Ku.EventSwapStages
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem swapTail_other (c : Cx) (old : Nat) (r : Found) (G was : Judge.Got) (gone : List (Nat × Bool)) :
    swapTailJ c old r G was none gone = swapOtherTailJ c old r G was gone := rfl

/-- No arena reset is needed here. The marks step is isolated regardless
of whether it has work; a separate H rule can therefore cover it. -/
theorem swapOtherTail_noarena {c : Cx} {old : Nat} {r : Found} {G was : Judge.Got} {gone : List (Nat × Bool)}
    (ha : arenaTy c.D r.ty = false) (w : W) :
    swapOtherTailJ c old r G was gone c w =
      cleanJ gone c (swapBound c r G was w old) := by
  unfold swapOtherTailJ swapBound swapMarked swapStored swapWritten swapWritesJ swapStoresJ swapMarksJ
  rw [swapBind_other]
  simp only [ha,Bool.false_eq_true,ite_false,bind,ReaderT.bind,StateT.bind,ofD,read,readThe,
    MonadReaderOf.read,ReaderT.read,pure,ReaderT.pure,StateT.pure]
  by_cases hm : marky c.D r.ty = true <;> simp only [hm,ite_true,ite_false,ReaderT.bind,StateT.bind] <;> rfl

def swapHandW (c : Cx) (w : W) (x : Nat) := hand x c w
def swapThereW (c : Cx) (w : W) (x : Nat) (p : Place) :=
  there p false c (swapHandW c w x).2
def swapWasW (c : Cx) (w : W) (x : Nat) (p : Place) :=
  swapWasOtherJ (swapThereW c w x p).1 c (swapThereW c w x p).2
def swapMidW (c : Cx) (w : W) (old x : Nat) (p : Place) :=
  swapBound c (swapThereW c w x p).1 (swapHandW c w x).1
    (swapWasW c w x p).1 (swapWasW c w x p).2 old

theorem swap_after_other {c : Cx} {i : Nat} {w : W} {e : Ev} {old x : Nat} {p : Place}
    (hj : (c.f.evs.getD i default).what = .swap old p x)
    (gone : c.f.gone.map (·.getD i []) = some e.gone)
    (other : swapWhole c p = none)
    (ha : arenaTy c.D (swapThereW c (reset w i) x p).1.ty = false) :
    judgeAfter c i w = (cleanJ e.gone c (swapMidW c (reset w i) old x p)).2 := by
  unfold judgeAfter
  rw [gone,swap_judge hj]
  change (swapJ old p x e.gone c (reset w i)).2 = _
  rw [swapJ_stages,other]
  simp only [swapWasJ,swapTail_other]
  unfold swapThereW swapHandW at ha
  rw [swapOtherTail_noarena ha]
  rfl

#print axioms swapTail_other
#print axioms swapOtherTail_noarena
#print axioms swap_after_other
end Ku.Event.Revised
