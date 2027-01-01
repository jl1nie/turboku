import Ku.EventSwapGhostLive
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2000000

/-- Whole swap forces a take, even for a type for which ordinary hand
would copy. The metadata calculation is the same; only moveOut and
mark transfer are unconditional. -/
def swapTakeEval (c : Cx) (w : W) (x : Nat) : Judge.Got × W :=
  let s := (handMeta c w x).2
  let G := handRawGot c w x
  let marks := s.f.marks.filterMap fun m => if m.var == x then some x else none
  let s := (moveOut x false c s).2
  ({fitG c.D (handTy c x) G with marks},s)

theorem swapTake_eval (c : Cx) (w : W) (x : Nat) :
    take ⟨.var x,[]⟩ true false c w = swapTakeEval c w x := by
  unfold take isOwned ofD swapTakeEval handRawGot handMeta handRead handMetaNeeded handTy
  simp [bind, ReaderT.bind, StateT.bind, read, pure, ReaderT.pure, StateT.pure,
    readThe, MonadReaderOf.read, ReaderT.read]
  generalize hthere : there ⟨.var x,[]⟩ false c w = rw
  obtain ⟨r,w'⟩ := rw
  have hr : r = bareVar c x := by rw [← there_bare c w x,hthere]
  subst r
  simp [bareVar, handRawVF, handTy, bind,
    pure, read, readThe, MonadReaderOf.read, ReaderT.read, fit, ages]
  by_cases hm : (views c.D (c.f.types[x]?.getD .void) = true ∨
      shares c.D (c.f.types[x]?.getD .void) = true) ∨ fns c.D (c.f.types[x]?.getD .void) = true
  · simp only [hm,ite_true]
    simp [bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure]
    generalize hin : inLoc (.var x) c w' = z
    obtain ⟨⟨ls,cs⟩,w1⟩ := z
    simp only
    by_cases hs : shares c.D (c.f.types[x]?.getD .void) = true <;>
      by_cases ho : c.D.own (c.f.types[x]?.getD .void) = true <;>
      by_cases hc : c.D.solo (c.f.types[x]?.getD .void) = true ∨
        fns c.D (c.f.types[x]?.getD .void) = true <;>
      simp [hs,ho,hc,bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure,
        show (get : J W) c w1 = (w1,w1) from rfl,un] <;> try rfl
  · simp only [hm,ite_false]
    have hs : shares c.D (c.f.types[x]?.getD .void) = false := by
      cases he : shares c.D (c.f.types[x]?.getD .void) <;> simp_all
    have hf : fns c.D (c.f.types[x]?.getD .void) = false := by
      cases he : fns c.D (c.f.types[x]?.getD .void) <;> simp_all
    by_cases ho : c.D.own (c.f.types[x]?.getD .void) = true <;>
      by_cases hc : c.D.solo (c.f.types[x]?.getD .void) = true <;>
      simp [hs,hf,ho,hc,bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure,
        show (get : J W) c w' = (w',w') from rfl,un] <;> try rfl

theorem swapTake_value (c : Cx) (w : W) (x : Nat) :
    (take ⟨.var x,[]⟩ true false c w).1.v = (hand x c w).1.v := by
  rw [swapTake_eval,hand_value_eq]
  rfl

theorem swapTake_state (c : Cx) (w : W) (x : Nat) :
    (take ⟨.var x,[]⟩ true false c w).2 = (moveOut x false c (handMeta c w x).2).2 := by
  rw [swapTake_eval]; rfl

theorem swapTake_hand_ok {c : Cx} {w : W} {x : Nat}
    (ok : Ok c (take ⟨.var x,[]⟩ true false c w).2) :
    Ok c (hand x c w).2 := by
  rw [swapTake_state] at ok
  rw [hand_state_eq]
  split
  · exact ok
  · exact (tri_moveOut (c := c) (f := (handMeta c w x).2.f)
      (H := (handMeta c w x).2.held) (x := x) (over := false)).mono _ ok

#print axioms swapTake_eval
#print axioms swapTake_value
#print axioms swapTake_state
#print axioms swapTake_hand_ok
end Ku.Event.Revised
