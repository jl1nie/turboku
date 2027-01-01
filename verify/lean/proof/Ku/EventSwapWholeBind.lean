import Ku.EventSwapWholeSet
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def swapWholeOld (y old : Nat) (was : Judge.Got) : Judge.Got :=
  {was with marks := if was.marks.contains y then [old] else was.marks}

theorem swapBind_whole (y old : Nat) (was : Judge.Got) :
    swapBindJ old was (some y) = gets old (swapWholeOld y old was) := rfl

theorem swap_bind_whole {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {d : List Nat} {y old : Nat} {w : W}
    {u : Val} {was : Judge.Got}
    (at_ : AtMore c g ρ st w.f) (live : Live S g k ρ st d)
    (more : w.f.more = none)
    (fit : Fits g.S false g.T u (g.S.ty k old))
    (ready : ScalarReady (g.S.ty k old) u)
    (world : g.S.ty k old = handTy c old)
    (said : Said g ρ st u (handTy c old) was.v) (full : was.v.has = .full)
    (rule : AssignDeadRule c g k ρ st w old u (swapWholeOld y old was) d)
    (ok : Ok c (swapBindJ old was (some y) c w).2) :
    Safe (Base.set st ρ old u) fun (s,r) =>
      ∃ g', Grown g g' ∧ s.var r old = .ok u ∧
        AtMore c g' r s (swapBindJ old was (some y) c w).2.f ∧
        Live S g' k r s d := by
  rw [swapBind_whole] at ok ⊢
  have hm : (gets old (swapWholeOld y old was) c w).2.f.more = none := by
    rw [gets_more_fact ok]; unfold getsMore; split <;> simp [more]
  exact (assign_dead (G := swapWholeOld y old was) at_.toAt live fit ready world said full rule ok).map
    fun (s,r) ⟨g',grow,read,after,hl⟩ => ⟨g',grow,read,AtMore.no_more after hm,hl⟩

#print axioms swap_bind_whole
end Ku.Event.Revised
