import Ku.EventCore
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem either_judge {node : Ku.Mean.Node}
    (h : node.what = .either) (l : List (Nat × Bool)) :
    Ku.Judge.does node (some l) = cleanJ l := by
  unfold Ku.Judge.does cleanJ
  rw [h]
  funext c w
  rfl

/-- The event itself has no memory operation; the common cleanup and
successor induction hypotheses are the only remaining obligations. -/
theorem event_either {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St}
    {c : Cx} {g : Call} {w : W} {Q : Val × St → Prop}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .either)
    (hc : Cov g ρ st w.f)
    (hj : Ok c ((cleanJ e.gone c) w).2)
    (clean : CleanRule c rest g ρ st w e.gone)
    (guard : ∀ s, GuardRule ρ s e)
    (edge : ∀ g', EdgeRule rest k e g' ρ ((cleanJ e.gone c) w).2.f Q) :
    Safe (step pr rest n (.ev k i ρ) st) Q := by
  rw [step_ev hf he]
  simp only [evE, hw]
  exact done_cov hc hj clean guard edge (by intro p hp; rw [hw] at hp; cases hp)

#print axioms either_judge
#print axioms event_either
end Ku.Event
