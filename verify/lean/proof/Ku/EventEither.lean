import Ku.EventJoin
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

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem either_after {c : Cx} {i : Nat} {w : W} {e : Ev}
    (hj : (c.f.evs.getD i default).what = .either)
    (gone : c.f.gone.map (·.getD i []) = some e.gone) :
    judgeAfter c i w = ((cleanJ e.gone c) (reset w i)).2 := by
  unfold judgeAfter reset
  rw [gone,either_judge hj]
  rfl

/-- Unlike the first trial, no arbitrary-state guard or all-successors Cov
is required. Actual flow edges and the IH determine the result. -/
theorem event_either {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {M : Form} {g : Call} {w : W}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .either) (hj : ( (M.cx k).f.evs.getD i default).what = .either)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : At (M.cx k) g ρ st w.f)
    (ok : Ok (M.cx k) ((cleanJ e.gone (M.cx k)) (reset w i)).2)
    (clean : LocalCleanRule (M.cx k) rest g ρ st (reset w i) e.gone)
    (guard : GuardRule (M.cx k) ρ e (judgeAfter (M.cx k) i w).f)
    (selected : SelectedAtRule (M.cx k) i w ρ e)
    (edge : LocalEdgeRule M rest k i w g ρ) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [step_ev hf he]
  simp only [evE,hw]
  exact done_cov (w := w) (w0 := reset w i) (i := i) h ok clean (congrArg W.f (either_after hj gone).symm)
    guard selected edge (by intro p hp; rw [hw] at hp; cases hp)

#print axioms either_after
#print axioms event_either
end Ku.Event.Revised
