import Ku.EventCore
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem join_judge {node : Ku.Mean.Node}
    (h : node.what = .join) (l : List (Nat × Bool)) :
    Ku.Judge.does node (some l) = cleanJ l := by
  unfold Ku.Judge.does cleanJ
  rw [h]
  funext c w
  rfl

/-- The event itself has no memory operation; the common cleanup and
successor induction hypotheses are the only remaining obligations. -/
theorem event_join {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St}
    {c : Cx} {g : Call} {w : W} {Q : Val × St → Prop}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .join)
    (hc : Cov g ρ st w.f)
    (hj : Ok c ((cleanJ e.gone c) w).2)
    (clean : CleanRule c rest g ρ st w e.gone)
    (guard : ∀ s, GuardRule ρ s e)
    (edge : ∀ g', EdgeRule rest k e g' ρ ((cleanJ e.gone c) w).2.f Q) :
    Safe (step pr rest n (.ev k i ρ) st) Q := by
  rw [step_ev hf he]
  simp only [evE, hw]
  exact done_cov hc hj clean guard edge (by intro p hp; rw [hw] at hp; cases hp)

#print axioms join_judge
#print axioms event_join
end Ku.Event

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def reset (w : W) (i : Nat) : W := { w with gone := [], ends := false, now := i }

theorem join_after {c : Cx} {i : Nat} {w : W} {e : Ev}
    (hj : (c.f.evs.getD i default).what = .join)
    (gone : c.f.gone.map (·.getD i []) = some e.gone) :
    judgeAfter c i w = ((cleanJ e.gone c) (reset w i)).2 := by
  unfold judgeAfter reset
  rw [gone,join_judge hj]
  rfl

/-- Unlike the first trial, no arbitrary-state guard or all-successors Cov
is required. Actual flow edges and the IH determine the result. -/
theorem event_join {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {M : Form} {g : Call} {w : W}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .join) (hj : ( (M.cx k).f.evs.getD i default).what = .join)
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
  exact done_cov (w := w) (w0 := reset w i) (i := i) h ok clean (congrArg W.f (join_after hj gone).symm)
    guard selected edge (by intro p hp; rw [hw] at hp; cases hp)

#print axioms join_after
#print axioms event_join
end Ku.Event.Revised

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- A complete unconditional join case at the reviewed interface. LocalEdgeRule
is derived, rather than assumed, from the induction hypothesis. -/
theorem join_any_of_IH {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {M : Form} {g : Call} {w : W}
    {I : Theorems.Inv}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .join) (hj : ((M.cx k).f.evs.getD i default).what = .join)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : At (M.cx k) g ρ st w.f)
    (ok : Ok (M.cx k) ((cleanJ e.gone (M.cx k)) (reset w i)).2)
    (clean : LocalCleanRule (M.cx k) rest g ρ st (reset w i) e.gone)
    (hb : e.by_ = .any) (hjb : ((M.cx k).f.evs.getD i default).by_ = .any)
    (ht : ((M.cx k).f.evs.getD i default).to = e.to)
    (active : (judgeAfter (M.cx k) i w).ends = false)
    (hI : I.does rest)
    (pre : ∀ k i ρ st, M.localPre k i ρ st → I.Pre (.ev k i ρ) st)
    (post : ∀ k i ρ st v st', I.Post (.ev k i ρ) st v st' → M.localPost k i ρ st v st')
    (flow : EdgeFacts M k i w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  refine event_join hf he hw hj gone h ok clean ?_
    (selected_any_at hb hjb ht active) (local_edge_of hI pre post flow)
  intro _ _ _ l all ne h
  rw [hb] at h
  cases h
#print axioms join_any_of_IH
end Ku.Event.Revised
