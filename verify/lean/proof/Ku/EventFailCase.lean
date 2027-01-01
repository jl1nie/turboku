import Ku.EventEndFrame
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem event_fail {pr : Prog} {rest : Rest} {fuel k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {l : List Nat}
    {c : Cx} {g : Call} {w : W} {Q : Val × St → Prop}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .fail l)
    (hc : Cov g ρ st w.f)
    (okClean : Ok c ((cleanJ e.gone c) w).2)
    (okEnds : Ok c ((endsJ l e.gone c) w).2)
    (clean : CleanRule c rest g ρ st w e.gone)
    (rules : ∀ g' s, EndRules c g' ρ l s ((cleanJ e.gone c) w).2)
    (guard : ∀ s, GuardRule ρ s e)
    (edge : ∀ g', EdgeRule rest k e g' ρ ((endsJ l e.gone c) w).2.f Q) :
    Safe (step pr rest fuel (.ev k i ρ) st) Q :=
  event_ends hf he (Or.inr (Or.inr hw)) hc okClean okEnds clean rules guard edge

#print axioms event_fail
end Ku.Event

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
theorem fail_after {c : Cx} {i : Nat} {w : W} {e : Ev} {l : List Nat}
    (hj : (c.f.evs.getD i default).what = .fail l)
    (gone : c.f.gone.map (·.getD i []) = some e.gone) :
    judgeAfter c i w = ((endsJ l e.gone c) (reset w i)).2 := by
  unfold judgeAfter reset
  rw [gone,fail_judge hj]
  rfl

theorem event_fail {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {M : Form} {g : Call} {w : W} {l : List Nat}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .fail l) (hj : ((M.cx k).f.evs.getD i default).what = .fail l)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : At (M.cx k) g ρ st w.f)
    (ok : Ok (M.cx k) ((cleanJ e.gone (M.cx k)) (reset w i)).2)
    (okEnd : Ok (M.cx k) (judgeAfter (M.cx k) i w))
    (clean : LocalCleanRule (M.cx k) rest g ρ st (reset w i) e.gone)
    (rules : ∀ g' s, Grown g g' → At (M.cx k) g' ρ s ((cleanJ e.gone (M.cx k)) (reset w i)).2.f →
      EndRules (M.cx k) g' ρ l s ((cleanJ e.gone (M.cx k)) (reset w i)).2)
    (local_ : ∀ g', Grown g g' → EndLocal g' ρ l)
    (guard : GuardRule (M.cx k) ρ e (judgeAfter (M.cx k) i w).f)
    (selected : SelectedAtRule (M.cx k) i w ρ e)
    (edge : LocalEdgeRule M rest k i w g ρ) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [end_machine hf he (Or.inr (Or.inr hw))]
  refine Safe.bind (clean h ok) fun (_,s) _ ⟨g',hg,ha⟩ => ?_
  have eq := (fail_after (e := e) (w := w) hj gone).trans (endsJ_fact (M.cx k) (reset w i) l e.gone)
  have hh := ends_at ha (eq ▸ okEnd) (rules g' s hg ha) (local_ g' hg)
  exact on_cov hg (congrArg W.f eq.symm ▸ hh) guard selected edge
    (by intro p hp; rw [hw] at hp; cases hp)

#print axioms fail_after
#print axioms event_fail
end Ku.Event.Revised
