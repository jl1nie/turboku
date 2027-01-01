import Ku.EventCarry
import Ku.EventCore
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem drop_judge {node : Ku.Mean.Node} {x : Nat}
    (h : node.what = .drop x) (l : List (Nat × Bool)) :
    Ku.Judge.does node (some l) = (do Ku.Judge.clean x true; cleanJ l) := by
  unfold Ku.Judge.does cleanJ
  rw [h]
  rfl

/-- G/H/I: executing one destructor (including its calls, marks and number
facts), before the ordinary cleanup list. Not an assumption about an event. -/
def DropRule (c : Cx) (rest : Rest) (g : Call) (ρ : Env)
    (st : St) (w : W) (x : Nat) : Prop :=
  Cov g ρ st w.f → Ok c ((Ku.Judge.clean x true c) w).2 →
    Safe (rest (.vars [(x, true)] ρ) st) fun (_, s) =>
      ∃ g', Cov g' ρ s ((Ku.Judge.clean x true c) w).2.f

theorem event_drop {pr : Prog} {rest : Rest} {n k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St}
    {c : Cx} {g : Call} {w : W} {Q : Val × St → Prop}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .drop x) (hc : Cov g ρ st w.f)
    (ok : Ok c ((Ku.Judge.clean x true c) w).2)
    (hj : Ok c ((cleanJ e.gone c) ((Ku.Judge.clean x true c) w).2).2)
    (one : DropRule c rest g ρ st w x)
    (clean : ∀ g' s, CleanRule c rest g' ρ s ((Ku.Judge.clean x true c) w).2 e.gone)
    (guard : ∀ s, GuardRule ρ s e)
    (edge : ∀ g', EdgeRule rest k e g' ρ ((cleanJ e.gone c) ((Ku.Judge.clean x true c) w).2).2.f Q) :
    Safe (step pr rest n (.ev k i ρ) st) Q := by
  rw [step_ev hf he]
  simp only [evE, hw]
  exact Safe.bind (one hc ok) fun (_, s) _ ⟨g', h⟩ =>
    done_cov h hj (clean g' s) guard edge (by intro p hp; rw [hw] at hp; cases hp)

#print axioms drop_judge
#print axioms event_drop
end Ku.Event

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem event_drop {pr : Prog} {rest : Rest} {n k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St}
    {c : Cx} {g : Call} {w w0 : W} {M : Form}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .drop x) (h : At c g ρ st w0.f)
    (ctx : c = M.cx k) (start : w0 = reset w i)
    (hjNode : (c.f.evs.getD i default).what = .drop x)
    (gone : c.f.gone.map (·.getD i []) = some e.gone)
    (ok : Ok c ((Ku.Judge.clean x true c) w0).2)
    (hj : Ok c ((cleanJ e.gone c) ((Ku.Judge.clean x true c) w0).2).2)
    (one : CarryCleanRule c rest g ρ st [(x,true)] w0.f ((Ku.Judge.clean x true c) w0).2 (fun _ _ => True))
    (clean : ∀ g' s, LocalCleanRule c rest g' ρ s ((Ku.Judge.clean x true c) w0).2 e.gone)
    (guard : GuardRule c ρ e (judgeAfter c i w).f)
    (selected : SelectedAtRule c i w ρ e)
    (edge : LocalEdgeRule M rest k i w g ρ) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  subst c
  subst w0
  rw [step_ev hf he]
  simp only [evE, hw]
  exact Safe.bind (one h trivial ok) fun (_, s) _ ⟨g',hg,ha,_⟩ =>
    done_cov_from hg ha hj (clean g' s) (by unfold judgeAfter; rw [gone,drop_judge hjNode]; rfl)
      guard selected edge (by intro p hp; rw [hw] at hp; cases hp)

#print axioms event_drop
end Ku.Event.Revised
