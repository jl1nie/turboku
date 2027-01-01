import Ku.EventDrop
import Ku.EventPastControl
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- G/H: the explicit destructor uses the same Live contract as the
ordinary cleanup suffix; its judge action is clean x true. -/
def DropCoreRule (S : World) (c : Cx) (k : Nat) (rest : Rest) (g : Call) (ρ : Env)
    (st : St) (w : W) (x : Nat) (d : List Nat) : Prop :=
  AtCore c g ρ st w.f → Live S g k ρ st d → Ok c ((Ku.Judge.clean x true c) w).2 →
  Safe (rest (.vars [(x,true)] ρ) st) fun (_,s) =>
    ∃ g', Grown g g' ∧ AtCore c g' ρ s ((Ku.Judge.clean x true c) w).2.f ∧ Live S g' k ρ s d

theorem event_drop_core {pr : Prog} {rest : Rest} {n k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St}
    {c : Cx} {g : Call} {w w0 : W} {M : Form}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .drop x) (h : AtCore c g ρ st w0.f)
    (live : Live M.S g k ρ st (M.dead k i))
    (ctx : c = M.cx k) (start : w0 = reset w i)
    (hjNode : (c.f.evs.getD i default).what = .drop x)
    (gone : c.f.gone.map (·.getD i []) = some e.gone)
    (ok : Ok c ((Ku.Judge.clean x true c) w0).2)
    (hj : Ok c ((cleanJ e.gone c) ((Ku.Judge.clean x true c) w0).2).2)
    (one : DropCoreRule M.S c k rest g ρ st w0 x (M.dead k i))
    (clean : ∀ g' s, CoreCleanRule M.S c k rest g' ρ s ((Ku.Judge.clean x true c) w0).2 e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : CoreGuardRule c ρ e (judgeAfter c i w).f)
    (selected : CoreSelectedRule c i w ρ e)
    (edge : CoreEdgeRule M rest k i w g ρ) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  subst c
  subst w0
  rw [step_ev hf he]
  simp only [evE, hw]
  exact Safe.bind (one h live ok) fun (_, s) _ ⟨g',hg,ha,hl⟩ =>
    done_core_live_dead (w := w) (i := i) hg ha hl hj (clean g' s)
      (by unfold judgeAfter; rw [gone,drop_judge hjNode]; rfl)
      dead guard selected edge (by intro p hp; rw [hw] at hp; cases hp)

#print axioms event_drop_core
end Ku.Event.Revised
