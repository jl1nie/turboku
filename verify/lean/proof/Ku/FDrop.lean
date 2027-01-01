import Ku.EventFInduction
import Ku.EventJoin

/-! # `drop`: what has an owner is let go of -/

namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem drop_judge {node : Ku.Mean.Node} {x : Nat}
    (h : node.what = .drop x) (l : List (Nat × Bool)) :
    Ku.Judge.does node (some l) = (do Ku.Judge.clean x true; cleanJ l) := by
  unfold Ku.Judge.does cleanJ
  rw [h]
  rfl

end Ku.Event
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

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000

structure DropSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  x : Nat
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .drop x
  hjNode : ((B.M.cx k).f.evs.getD i default).what = .drop x
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  ok : Ok (B.M.cx k) ((Ku.Judge.clean x true (B.M.cx k)) (reset w i)).2
  hj : Ok (B.M.cx k) ((cleanJ e.gone (B.M.cx k)) ((Ku.Judge.clean x true (B.M.cx k)) (reset w i)).2).2
  one : DropCoreRule B.M.S (B.M.cx k) k rest g ρ st (reset w i) x (B.M.dead k i)
  clean : ∀ g' s, CoreCleanRule B.M.S (B.M.cx k) k rest g' ρ s ((Ku.Judge.clean x true (B.M.cx k)) (reset w i)).2 e.gone (B.M.dead k i)
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : CoreGuardRule (B.M.cx k) ρ e (judgeAfter (B.M.cx k) i w).f
  selected : CoreSelectedRule (B.M.cx k) i w ρ e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem drop_name_event {B : ScopedBoundary} {pr : Prog} (steady : Steady B pr)
    (sites : EventSites B pr .drop (DropSite B pr)) : B.Keeps pr .drop := by
  apply site_name_event steady sites
  intro rest n k i ρ st g w ih ent scope h site
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge := scoped_core_edge ih ent scope site.facts site.next (g := g) (ρ := ρ)
  exact event_drop_core (w := w) (w0 := reset w i) site.hf site.he site.hw ha h.2.1 rfl rfl site.hjNode site.gone
    site.ok site.hj site.one site.clean site.dead site.guard site.selected edge

end Ku.Event.Revised
