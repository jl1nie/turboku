import Ku.EventFInduction
import Ku.EventJoin

/-! # `join`, `either`, `head`, `out`, `point`: where ways part and meet -/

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

end Ku.Event
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem join_after {c : Cx} {i : Nat} {w : W} {e : Ev}
    (hj : (c.f.evs.getD i default).what = .join)
    (gone : c.f.gone.map (·.getD i []) = some e.gone) :
    judgeAfter c i w = ((cleanJ e.gone c) (reset w i)).2 := by
  unfold judgeAfter reset
  rw [gone,join_judge hj]
  rfl

end Ku.Event.Revised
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

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- The actual join event under the revised common boundary. -/
theorem event_join_core {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {M : Form} {g : Call} {w : W}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .join) (hj : ((M.cx k).f.evs.getD i default).what = .join)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (ok : Ok (M.cx k) ((cleanJ e.gone (M.cx k)) (reset w i)).2)
    (clean : CoreCleanRule M.S (M.cx k) k rest g ρ st (reset w i) e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : CoreGuardRule (M.cx k) ρ e (judgeAfter (M.cx k) i w).f)
    (selected : CoreSelectedRule (M.cx k) i w ρ e)
    (edge : CoreEdgeRule M rest k i w g ρ) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [step_ev hf he]
  simp only [evE,hw]
  exact done_core_live_dead (w := w) (mid := reset w i) (i := i) (Grown.refl _) h live ok clean
    (congrArg W.f (join_after hj gone).symm) dead guard selected edge
    (by intro p hp; rw [hw] at hp; cases hp)

/-- The actual either event under the revised common boundary. -/
theorem event_either_core {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {M : Form} {g : Call} {w : W}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .either) (hj : ((M.cx k).f.evs.getD i default).what = .either)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (ok : Ok (M.cx k) ((cleanJ e.gone (M.cx k)) (reset w i)).2)
    (clean : CoreCleanRule M.S (M.cx k) k rest g ρ st (reset w i) e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : CoreGuardRule (M.cx k) ρ e (judgeAfter (M.cx k) i w).f)
    (selected : CoreSelectedRule (M.cx k) i w ρ e)
    (edge : CoreEdgeRule M rest k i w g ρ) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [step_ev hf he]
  simp only [evE,hw]
  exact done_core_live_dead (w := w) (mid := reset w i) (i := i) (Grown.refl _) h live ok clean
    (congrArg W.f (either_after hj gone).symm) dead guard selected edge
    (by intro p hp; rw [hw] at hp; cases hp)

end Ku.Event.Revised
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem head_judge {node : Ku.Mean.Node}
    (h : node.what = .head) (l : List (Nat × Bool)) :
    Ku.Judge.does node (some l) = cleanJ l := by
  unfold Ku.Judge.does cleanJ
  rw [h]
  funext c w
  rfl

end Ku.Event
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem head_after {c : Cx} {i : Nat} {w : W} {e : Ev}
    (hj : (c.f.evs.getD i default).what = .head)
    (gone : c.f.gone.map (·.getD i []) = some e.gone) :
    judgeAfter c i w = ((cleanJ e.gone c) (reset w i)).2 := by
  unfold judgeAfter reset
  rw [gone,head_judge hj]
  rfl

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem event_head_core {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {M : Form} {g : Call} {w : W}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .head) (hj : ((M.cx k).f.evs.getD i default).what = .head)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (ok : Ok (M.cx k) ((cleanJ e.gone (M.cx k)) (reset w i)).2)
    (clean : CoreCleanRule M.S (M.cx k) k rest g ρ st (reset w i) e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : CoreGuardRule (M.cx k) ρ e (judgeAfter (M.cx k) i w).f)
    (selected : CoreSelectedRule (M.cx k) i w ρ e)
    (edge : CoreEdgeRule M rest k i w g ρ) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [step_ev hf he]
  simp only [evE,hw]
  exact done_core_live_dead (w := w) (mid := reset w i) (i := i) (Grown.refl _) h live ok clean (congrArg W.f (head_after hj gone).symm)
    dead guard selected edge (by intro p hp; rw [hw] at hp; cases hp)

end Ku.Event.Revised
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem out_judge {node : Ku.Mean.Node}
    (h : node.what = .out) (l : List (Nat × Bool)) :
    Ku.Judge.does node (some l) = cleanJ l := by
  unfold Ku.Judge.does cleanJ
  rw [h]
  funext c w
  rfl

end Ku.Event
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem out_after {c : Cx} {i : Nat} {w : W} {e : Ev}
    (hj : (c.f.evs.getD i default).what = .out)
    (gone : c.f.gone.map (·.getD i []) = some e.gone) :
    judgeAfter c i w = ((cleanJ e.gone c) (reset w i)).2 := by
  unfold judgeAfter reset
  rw [gone,out_judge hj]
  rfl

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem event_out_core {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {M : Form} {g : Call} {w : W}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .out) (hj : ((M.cx k).f.evs.getD i default).what = .out)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (ok : Ok (M.cx k) ((cleanJ e.gone (M.cx k)) (reset w i)).2)
    (clean : CoreCleanRule M.S (M.cx k) k rest g ρ st (reset w i) e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : CoreGuardRule (M.cx k) ρ e (judgeAfter (M.cx k) i w).f)
    (selected : CoreSelectedRule (M.cx k) i w ρ e)
    (edge : CoreEdgeRule M rest k i w g ρ) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [step_ev hf he]
  simp only [evE,hw]
  exact done_core_live_dead (w := w) (mid := reset w i) (i := i) (Grown.refl _) h live ok clean (congrArg W.f (out_after hj gone).symm)
    dead guard selected edge (by intro p hp; rw [hw] at hp; cases hp)

end Ku.Event.Revised
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem point_judge {node : Ku.Mean.Node}
    (h : node.what = .point) (l : List (Nat × Bool)) :
    Ku.Judge.does node (some l) = cleanJ l := by
  unfold Ku.Judge.does cleanJ
  rw [h]
  funext c w
  rfl

end Ku.Event
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem point_after {c : Cx} {i : Nat} {w : W} {e : Ev}
    (hj : (c.f.evs.getD i default).what = .point)
    (gone : c.f.gone.map (·.getD i []) = some e.gone) :
    judgeAfter c i w = ((cleanJ e.gone c) (reset w i)).2 := by
  unfold judgeAfter reset
  rw [gone,point_judge hj]
  rfl

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem event_point_core {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {M : Form} {g : Call} {w : W}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .point) (hj : ((M.cx k).f.evs.getD i default).what = .point)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (ok : Ok (M.cx k) ((cleanJ e.gone (M.cx k)) (reset w i)).2)
    (clean : CoreCleanRule M.S (M.cx k) k rest g ρ st (reset w i) e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : CoreGuardRule (M.cx k) ρ e (judgeAfter (M.cx k) i w).f)
    (selected : CoreSelectedRule (M.cx k) i w ρ e)
    (edge : CoreEdgeRule M rest k i w g ρ) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [step_ev hf he]
  simp only [evE,hw]
  exact done_core_live_dead (w := w) (mid := reset w i) (i := i) (Grown.refl _) h live ok clean (congrArg W.f (point_after hj gone).symm)
    dead guard selected edge (by intro p hp; rw [hw] at hp; cases hp)

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000

def plainControl : Do → Bool
  | .join | .either | .head | .out | .point => true
  | _ => false

/-- Actual machine row and actual Judge row, with I's local checks.
No hypothesis claiming the operational safety of this entire event. -/
structure ControlSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  control : plainControl e.what = true
  matching : ((B.M.cx k).f.evs.getD i default).what = e.what
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  ok : Ok (B.M.cx k) ((cleanJ e.gone (B.M.cx k)) (reset w i)).2
  clean : CoreCleanRule B.M.S (B.M.cx k) k rest g ρ st (reset w i) e.gone (B.M.dead k i)
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : CoreGuardRule (B.M.cx k) ρ e (judgeAfter (B.M.cx k) i w).f
  selected : CoreSelectedRule (B.M.cx k) i w ρ e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem control_event_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : ControlSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge := scoped_core_edge ih ent scope site.facts site.next (g := g) (ρ := ρ)
  have hc := site.control
  cases hw : site.e.what <;> simp [plainControl,hw] at hc
  case join =>
    exact event_join_core site.hf site.he hw (site.matching.trans hw) site.gone ha h.2.1
      site.ok site.clean site.dead site.guard site.selected edge
  case either =>
    exact event_either_core site.hf site.he hw (site.matching.trans hw) site.gone ha h.2.1
      site.ok site.clean site.dead site.guard site.selected edge
  case head =>
    exact event_head_core site.hf site.he hw (site.matching.trans hw) site.gone ha h.2.1
      site.ok site.clean site.dead site.guard site.selected edge
  case out =>
    exact event_out_core site.hf site.he hw (site.matching.trans hw) site.gone ha h.2.1
      site.ok site.clean site.dead site.guard site.selected edge
  case point =>
    exact event_point_core site.hf site.he hw (site.matching.trans hw) site.gone ha h.2.1
      site.ok site.clean site.dead site.guard site.selected edge

/-- The five control events are routed through their verified local
bodies. I/G/H provide individual site checks, not the final Safe result. -/
def controlName : Theorems.Name → Bool
  | .join | .either | .head | .out | .point => true
  | _ => false

def ControlSites (B : ScopedBoundary) (pr : Prog) : Prop :=
  ∀ rest, B.inv.does rest → B.also rest → ∀ k i ρ st g m,
    k ∈ B.scope → Theorems.what pr k i = some m → controlName m = true →
    LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i) →
    B.entry k g ρ → B.Names k i ρ st →
    ∃ w, Nonempty (ControlSite B pr rest k i ρ st g w)

theorem control_name_event {B : ScopedBoundary} {pr : Prog} (steady : Steady B pr)
    (sites : ControlSites B pr) {m : Theorems.Name} (control : controlName m = true) :
    B.Keeps pr m :=
  site_name_event steady (Site := ControlSite B pr)
    (fun rest ih also k i ρ st g scope hm h ent names => sites rest ih also k i ρ st g m scope hm control h ent names)
    fun _ _ _ _ _ _ _ _ ih ent scope h site => control_event_induction ih ent scope h site

end Ku.Event.Revised
