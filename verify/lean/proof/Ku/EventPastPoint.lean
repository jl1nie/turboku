import Ku.EventPastControl
import Ku.EventPoint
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

#print axioms event_point_core
end Ku.Event.Revised
