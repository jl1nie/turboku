import Ku.EventLiveControl
import Ku.FAimMore
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
theorem aim_prefix_live {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {p : Place} {t : Ty} {b : Bool} (h : At c g ρ st w.f)
    (ty : ReadType c g ρ p t b) (ok : Ok c (aimJ p c w).2) :
    Safe (readP st ρ p) fun (_, s, _) => At c g ρ s (aimJ p c w).2.f ∧ Same st s := by
  obtain ⟨hc, hfind⟩ := (tri_aim h.tab h.typ ty).spec w h.cov ok
  exact (readP_safe h.typ hfind).map fun (_, s, _) hs => ⟨⟨hs.cov hc,hs.typ h.typ,hs.tab h.tab⟩,hs⟩

theorem event_aim_live {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {p : Place}
    {c : Cx} {g : Call} {w w0 : W} {M : Form} {t : Ty} {b : Bool}
    
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .aim p)
    (ctx : c = M.cx k) (start : w0 = reset w i)
    (hj : (c.f.evs.getD i default).what = .aim p)
    (gone : c.f.gone.map (·.getD i []) = some e.gone)
    (h : At c g ρ st w0.f) (live : Live M.S g k ρ st (M.dead k i)) (ty : ReadType c g ρ p t b)
    (ok : Ok c (aimJ p c w0).2)
    (okClean : Ok c ((cleanJ e.gone c) (aimJ p c w0).2).2)
    (clean : ∀ s, CleanRule M.S c k rest g ρ s (aimJ p c w0).2 e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : GuardRule c ρ e (judgeAfter c i w).f)
    (selected : SelectedRule c i w ρ e)
    (edge : EdgeRule M rest k i w g ρ) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  subst c
  subst w0
  rw [step_ev hf he]
  have hstep : evE pr rest n k e ρ st =
      (readP st ρ p).bind fun (_, s, _) => doneE rest k e s ρ := by
    simp only [evE, hw, readP]
    cases hp : st.place ρ p with
    | ok a => obtain ⟨a, s⟩ := a; cases hs : s.read a <;> simp [bind, Base.Got.bind, hs, pure]
    | stop => rfl
    | bad z => rfl
  rw [hstep]
  exact Safe.bind (aim_prefix_live h ty ok) fun (a, s, v) _ ⟨hc,hs⟩ =>
    done_live_dead (w := w) (i := i) (Grown.refl _) hc (live.same hs) okClean (clean s) (by
        unfold judgeAfter
        rw [gone,aim_judge hj]
        rfl) dead guard selected edge (by intro p hp; rw [hw] at hp; cases hp)
#print axioms aim_prefix_live
#print axioms event_aim_live
end Ku.Event.Revised
