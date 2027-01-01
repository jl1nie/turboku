import Ku.EventPastLook
import Ku.EventAim
import Ku.EventFindBeforeReset
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
theorem tri_aim_core_of {P : Fact → Prop} {c : Cx} {g : Call} {ρ : Env} {st : St}
    {p : Place} {t : Ty} {b : Bool}
    (core : ∀ f, Cov g ρ st f → P f →
       (∀ x, p.root = .var x → (f.vs.getD x {}).has = .full) →
       Tri c (fun w => w.f = f) (find p) fun r w => w.f = f ∧ Finds g ρ st p r t b) :
    Tri c (fun w => Cov g ρ st w.f ∧ P w.f) (aimJ p) fun r w =>
      Cov g ρ st w.f ∧ Finds g ρ st p r t b := by
  have tail : ∀ (f : Fact) (r : Found), Tri c (fun w => w.f = f)
      (aimLoans r.at_) fun _ w => w.f = f := by
    intro f r
    unfold aimLoans
    exact tri_bind (Q := fun (_ : PUnit) w => w.f = f)
      (tri_for (I := fun _ w => w.f = f) fun a _ _ => by
        cases a.loc <;> simp only
        · exact by_seq (tri_usable.post fun _ _ h => h.1) fun _ => tri_pure fun _ h => h
        all_goals exact tri_pure fun _ h => h) fun _ => tri_pure fun _ h => h
  unfold aimJ
  refine tri_fix (F := fun f => Cov g ρ st f ∧ P f) (P0 := fun _ => False) (Q0 := fun _ _ => False)
    (tri_bind (Q := fun _ _ => False) (find_f (f := default)).no fun r =>
      tri_bind (Q := fun _ _ => False) (tail default r).no fun _ => tri_pure fun _ h => h)
    fun f h => ?_
  obtain ⟨hc,hP⟩ := h
  by_cases hu : ∀ x, p.root = .var x → (f.vs.getD x {}).has = .full
  · refine tri_bind (core f hc hP hu) fun r => ?_
    refine (tri_pull (P := fun w => w.f = f) (Q0 := fun _ w => w.f = f) (tri_bind (tail f r) fun _ => tri_pure fun _ h => h) fun h =>
      (tri_bind (tail f r) fun _ => tri_pure fun w hw => ⟨by rw [hw]; exact hc, h⟩))
  · simp only [Classical.not_forall] at hu
    obtain ⟨x, hx, hn⟩ := hu
    obtain ⟨root, way⟩ := p
    dsimp only at hx; subst hx
    have no : ∀ {Z : Unit → W → Prop}, Tri c (fun w => w.f = f) (usable x) Z := ⟨tri_usable.mono (P := fun _ => True) (c := c), fun w hw he => absurd ((tri_usable (P := fun w => w.f = f)).spec w hw he).2 (by rw [((tri_usable (P := fun w => w.f = f)).spec w hw he).1]; exact hn)⟩
    cases way with
    | cons s way =>
      refine tri_bind (Q := fun _ _ => False) ?_ fun r =>
        tri_bind (Q := fun _ _ => False) (tail f r).no fun _ => tri_pure fun _ h => h.elim
      unfold find
      exact tri_bind (Q := fun _ _ => False) no fun _ => by_read (tri_bind (Q := fun _ _ => False) (steps_f (f := default)).no fun _ => tri_bind (Q := fun _ _ => False) (forM_touch (f := default)).no fun _ => tri_pure fun _ h => h)
    | nil =>
      refine tri_bind (Q := fun r w => w.f = f ∧ r.at_ = [{ loc := .var x, w := true }]) ?_ fun r => ?_
      · unfold find
        exact by_seq begun_f fun _ => by_read (by_pure (by_seq (forM_touch.post fun _ _ h => h.1) fun _ => tri_pure fun _ h => ⟨h, rfl⟩))
      · refine tri_pull' (P := fun w => w.f = f)
          (tri_bind (Q := fun _ _ => False) (tail f r).no fun _ => tri_pure fun _ h => h.elim) fun eq => ?_
        rw [eq]
        unfold aimLoans
        simp only [List.forIn_cons, List.forIn_nil]
        exact tri_bind (Q := fun _ _ => False) (tri_bind (Q := fun _ _ => False) no fun _ =>
          tri_pure fun _ h => h.elim) fun _ => tri_pure fun _ h => h.elim

theorem tri_aim_no_to {c : Cx} {g : Call} {ρ : Env} {st : St}
    {p : Place} {t : Ty} {b : Bool}
    (hb : Ku.Cover.Tab c g ρ st) (ht : TypCore c g ρ st)
    (ty : ReadType c g ρ p t b) (noTo : .to ∉ p.way) :
    Tri c (fun w => Cov g ρ st w.f) (aimJ p) fun r w =>
      Cov g ρ st w.f ∧ Finds g ρ st p r t b := by
  obtain ⟨hr,hs,hi⟩ := ty
  exact (tri_aim_core_of (P := fun _ => True)
    (fun f hc _ hu => tri_find_no_to hb ht hc hr hs noTo hi hu)).pre fun _ h => ⟨h,trivial⟩

theorem tri_aim_before_reset {c : Cx} {g : Call} {ρ : Env} {st : St}
    {p : Place} {t : Ty} {b : Bool}
    (hb : Ku.Cover.Tab c g ρ st) (ht : TypCore c g ρ st)
    (ty : ReadType c g ρ p t b) :
    Tri c (fun w => Cov g ρ st w.f ∧ w.f.old = false) (aimJ p) fun r w =>
      Cov g ρ st w.f ∧ Finds g ρ st p r t b := by
  obtain ⟨hr,hs,hi⟩ := ty
  exact tri_aim_core_of (P := fun f => f.old = false)
    (fun f hc old hu => tri_find_before_reset hb ht hc hr hs old hi hu)

theorem tri_aim_fact {c : Cx} {f : Fact} {p : Place} :
    Tri c (fun w => w.f = f) (aimJ p) fun _ w => w.f = f := by
  unfold aimJ aimLoans
  refine tri_bind find_f fun r => ?_
  exact tri_bind (Q := fun (_ : PUnit) w => w.f = f)
    (tri_for (I := fun _ w => w.f = f) fun a _ _ => by
      cases a.loc <;> simp only
      · exact by_seq (tri_usable.post fun _ _ h => h.1) fun _ => tri_pure fun _ h => h
      all_goals exact tri_pure fun _ h => h) fun _ => tri_pure fun _ h => h

theorem aim_prefix_core_no_to {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {p : Place} {t : Ty} {b : Bool} (h : AtCore c g ρ st w.f)
    (ty : ReadType c g ρ p t b) (noTo : .to ∉ p.way) (ok : Ok c (aimJ p c w).2) :
    Safe (readP st ρ p) fun (_, s, _) => AtCore c g ρ s (aimJ p c w).2.f ∧ Same st s := by
  obtain ⟨hc, hfind⟩ := (tri_aim_no_to h.tab h.typ ty noTo).spec w h.cov ok
  have hm := (tri_aim_fact (c := c) (p := p) (f := w.f)).spec w rfl ok
  exact (readP_safe_core h.typ hfind).map fun (_, s, _) hs => ⟨⟨hs.cov hc,h.typ.same hs,hs.tab h.tab,
    hm.symm ▸ h.more.same hs⟩,hs⟩

theorem event_aim_core_no_to {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {p : Place}
    {c : Cx} {g : Call} {w w0 : W} {M : Form} {t : Ty} {b : Bool}
    
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .aim p)
    (ctx : c = M.cx k) (start : w0 = reset w i)
    (hj : (c.f.evs.getD i default).what = .aim p)
    (gone : c.f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore c g ρ st w0.f) (live : Live M.S g k ρ st (M.dead k i)) (ty : ReadType c g ρ p t b) (noTo : .to ∉ p.way)
    (ok : Ok c (aimJ p c w0).2)
    (okClean : Ok c ((cleanJ e.gone c) (aimJ p c w0).2).2)
    (clean : ∀ s, CoreCleanRule M.S c k rest g ρ s (aimJ p c w0).2 e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : CoreGuardRule c ρ e (judgeAfter c i w).f)
    (selected : CoreSelectedRule c i w ρ e)
    (edge : CoreEdgeRule M rest k i w g ρ) :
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
  exact Safe.bind (aim_prefix_core_no_to h ty noTo ok) fun (a, s, v) _ ⟨hc,hs⟩ =>
    done_core_live_dead (w := w) (i := i) (Grown.refl _) hc (live.same hs) okClean (clean s) (by
        unfold judgeAfter
        rw [gone,aim_judge hj]
        rfl) dead guard selected edge (by intro p hp; rw [hw] at hp; cases hp)
theorem aim_prefix_core_before_reset {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {p : Place} {t : Ty} {b : Bool} (h : AtCore c g ρ st w.f)
    (ty : ReadType c g ρ p t b) (old : w.f.old = false) (ok : Ok c (aimJ p c w).2) :
    Safe (readP st ρ p) fun (_, s, _) => AtCore c g ρ s (aimJ p c w).2.f ∧ Same st s := by
  obtain ⟨hc, hfind⟩ := (tri_aim_before_reset h.tab h.typ ty).spec w ⟨h.cov,old⟩ ok
  have hm := (tri_aim_fact (c := c) (p := p) (f := w.f)).spec w rfl ok
  exact (readP_safe_core h.typ hfind).map fun (_, s, _) hs => ⟨⟨hs.cov hc,h.typ.same hs,hs.tab h.tab,
    hm.symm ▸ h.more.same hs⟩,hs⟩

theorem event_aim_core_before_reset {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {p : Place}
    {c : Cx} {g : Call} {w w0 : W} {M : Form} {t : Ty} {b : Bool}
    
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .aim p)
    (ctx : c = M.cx k) (start : w0 = reset w i)
    (hj : (c.f.evs.getD i default).what = .aim p)
    (gone : c.f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore c g ρ st w0.f) (live : Live M.S g k ρ st (M.dead k i)) (ty : ReadType c g ρ p t b) (old : w0.f.old = false)
    (ok : Ok c (aimJ p c w0).2)
    (okClean : Ok c ((cleanJ e.gone c) (aimJ p c w0).2).2)
    (clean : ∀ s, CoreCleanRule M.S c k rest g ρ s (aimJ p c w0).2 e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : CoreGuardRule c ρ e (judgeAfter c i w).f)
    (selected : CoreSelectedRule c i w ρ e)
    (edge : CoreEdgeRule M rest k i w g ρ) :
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
  exact Safe.bind (aim_prefix_core_before_reset h ty old ok) fun (a, s, v) _ ⟨hc,hs⟩ =>
    done_core_live_dead (w := w) (i := i) (Grown.refl _) hc (live.same hs) okClean (clean s) (by
        unfold judgeAfter
        rw [gone,aim_judge hj]
        rfl) dead guard selected edge (by intro p hp; rw [hw] at hp; cases hp)
#print axioms tri_aim_core_of
#print axioms tri_aim_before_reset
#print axioms aim_prefix_core_before_reset
#print axioms event_aim_core_before_reset
#print axioms tri_aim_no_to
#print axioms tri_aim_fact
#print axioms aim_prefix_core_no_to
#print axioms event_aim_core_no_to
end Ku.Event.Revised
