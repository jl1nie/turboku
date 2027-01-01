import Ku.EventJoin
import Ku.EventRead
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def aimLoans (l : List Loan) : J Unit := do
  for a in l do
    if let .var x := a.loc then usable x

def aimJ (p : Place) : J Found := do
  let r ← find p
  aimLoans r.at_
  return r

theorem aim_judge {node : Ku.Mean.Node} {p : Place}
    (h : node.what = .aim p) (l : List (Nat × Bool)) :
    Ku.Judge.does node (some l) = (do discard (aimJ p); cleanJ l) := by
  unfold Ku.Judge.does aimJ aimLoans cleanJ
  rw [h]
  funext c w
  rfl

theorem tri_aim {c : Cx} {g : Call} {ρ : Env} {st : St}
    {p : Place} {t : Ty} {b : Bool}
    (hb : Ku.Cover.Tab c g ρ st) (ht : Typ c g ρ st)
    (ty : ReadType c g ρ p t b) :
    Tri c (fun w => Cov g ρ st w.f) (aimJ p) fun r w =>
      Cov g ρ st w.f ∧ Finds g ρ st p r t b := by
  obtain ⟨hr, hs, hi⟩ := ty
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
  refine tri_fix (P0 := fun _ => False) (Q0 := fun _ _ => False)
    (tri_bind (Q := fun _ _ => False) (find_f (f := default)).no fun r =>
      tri_bind (Q := fun _ _ => False) (tail default r).no fun _ => tri_pure fun _ h => h)
    fun f hc => ?_
  by_cases hu : ∀ x, p.root = .var x → (f.vs.getD x {}).has = .full
  · refine tri_bind (tri_find hb ht hc hr hs hi hu) fun r => ?_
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

/-- Local covariance of aim follows from the exact judge prefix and the
machine read. This includes a bare variable, including rejection if it has
no value. -/
theorem aim_prefix {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {p : Place} {t : Ty} {b : Bool} (h : Before c g ρ st w)
    (ty : ReadType c g ρ p t b) (ok : Ok c (aimJ p c w).2) :
    Safe (readP st ρ p) fun (_, s, _) => Cov g ρ s (aimJ p c w).2.f := by
  obtain ⟨hc, hfind⟩ := (tri_aim h.tab h.typ ty).spec w h.cov ok
  exact (readP_safe h.typ hfind).map fun (_, s, _) hs => hs.cov hc

theorem event_aim {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {p : Place}
    {c : Cx} {g : Call} {w : W} {t : Ty} {b : Bool}
    {Q : Val × St → Prop}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .aim p)
    (h : Before c g ρ st w) (ty : ReadType c g ρ p t b)
    (ok : Ok c (aimJ p c w).2)
    (okClean : Ok c ((cleanJ e.gone c) (aimJ p c w).2).2)
    (clean : ∀ s, CleanRule c rest g ρ s (aimJ p c w).2 e.gone)
    (guard : ∀ s, GuardRule ρ s e)
    (edge : ∀ g', EdgeRule rest k e g' ρ ((cleanJ e.gone c) (aimJ p c w).2).2.f Q) :
    Safe (step pr rest n (.ev k i ρ) st) Q := by
  rw [step_ev hf he]
  have hstep : evE pr rest n k e ρ st =
      (readP st ρ p).bind fun (_, s, _) => doneE rest k e s ρ := by
    simp only [evE, hw, readP]
    cases hp : st.place ρ p with
    | ok a => obtain ⟨a, s⟩ := a; cases hs : s.read a <;> simp [bind, Base.Got.bind, hs, pure]
    | stop => rfl
    | bad z => rfl
  rw [hstep]
  exact Safe.bind (aim_prefix h ty ok) fun (a, s, v) _ hc =>
    done_cov hc okClean (clean s) guard edge (by intro p hp; rw [hw] at hp; cases hp)

#print axioms aim_judge
#print axioms tri_aim
#print axioms aim_prefix
#print axioms event_aim
end Ku.Event

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
theorem aim_prefix_at {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {p : Place} {t : Ty} {b : Bool} (h : At c g ρ st w.f)
    (ty : ReadType c g ρ p t b) (ok : Ok c (aimJ p c w).2) :
    Safe (readP st ρ p) fun (_, s, _) => At c g ρ s (aimJ p c w).2.f := by
  obtain ⟨hc, hfind⟩ := (tri_aim h.tab h.typ ty).spec w h.cov ok
  exact (readP_safe h.typ hfind).map fun (_, s, _) hs => ⟨hs.cov hc,hs.typ h.typ,hs.tab h.tab⟩

theorem event_aim {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {p : Place}
    {c : Cx} {g : Call} {w w0 : W} {M : Form} {t : Ty} {b : Bool}
    
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .aim p)
    (ctx : c = M.cx k) (start : w0 = reset w i)
    (hj : (c.f.evs.getD i default).what = .aim p)
    (gone : c.f.gone.map (·.getD i []) = some e.gone)
    (h : At c g ρ st w0.f) (ty : ReadType c g ρ p t b)
    (ok : Ok c (aimJ p c w0).2)
    (okClean : Ok c ((cleanJ e.gone c) (aimJ p c w0).2).2)
    (clean : ∀ s, LocalCleanRule c rest g ρ s (aimJ p c w0).2 e.gone)
    (guard : GuardRule c ρ e (judgeAfter c i w).f)
    (selected : SelectedAtRule c i w ρ e)
    (edge : LocalEdgeRule M rest k i w g ρ) :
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
  exact Safe.bind (aim_prefix_at h ty ok) fun (a, s, v) _ hc =>
    done_cov (w := w) (i := i) hc okClean (clean s) (by
        unfold judgeAfter
        rw [gone,aim_judge hj]
        rfl) guard selected edge (by intro p hp; rw [hw] at hp; cases hp)
#print axioms aim_prefix_at
#print axioms event_aim
end Ku.Event.Revised
