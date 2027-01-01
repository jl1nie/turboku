import Ku.EventPutMoreNone
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def getsMore (f : Fact) (y : Nat) : Option Place :=
  if (f.vs.getD y {}).has = .none then f.more else none

theorem tri_over_more_none {c : Cx} {y : Nat} {t : Ty} {G : Judge.Got} {P : W → Prop} :
    Tri c P (over y t G) fun _ w => w.f.more = none := by
  unfold over
  refine by_look' (turns c.D t) (fun _ => rfl) ?_
  have h : Tri c (fun _ => True) (bringing [G.v] (act {loc := .var y} (.of (turns c.D t)))) fun _ w => w.f.more = none := by
    apply tri_bringing
    · intro _ _ _; trivial
    · intro _ _ h; exact h
    · intro H; exact tri_put_act_none
  exact h.pre fun _ _ => trivial

theorem tri_clears_more {c : Cx} {y : Nat} {t : Ty} {G : Judge.Got} {f : Fact} :
    Tri c (fun w => w.f = f) (clears y t G) fun _ w => w.f.more = getsMore f y := by
  unfold clears
  refine by_vf fun was => tri_ite (fun hw => ?_) fun hw => tri_pure fun w h => ?_
  · have lost : Tri c (fun w => was = w.f.vs.getD y {} ∧ w.f = f) (lostIn y t)
        fun _ w => was = w.f.vs.getD y {} ∧ w.f = f := by
      unfold lostIn
      refine by_look ⟨_,fun _ => rfl⟩ fun own => by_vf fun v => tri_ite (fun _ => tri_err) fun _ => tri_pure fun w h => h.2
    have H := by_seq lost fun _ => (tri_over_more_none (c := c) (y := y) (t := t) (G := G)
      (P := fun w => was = w.f.vs.getD y {} ∧ w.f = f))
    exact tri_have H.mono (fun w h => by
      have eq : was = f.vs.getD y {} := by rw [← h.2]; exact h.1
      rw [eq] at hw
      exact (bne_iff_ne.mp hw))
      (fun (neq : (f.vs.getD y {}).has ≠ .none) => H.post fun _ _ h => by simpa only [getsMore,neq,ite_false] using h)
  · have eq : was = f.vs.getD y {} := by rw [← h.2]; exact h.1
    rw [eq] at hw
    have he : (f.vs.getD y {}).has = .none := by simpa using hw
    rw [h.2,getsMore,he]; rfl

theorem tri_gets_more {c : Cx} {y : Nat} {G : Judge.Got} {f : Fact} :
    Tri c (fun w => w.f = f) (gets y G) fun _ w => w.f.more = getsMore f y := by
  unfold gets
  refine by_ty (by_look' (fitG c.D (handTy c y) G) (fun _ => rfl) ?_)
  refine tri_bind tri_clears_more fun _ => ?_
  refine by_seq (tri_upd fun _ h => h) fun _ => ?_
  refine by_seq (tri_loses (F := fun f' => f'.more = getsMore f y) fun _ _ h => h) fun _ => ?_
  refine by_seq ((tri_forM (Z := fun _ => True) fun m _ => ?_).post fun _ _ h => h.1) fun _ => ?_
  · refine tri_bind (Q := fun _ w => w.f.more = getsMore f y) ?_ fun _ =>
      (tri_renames (F := fun f' => f'.more = getsMore f y) fun _ _ h => h).post fun _ _ h => ⟨h,trivial⟩
    unfold marked
    exact by_get fun w0 => tri_ite (fun _ => tri_err) fun _ => tri_pure fun _ h => h.2
  · refine by_look ⟨_,fun _ => rfl⟩ fun k => tri_ite (fun _ => ?_) fun _ => tri_pure fun _ h => h
    exact tri_aged (F := fun f' => f'.more = getsMore f y) fun _ _ h => h

theorem gets_more_fact {c : Cx} {w : W} {y : Nat} {G : Judge.Got}
    (ok : Ok c (gets y G c w).2) : (gets y G c w).2.f.more = getsMore w.f y :=
  (tri_gets_more (c := c) (y := y) (G := G) (f := w.f)).spec w rfl ok

#print axioms tri_clears_more
#print axioms tri_gets_more
#print axioms gets_more_fact

end Ku.Event.Revised
