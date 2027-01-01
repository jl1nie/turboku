import Ku.EventSwapTake
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem tri_touch_held {c : Cx} {l : Loc} {H : List VF} :
    Tri c (fun w => w.held = H) (touch l) fun _ w => w.held = H := by
  unfold touch
  refine by_mine fun b => by_ofClo fun b' => tri_ite (fun _ => ?_) fun _ => tri_pure fun _ h => h
  exact tri_tell (fun s => ⟨fun _ h => mem_un.mpr (.inl h),fun _ h => h,fun _ h => h,fun _ h => h, fun _ h => h⟩) fun _ h _ => h

theorem tri_act_held {c : Cx} {q : Loan} {how : Hit} {by_ : List Nat} {H : List VF} :
    Tri c (fun w => w.held = H) (act q how by_) fun _ w => w.held = H := by
  unfold act
  refine by_seq ((tri_told' (F := fun w => w.held = H) fun _ _ h => h).post fun _ _ h => h.1) fun _ => ?_
  refine by_seq (tri_passed_frame fun _ _ h => h) fun _ => by_read (by_get fun w0 => ?_)
  refine tri_bind (Q := fun _ w => w.held = H) (tri_upd fun w h => h.2) fun _ => ?_
  exact tri_ite (fun _ => tri_holders) fun _ => tri_pure fun _ h => h

theorem tri_find_bare_held {c : Cx} {x : Nat} {H : List VF} :
    Tri c (fun w => w.held = H) (find ⟨.var x,[]⟩ false) fun _ w => w.held = H := by
  unfold find begun stepsOn
  simp only [List.isEmpty_nil,ite_true]
  refine by_pure (by_read (by_pure ?_))
  refine by_seq ((tri_forM (Z := fun (_ : Loan) => True) fun a _ =>
    (tri_touch_held (l := a.loc)).post fun _ _ h => ⟨h,trivial⟩).post fun _ _ h => h.1) fun _ => ?_
  exact tri_pure fun _ h => h

theorem tri_usableAt_held {c : Cx} {l : Loc} {H : List VF} :
    Tri c (fun w => w.held = H) (usableAt l) fun _ w => w.held = H := by
  cases l <;> unfold usableAt
  · exact tri_usable.post fun _ _ h => h.1
  all_goals exact tri_pure fun _ h => h

theorem tri_there_bare_held {c : Cx} {x : Nat} {H : List VF} :
    Tri c (fun w => w.held = H) (there ⟨.var x,[]⟩ false) fun _ w => w.held = H := by
  unfold there
  refine by_seq tri_find_bare_held fun r => ?_
  refine by_seq ((tri_forM (Z := fun (_ : Loan) => True) fun a _ =>
    by_seq (tri_usableAt_held (l := a.loc)) fun _ =>
      (tri_act_held (q := a) (how := .read) (by_ := r.by_)).post fun _ _ h => ⟨h,trivial⟩).post fun _ _ h => h.1) fun _ => ?_
  exact tri_pure fun _ h => h

theorem tri_looks_var_held {c : Cx} {x : Nat} {H : List VF} :
    Tri c (fun w => w.held = H) (looks (.var x)) fun _ w => w.held = H := by
  unfold looks
  rw [stales_split]
  unfold stalesCheck
  simp only [bind_assoc]
  refine by_seq (tri_passed_frame (P := fun w => w.held = H) fun _ _ h => h) fun _ => ?_
  refine by_read (by_get fun w0 => ?_)
  refine tri_ite (fun _ => by_pure (tri_pure fun w h => h.2)) fun _ => ?_
  refine by_get fun w1 => ?_
  refine tri_ite (fun _ => by_read (by_pure (tri_pure fun w h => h.2.2))) fun _ => by_pure (tri_pure fun w h => h.2.2)

theorem tri_inLoc_var_held {c : Cx} {x : Nat} {H : List VF} :
    Tri c (fun w => w.held = H) (inLoc (.var x)) fun _ w => w.held = H := by
  unfold inLoc
  refine by_seq tri_touch_held fun _ => by_seq tri_looks_var_held fun _ => ?_
  refine by_seq (tri_usable.post fun _ _ h => h.1) fun _ => ?_
  exact by_vf fun v => tri_pure fun _ h => h.2

theorem handMeta_held {c : Cx} {w : W} {x : Nat} (ok : Ok c (handMeta c w x).2) :
    (handMeta c w x).2.held = w.held := by
  by_cases hm : handMetaNeeded c x = true
  · simp only [handMeta,hm,ite_true,handRead] at ok ⊢
    have t := tri_inLoc_var_held (c := c) (x := x) (H := w.held)
    exact t.spec _ ((tri_there_bare_held (c := c) (x := x) (H := w.held)).spec w rfl (t.mono _ ok)) ok
  · simp only [handMeta,hm,ite_false,handRead] at ok ⊢
    exact (tri_there_bare_held (c := c) (x := x) (H := w.held)).spec w rfl ok

#print axioms handMeta_held
end Ku.Event.Revised
