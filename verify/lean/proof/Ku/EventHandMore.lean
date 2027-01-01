import Ku.EventGetsMore
import Ku.EventLiveHand
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem tri_gone_more_none {c : Cx} {x : Nat} {P : W → Prop} :
    Tri c P (act {loc := .var x} .gone) fun _ w => w.f.more = none := by
  have h : Tri c (fun _ => True) (act {loc := .var x} .gone) fun _ w => w.f.more = none :=
    tri_act (c := c) (a := {loc := .var x}) (how := .gone) (F := fun _ => True)
      (G := fun f => f.more = none) fun _ _ _ => by simp [Cx.actOn]
  exact h.pre fun _ _ => trivial

theorem tri_move_more_none {c : Cx} {x : Nat} {over : Bool} :
    Tri c (fun _ => True) (moveOut x over) fun _ w => w.f.more = none := by
  unfold moveOut
  have h : Tri c (fun _ => True) (do unsay x; setV x {has := .none}; act {loc := .var x} .gone) fun _ w => w.f.more = none :=
    by_seq (tri_upd fun _ h => h) fun _ => by_seq (tri_upd fun _ h => h) fun _ => tri_gone_more_none
  refine by_read (tri_ite (fun _ => by_seq tri_err fun _ => h) fun _ => h)

theorem hand_more_fact {c : Cx} {w : W} {x : Nat}
    (ok : Ok c (hand x c w).2) :
    (hand x c w).2.f.more = if c.D.own (handTy c x) then none else w.f.more := by
  have metaOk := handMeta_ok ok
  rw [hand_state_eq] at ok ⊢
  by_cases ho : c.D.own (handTy c x) = true
  · simp only [ho,ite_true] at ok ⊢
    exact (tri_move_more_none (c := c) (x := x) (over := false)).spec _ trivial ok
  · simp only [ho,ite_false,Bool.false_eq_true]
    have readOk : Ok c (handRead c w x) := by
      unfold handMeta at metaOk
      split at metaOk
      · exact (tri_inLoc_var (c := c) (f := (handRead c w x).f) (x := x)).mono _ metaOk
      · exact metaOk
    have hm := (tri_there_more (c := c) (p := ⟨.var x,[]⟩) (m := w.f.more)).spec w rfl readOk
    by_cases needed : handMetaNeeded c x = true
    · have okm : Ok c (inLoc (.var x) c (handRead c w x)).2 := by
        simpa only [handMeta,needed,ite_true] using metaOk
      have fact := ((tri_inLoc_var (c := c) (f := (handRead c w x).f) (x := x)).spec _ rfl okm).1
      simp only [handMeta,needed,ite_true]
      exact (congrArg Fact.more fact).trans hm
    · simp only [handMeta,needed,ite_false,Bool.false_eq_true]
      exact hm

theorem hand_live_more {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {x : Nat} {own : Bool} {d : List Nat}
    (h : AtMore c g ρ st w.f) (live : Live S g k ρ st d)
    (agree : own = c.D.own (handTy c x))
    (ok : Ok c (hand x c w).2)
    (move : own = true → HandMoveRule c g ρ st w x) :
    Safe (st.hand ρ x own) fun (v,s) =>
      AtMore c g ρ s (hand x c w).2.f ∧ Live S g k ρ s d ∧
      Said g ρ s v (handTy c x) (hand x c w).1.v ∧
        (hand x c w).1.v.has = .full ∧ Fits g.S false g.T v (handTy c x) ∧ v ≠ .none := by
  have base := hand_live h.toAt live agree ok move
  have hm := hand_more_fact ok
  cases own with
  | true =>
    have e : (hand x c w).2.f.more = none := by
      rw [← agree] at hm; exact hm
    exact base.map fun _ ⟨ha,hl,hs,hf,ht,hn⟩ => ⟨AtMore.no_more ha e,hl,hs,hf,ht,hn⟩
  | false =>
    have e : (hand x c w).2.f.more = w.f.more := by rw [← agree] at hm; exact hm
    have before : Before c g ρ st w := ⟨h.toAt.cov,h.toAt.typ,h.toAt.tab⟩
    obtain ⟨o,b,hl,hb,hlive,hr,hne,hfit,hcov,hsaid,hfull⟩ := hand_said_before before (hand_full_ok ok) ok
    have ho : c.D.own (handTy c x) = false := agree.symm
    have howned := plain_no_owned hfit (by rw [h.toAt.typ.D]; exact ho)
    rw [hand_copy hr hne (by simp [howned])] at base ⊢
    exact ⟨⟨base.1,fun p hp => h.more p (e ▸ hp)⟩,base.2⟩

#print axioms tri_move_more_none
#print axioms hand_more_fact
#print axioms hand_live_more
end Ku.Event.Revised
