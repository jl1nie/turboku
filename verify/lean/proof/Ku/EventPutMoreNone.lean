import Ku.EventPutRelations
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem tri_intoVar_more {c : Cx} {x : Nat} {A : VF} {m : Option Place} :
    Tri c (fun w => w.f.more = m) (intoVar x A) fun _ w => w.f.more = m := by
  unfold intoVar
  refine by_mineB ?_
  split
  · refine tri_bind (tri_toldIn (F := fun f => f.more = m)) fun _ => ?_
    refine tri_bind (Q := fun _ w => w.f.more = m)
      ((tri_forVar (P := fun w => w.f.more = m) fun a => by
        split
        · exact by_mineB (tri_ite (fun _ => tri_err) fun _ => tri_pure fun _ h => h)
        · exact tri_pure fun _ h => h).pre fun _ h => h.1) fun _ => tri_upd fun _ h => h
  · exact tri_upd fun _ h => h

theorem tri_intoGlob_more {c : Cx} {x : Nat} {A : VF} {m : Option Place} {strong : Bool} :
    Tri c (fun w => w.f.more = m) (intoGlob x A strong) fun _ w => w.f.more = m := by
  unfold intoGlob
  refine tri_bind (tri_stays (F := fun f => f.more = m)) fun _ => ?_
  refine tri_bind (Q := fun _ w => w.f.more = m) (tri_modify ?_ fun _ h => h.1) fun _ => ?_
  · intro w h
    obtain ⟨he,hu,hg,hn⟩ := h
    refine ⟨he,hu,?_,hn⟩
    intro k v hv l hl
    obtain ⟨v',hv',he⟩ := (joined (x := { A with loans := _, has := .full })).1 k v hv
    exact hg _ _ hv' _ (by rcases he with rfl | rfl; exact hl; exact mem_un.mpr (.inl hl))
  · exact tri_ite (fun _ => tri_upd fun _ h => h) fun _ => tri_pure fun _ h => h

theorem tri_intoNode_more {c : Cx} {A : VF} {m : Option Place} :
    Tri c (fun w => w.f.more = m) (intoNode A) fun _ w => w.f.more = m := by
  unfold intoNode
  refine tri_bind (tri_stays (F := fun f => f.more = m)) fun _ =>
    tri_modify (fun w h => ⟨h.1,h.2.1,h.2.2.1,fun l hl => h.2.2.2 l (mem_un.mpr (.inl hl))⟩) fun _ h => h.1

theorem tri_intoOut_more {c : Cx} {l : Loc} {A : VF} {m : Option Place} {strong : Bool} :
    Tri c (fun w => w.f.more = m) (intoOut l A strong) fun _ w => w.f.more = m := by
  unfold intoOut
  refine by_seq (tri_forVar fun a => ?_) fun _ =>
    by_seq ((tri_toldIn (F := fun f => f.more = m)).post fun _ _ h => h.1) fun _ => ?_
  · split
    · exact tri_err
    · exact tri_pure fun _ h => h
  · split
    · exact by_seq (tri_upd fun _ h => h) fun _ => tri_upd fun _ h => h
    · exact tri_upd fun _ h => h

theorem tri_store_more {c : Cx} {a : Loan} {G : Judge.Got} {t : Ty} {sure strong : Bool}
    {base : Judge.Base} {m : Option Place} :
    Tri c (fun w => w.f.more = m) (store a G t sure strong base) fun _ w => w.f.more = m := by
  unfold store
  refine by_read (by_look' (fitG c.D t G) (fun _ => rfl) ?_)
  unfold allMarks
  refine by_get fun w0 => tri_bind ((tri_olden (F := fun f => f.more = m)).pre
    (fun _ (h : _ = w0 ∧ _) => h.2)) fun _ => ?_
  have ag : ∀ {l y s k} {r : Bool},
      Tri c (fun w => w.f.more = m) (if r = true then aged l y s k else pure ()) fun _ w => w.f.more = m :=
    tri_ite (fun _ => tri_aged (F := fun f => f.more = m) fun _ _ h => h) fun _ => tri_pure fun _ h => h
  cases a.loc with
  | var x => exact by_seq tri_intoVar_more fun _ => ag
  | glob n => exact by_seq tri_intoGlob_more fun _ => ag
  | out x d => exact by_look' (c.exact (.out x d)) (fun _ => rfl) (by_seq tri_intoOut_more fun _ => ag)
  | node => exact by_seq tri_intoNode_more fun _ => tri_ite (fun _ => tri_agedIn (F := fun f => f.more = m) fun _ _ h => h) fun _ => tri_pure fun _ h => h
  | text => exact tri_err
  | raw => exact tri_pure fun _ h => h

theorem put_stores_more {c : Cx} {r : Found} {G : Judge.Got} {base : Judge.Base} {w : W}
    (ok : Ok c (putStoresW c r G base w)) : (putStoresW c r G base w).f.more = w.f.more := by
  unfold putStoresW putStoresJ
  have h : Tri c (fun s => s.f.more = w.f.more)
      (forIn r.at_ PUnit.unit fun a _ => do store a G r.ty false (r.at_.length == 1 && a.way.isEmpty) base; pure (.yield PUnit.unit))
      (fun _ s => s.f.more = w.f.more) := by
    apply (tri_for (I := fun (_ : PUnit) s => s.f.more = w.f.more))
    intro a _ u
    exact by_seq tri_store_more fun _ => tri_pure fun _ h => h
  exact h.spec w rfl ok

#print axioms tri_store_more
#print axioms put_stores_more
end Ku.Event.Revised

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem tri_put_act_none {c : Cx} {q : Loan} {es : List Nat} {by_ : List Nat} {P : W → Prop} :
    Tri c P (act q (.of es) by_) fun _ w => w.f.more = none := by
  have h : Tri c (fun _ => True) (act q (.of es) by_) fun _ w => w.f.more = none :=
    tri_act (c := c) (a := q) (how := .of es) (by_ := by_) (F := fun _ => True)
      (G := fun f => f.more = none) fun _ _ _ => by cases es <;> simp [Cx.actOn,Hit.of]
  exact h.pre fun _ _ => trivial

theorem tri_put_writes_none {c : Cx} {L : List Loan} {es : List Nat} {by_ : List Nat}
    (nonempty : L ≠ []) :
    Tri c (fun _ => True) (forIn L PUnit.unit fun a _ => do act a (.of es) by_; pure (ForInStep.yield PUnit.unit)) fun _ w => w.f.more = none := by
  cases L with
  | nil => contradiction
  | cons q tail =>
    simp only [List.forIn_cons]
    refine tri_bind (Q := fun v w => w.f.more = none ∧ v = ForInStep.yield PUnit.unit)
      (tri_bind (tri_put_act_none (c := c) (q := q) (by_ := by_) (P := fun _ => True))
        fun _ => tri_pure fun _ h => ⟨h,rfl⟩) fun v => ?_
    cases v with
    | done a => exact tri_pure fun _ h => h.1
    | yield a =>
      have t : Tri c (fun w => w.f.more = none)
        (forIn tail a fun q _ => do act q (.of es) by_; pure (.yield PUnit.unit))
        fun _ w => w.f.more = none := by
        apply (tri_for (I := fun (_ : PUnit) w => w.f.more = none))
        intro q _ u
        exact tri_bind (tri_put_act_none (c := c) (q := q) (by_ := by_) (P := fun w => w.f.more = none)) fun _ =>
          tri_pure fun _ h => h
      exact t.pre fun _ h => h.1

theorem put_writes_more_none {c : Cx} {r : Found} {G : Judge.Got} {w : W}
    (nonempty : r.at_ ≠ []) (ok : Ok c (putWritesW c r G w)) :
    (putWritesW c r G w).f.more = none := by
  have h : Tri c (fun _ => True)
      (bringing [G.v] (for a in r.at_ do write a (.of (turns c.D r.ty)) r.by_)) fun _ w => w.f.more = none := by
    apply tri_bringing
    · intro _ _ _; trivial
    · intro w H hw; exact hw
    · intro H
      exact (tri_put_writes_none (c := c) (L := r.at_) (es := turns c.D r.ty) (by_ := r.by_) nonempty).pre fun _ _ => trivial
  exact h.spec w trivial ok

theorem put_more_none {c : Cx} {p : Place} {w : W} (last : p.way.getLast? ≠ some (.elem .last)) :
    (putMoreJ p c w).2 = w := by
  simp only [putMoreJ,beq_eq_false_iff_ne.mpr last,Bool.false_eq_true,ite_false]
  rfl

#print axioms tri_put_writes_none
#print axioms put_writes_more_none
#print axioms put_more_none
end Ku.Event.Revised
