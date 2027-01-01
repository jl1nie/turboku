import Ku.EventDefNum
import Ku.EventDefTake
import Ku.EventDefLend
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def DeadPartRule (c : Cx) (k : Nat) (extra ptr : Bool) (ρ : Env) (p : Part) (t : Ty) (d : List Nat) : Prop :=
  ∀ (g : Call) (st : St) (w : W) (l : List (Val × Ty × VF)), At c g ρ st w.f → Live g k ρ st d → Carried g ρ st l →
    Ok c (defPartJ extra ptr p c w).2 →
    Safe (p.make st ρ .none) fun (v,s) =>
      ∃ g', Grown g g' ∧ At c g' ρ s (defPartJ extra ptr p c w).2.f ∧
        Live g' k ρ s d ∧ Carried g' ρ s (l ++ [(v,t,(defPartJ extra ptr p c w).1.v)])

inductive DeadPartsRules (c : Cx) (k : Nat) (extra ptr : Bool) (ρ : Env) (d : List Nat) : List Part → List Ty → Prop
  | nil : DeadPartsRules c k extra ptr ρ d [] []
  | cons : DeadPartRule c k extra ptr ρ p t d → DeadPartsRules c k extra ptr ρ d ps ts →
      DeadPartsRules c k extra ptr ρ d (p :: ps) (t :: ts)

theorem def_parts_dead {c : Cx} {k : Nat} {extra ptr : Bool} {ρ : Env}
    {ps : List Part} {ts : List Ty} {d : List Nat} (rules : DeadPartsRules c k extra ptr ρ d ps ts)
    {g : Call} {st : St} {w : W} {l : List (Val × Ty × VF)}
    (h : At c g ρ st w.f) (live : Live g k ρ st d) (carry : Carried g ρ st l)
    (okParts : PartsOk c extra ptr ps w) :
    Safe (makes st ρ ps) fun (vs,s) =>
      ∃ g', Grown g g' ∧ At c g' ρ s (defPartsJ extra ptr ps c w).2.f ∧ Live g' k ρ s d ∧
        vs.length = ts.length ∧ vs.length = (defPartsJ extra ptr ps c w).1.length ∧
        Carried g' ρ s (l ++ linked vs ts (defPartsJ extra ptr ps c w).1) := by
  induction rules generalizing g st w l with
  | nil =>
    exact ⟨g,Grown.refl _,h,live,rfl,rfl,by simpa [linked,defPartsJ] using carry⟩
  | @cons p t ps ts r rs ih =>
    change Safe ((p.make st ρ .none).bind (fun (v,s) => (makes s ρ ps).bind fun (vs,s') => .ok (v :: vs,s'))) _
    refine Safe.bind (r g st w l h live carry okParts.1) fun (v,s) _ ⟨g1,gr1,ha,hl,hc⟩ => ?_
    refine Safe.bind (ih ha hl hc okParts.2) fun (vs,s') _ ⟨g2,gr2,ha',hl',len1,len2,carry'⟩ => ?_
    rw [defPartsJ_cons]
    exact ⟨g2,gr1.trans gr2,ha',hl',by simp [len1],by simp [len2],by simpa [linked_cons,List.append_assoc] using carry'⟩


theorem dead_part_num_rule {c : Cx} {k : Nat} {ρ : Env} {extra ptr : Bool} {d : List Nat} {e : NumE} {t : Ty}
    (types : ∀ (g : Call) (st : St) (w : W), At c g ρ st w.f → Live g k ρ st d → Settled ρ st ∧ NumTy c g ρ e)
    (ty : t.int = true ∨ t = .bool ∨ t = .void) : DeadPartRule c k extra ptr ρ (.num e) t d := by
  intro g st w l h live carry ok
  obtain ⟨settled,numTy⟩ := types g st w h live
  exact (part_num_live h live carry settled numTy ty ok).map fun (v,s) ⟨ha,hl,hc⟩ =>
    ⟨g,Grown.refl _,ha,hl,hc⟩

theorem dead_part_fn_rule {c : Cx} {k j : Nat} {ρ : Env} {extra ptr : Bool} {d : List Nat} {p : List Ty} {r : Ty}
    (types : ∀ (g : Call) (st : St) (w : W), At c g ρ st w.f → Live g k ρ st d → g.S.params j = p ∧ g.S.ret j = r) :
    DeadPartRule c k extra ptr ρ (.fn j) (.fn p r) d := by
  intro g st w l h live carry _
  obtain ⟨hp,hr⟩ := types g st w h live
  have fit : Fits g.S false g.T (.code j []) (.fn p r) := .code (.inl rfl) hp hr (by simp) (by simp)
  have said : Said g ρ st (.code j []) (.fn p r) {has := .full,codes := [j]} := by
    refine ⟨⟨by simp,by simp,by simp [refs],?_,by simp [refs]⟩,by simp [refs]⟩
    intro a ha
    simp [codesOf] at ha
    rw [ha]
    simp
  exact ⟨g,Grown.refl _,h,live,carried_append carry fit said rfl⟩

theorem dead_part_take_copy_rule {c : Cx} {k x : Nat} {ρ : Env} {extra ptr : Bool} {d : List Nat}
    (full : ∀ (g : Call) (st : St) (w : W), At c g ρ st w.f → Live g k ρ st d → (w.f.vs.getD x {}).has = .full)
    (own : c.D.own (handTy c x) = false) : DeadPartRule c k extra ptr ρ (.take ⟨.var x,[]⟩ false) (handTy c x) d := by
  intro g st w l h live carry ok
  exact (part_take_copy_live h live carry (full g st w h live) own ok).map fun (v,s) ⟨ha,hl,hc⟩ =>
    ⟨g,Grown.refl _,ha,hl,hc⟩

theorem dead_part_take_move_rule {c : Cx} {k x : Nat} {ρ : Env} {extra ptr : Bool} {d : List Nat}
    (full : ∀ (g : Call) (st : St) (w : W) (l : List (Val × Ty × VF)), At c g ρ st w.f → Live g k ρ st d → Carried g ρ st l →
      (w.f.vs.getD x {}).has = .full ∧ HandMoveRule c g ρ st w x ∧ ∀ v t A, (v,t,A) ∈ l → Off x A.loans)
    (own : c.D.own (handTy c x) = true) : DeadPartRule c k extra ptr ρ (.take ⟨.var x,[]⟩ true) (handTy c x) d := by
  intro g st w l h live carry ok
  obtain ⟨hf,r,p⟩ := full g st w l h live carry
  exact (part_take_move_live h live carry hf own ok r p).map fun (v,s) ⟨ha,hl,hc⟩ =>
    ⟨g,Grown.refl _,ha,hl,hc⟩

theorem dead_part_lend_one_rule {c : Cx} {k : Nat} {ρ : Env} {d : List Nat} {p : Place} {wr b : Bool} {u t : Ty}
    (rules : ∀ (g : Call) (st : St) (w : W), At c g ρ st w.f → Live g k ρ st d →
      ReadType c g ρ p u b ∧ (∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full) ∧
      Shape.part g.S k t (.lend p wr .one) = true ∧ views g.S.D t = true ∧
      ∃ ν, numOf ρ st ν ∧ Num.Holds (defPartJ false false (.lend p wr .one) c w).2.f.nums ν) :
    DeadPartRule c k false false ρ (.lend p wr .one) t d := by
  intro g st w l h live carry ok
  obtain ⟨ty,full,shape,view,num⟩ := rules g st w h live
  exact (part_lend_one_live h live carry ty full shape view ok num).map fun (v,s) ⟨ha,hl,hc⟩ =>
    ⟨g,Grown.refl _,ha,hl,hc⟩

#print axioms dead_part_lend_one_rule

#print axioms def_parts_dead
#print axioms dead_part_num_rule
#print axioms dead_part_fn_rule
#print axioms dead_part_take_copy_rule
#print axioms dead_part_take_move_rule
end Ku.Event.Revised
