import Ku.EventDefNum
import Ku.EventDefTakeFull
import Ku.EventPriorCheck
import Ku.EventDefLendFull
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- Values vary with the execution. Their metadata is exactly the sequence
of VFs returned by the actual earlier defPartJ operations. -/
def carriedVF (l : List (Val × Ty × VF)) : List VF := l.map (·.2.2)

def DeadPartRule (S : World) (c : Cx) (k : Nat) (extra ptr : Bool) (ρ : Env) (p : Part) (t : Ty)
    (d : List Nat) (w : W) (prior : List Judge.Got) : Prop :=
  ∀ (g : Call) (st : St) (l : List (Val × Ty × VF)), carriedVF l = prior.map (·.v) →
    At c g ρ st w.f → Live S g k ρ st d → Carried g ρ st l →
    Ok c (defPartJ extra ptr p c w).2 →
    Safe (p.make st ρ .none) fun (v,s) =>
      ∃ g', Grown g g' ∧ At c g' ρ s (defPartJ extra ptr p c w).2.f ∧
        Live S g' k ρ s d ∧ Carried g' ρ s (l ++ [(v,t,(defPartJ extra ptr p c w).1.v)])

inductive DeadPartsRules (S : World) (c : Cx) (k : Nat) (extra ptr : Bool) (ρ : Env) (d : List Nat) :
    List Part → List Ty → W → List Judge.Got → Prop
  | nil : DeadPartsRules S c k extra ptr ρ d [] [] w prior
  | cons : DeadPartRule S c k extra ptr ρ p t d w prior →
      DeadPartsRules S c k extra ptr ρ d ps ts (defPartJ extra ptr p c w).2
        (prior ++ [(defPartJ extra ptr p c w).1]) →
      DeadPartsRules S c k extra ptr ρ d (p :: ps) (t :: ts) w prior

theorem def_parts_dead {S : World} {c : Cx} {k : Nat} {extra ptr : Bool} {ρ : Env}
    {ps : List Part} {ts : List Ty} {d : List Nat} {w : W} {prior : List Judge.Got}
    (rules : DeadPartsRules S c k extra ptr ρ d ps ts w prior)
    {g : Call} {st : St} {l : List (Val × Ty × VF)}
    (plan : carriedVF l = prior.map (·.v))
    (h : At c g ρ st w.f) (live : Live S g k ρ st d) (carry : Carried g ρ st l)
    (okParts : PartsOk c extra ptr ps w) :
    Safe (makes st ρ ps) fun (vs,s) =>
      ∃ g', Grown g g' ∧ At c g' ρ s (defPartsJ extra ptr ps c w).2.f ∧ Live S g' k ρ s d ∧
        vs.length = ts.length ∧ vs.length = (defPartsJ extra ptr ps c w).1.length ∧
        Carried g' ρ s (l ++ linked vs ts (defPartsJ extra ptr ps c w).1) := by
  induction rules generalizing g st l with
  | nil =>
    exact ⟨g,Grown.refl _,h,live,rfl,rfl,by simpa [linked,defPartsJ] using carry⟩
  | cons r rs ih =>
    rename_i p t w prior ps ts
    change Safe ((p.make st ρ .none).bind (fun (v,s) => (makes s ρ ps).bind fun (vs,s') => .ok (v :: vs,s'))) _
    refine Safe.bind (r g st l plan h live carry okParts.1) fun (v,s) _ ⟨g1,gr1,ha,hl,hc⟩ => ?_
    have plan' : carriedVF (l ++ [(v,t,(defPartJ extra ptr p c w).1.v)]) = (prior ++ [(defPartJ extra ptr p c w).1]).map (·.v) := by simp [carriedVF,List.map_append,← plan]
    refine Safe.bind (ih plan' ha hl hc okParts.2) fun (vs,s') _ ⟨g2,gr2,ha',hl',len1,len2,carry'⟩ => ?_
    rw [defPartsJ_cons]
    exact ⟨g2,gr1.trans gr2,ha',hl',by simp [len1],by simp [len2],by simpa [linked_cons,List.append_assoc] using carry'⟩


theorem dead_part_num_rule {S : World} {c : Cx} {k : Nat} {ρ : Env} {extra ptr : Bool} {d : List Nat} {e : NumE} {t : Ty} {w : W} {prior : List Judge.Got}
    (types : ∀ (g : Call) (st : St), At c g ρ st w.f → Live S g k ρ st d → NumTy c g ρ e)
    (ty : t.int = true ∨ t = .bool ∨ t = .void) : DeadPartRule S c k extra ptr ρ (.num e) t d w prior := by
  intro g st l plan h live carry ok
  have numTy := types g st h live
  exact (part_num_live h live carry live.settled numTy ty ok).map fun (v,s) ⟨ha,hl,hc⟩ =>
    ⟨g,Grown.refl _,ha,hl,hc⟩

theorem dead_part_fn_rule {S : World} {c : Cx} {k j : Nat} {ρ : Env} {extra ptr : Bool} {d : List Nat} {p : List Ty} {r : Ty} {w : W} {prior : List Judge.Got}
    (types : S.params j = p ∧ S.ret j = r) :
    DeadPartRule S c k extra ptr ρ (.fn j) (.fn p r) d w prior := by
  intro g st l plan h live carry _
  obtain ⟨hp,hr⟩ : g.S.params j = p ∧ g.S.ret j = r := by rw [live.world]; exact types
  have fit : Fits g.S false g.T (.code j []) (.fn p r) := .code (.inl rfl) hp hr (by simp) (by simp)
  have said : Said g ρ st (.code j []) (.fn p r) {has := .full,codes := [j]} := by
    refine ⟨⟨by simp,by simp,by simp [refs],?_,by simp [refs]⟩,by simp [refs]⟩
    intro a ha
    simp [codesOf] at ha
    rw [ha]
    simp
  exact ⟨g,Grown.refl _,h,live,carried_append carry fit said rfl⟩

theorem dead_part_take_copy_rule {S : World} {c : Cx} {k x : Nat} {ρ : Env} {extra ptr : Bool}
    {d : List Nat} {w : W} {prior : List Judge.Got}
    (own : c.D.own (handTy c x) = false) :
    DeadPartRule S c k extra ptr ρ (.take ⟨.var x,[]⟩ false) (handTy c x) d w prior := by
  intro g st l plan h live carry ok
  have okHand : Ok c (hand x c w).2 := by rwa [part_take_var_judge own.symm] at ok
  exact (part_take_copy_live h live carry (hand_full_ok okHand) own ok).map fun (v,s) ⟨ha,hl,hc⟩ =>
    ⟨g,Grown.refl _,ha,hl,hc⟩

theorem priorOff_actual {prior : List Judge.Got} {l : List (Val × Ty × VF)} {x : Nat}
    (check : priorOff x prior = true) (plan : carriedVF l = prior.map (·.v)) :
    ∀ v t A, (v,t,A) ∈ l → Off x A.loans := by
  intro v t A hm
  have h : A ∈ prior.map (·.v) := by rw [← plan]; exact List.mem_map.mpr ⟨(v,t,A),hm,rfl⟩
  obtain ⟨G,hG,eq⟩ := List.mem_map.mp h
  subst A
  intro loan hl
  have q := List.all_eq_true.mp (List.all_eq_true.mp check G hG) loan hl
  simpa using q

theorem dead_part_take_move_rule {S : World} {c : Cx} {k x : Nat} {ρ : Env} {extra ptr : Bool}
    {d : List Nat} {w : W} {prior : List Judge.Got}
    (rule : ∀ (g : Call) (st : St), At c g ρ st w.f → Live S g k ρ st d → HandMoveRule c g ρ st w x)
    (off : priorOff x prior = true) (own : c.D.own (handTy c x) = true) :
    DeadPartRule S c k extra ptr ρ (.take ⟨.var x,[]⟩ true) (handTy c x) d w prior := by
  intro g st l plan h live carry ok
  have okHand : Ok c (hand x c w).2 := by rwa [part_take_var_judge own.symm] at ok
  exact (part_take_move_live h live carry (hand_full_ok okHand) own ok (rule g st h live)
    (priorOff_actual off plan)).map fun (v,s) ⟨ha,hl,hc⟩ => ⟨g,Grown.refl _,ha,hl,hc⟩

theorem dead_part_lend_one_rule {S : World} {c : Cx} {k : Nat} {ρ : Env} {d : List Nat} {p : Place} {wr b : Bool} {u t : Ty} {w : W} {prior : List Judge.Got}
    (shape : Shape.part S k t (.lend p wr .one) = true) (view : views S.D t = true)
    (rules : ∀ (g : Call) (st : St), At c g ρ st w.f → Live S g k ρ st d →
      ReadType c g ρ p u b ∧
      ∃ ν, numOf ρ st ν ∧ Num.Holds (defPartJ false false (.lend p wr .one) c w).2.f.nums ν) :
    DeadPartRule S c k false false ρ (.lend p wr .one) t d w prior := by
  intro g st l plan h live carry ok
  obtain ⟨ty,num⟩ := rules g st h live
  have shape' : Shape.part g.S k t (.lend p wr .one) = true := by rw [live.world]; exact shape
  have view' : views g.S.D t = true := by rw [live.world]; exact view
  have full : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full :=
    fun _ root => lend_one_root_full root ok
  exact (part_lend_one_live h live carry ty full shape' view' ok num).map fun (v,s) ⟨ha,hl,hc⟩ =>
    ⟨g,Grown.refl _,ha,hl,hc⟩

#print axioms dead_part_lend_one_rule

#print axioms priorOff_actual
#print axioms def_parts_dead
#print axioms dead_part_num_rule
#print axioms dead_part_fn_rule
#print axioms dead_part_take_copy_rule
#print axioms dead_part_take_move_rule
end Ku.Event.Revised
