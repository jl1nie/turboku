import Ku.EventRebind
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def NoVarLoan (a : Loan) : Prop := ∀ x, a.loc ≠ .var x
def NoVarVF (v : VF) : Prop := ∀ a ∈ v.loans, NoVarLoan a
def NoVarOuts (f : Fact) : Prop := ∀ l v, (l,v) ∈ f.outs → NoVarVF v

theorem noVar_off {f : Fact} (h : NoVarOuts f) : OutOff x f :=
  fun l v hv a ha => h l v hv a ha x

theorem noVar_join {a b : VF} (ha : NoVarVF a) (hb : NoVarVF b) :
    NoVarVF (a.join b) := by
  intro l hl
  rcases mem_un.mp hl with h | h
  · exact ha _ h
  · exact hb _ h

theorem noVar_joinKey {a b : List (Loc × VF)}
    (ha : ∀ p ∈ a, NoVarVF p.2) (hb : ∀ p ∈ b, NoVarVF p.2) :
    ∀ p ∈ joinKey VF.join a b, NoVarVF p.2 := by
  unfold joinKey
  induction b generalizing a with
  | nil => exact ha
  | cons p ps ih =>
    obtain ⟨k,x⟩ := p
    simp only [List.foldl_cons]
    apply ih
    · split
      · intro p hp
        obtain ⟨⟨l,v⟩,hv,he⟩ := List.mem_map.mp hp
        dsimp only at he
        by_cases h : l = k
        · simp [h] at he; rw [← he]
          exact noVar_join (ha _ hv) (hb (k,x) (by simp))
        · simp [h] at he; rw [← he]
          exact ha _ hv
      · intro p hp
        rcases List.mem_append.mp hp with hm | hm
        · exact ha _ hm
        · cases List.mem_singleton.mp hm
          exact hb (k,x) (by simp)
    · intro p hp
      exact hb _ (by simp [hp])

theorem leftOut_noVar {c : Cx} {now : Nat} {a : Loan} {how : Hit} {v : VF}
    (h : NoVarVF v) : NoVarVF (c.leftOut now a how v) := by
  intro l hl
  exact h _ (by rwa [← (less_leftOut (c := c) (now := now) (a := a) (how := how) (v := v)).1])

/-- The actual rule R6 in intoOut rejects every .var loan, even if the
value will become bad later or will be overwritten after the loop. -/
theorem out_check {c : Cx} {v : VF} {P : W → Prop} :
    Tri c P (v.loans.forM fun m => do if let .var x := m.loc then err s!"R6 what the caller has would keep a view of {x}")
      fun _ w => P w ∧ NoVarVF v := by
  apply tri_forM (Z := NoVarLoan)
  intro a ha
  cases h : a.loc
  · exact tri_err
  all_goals
    exact tri_pure fun w hp => ⟨hp,fun x he => by rw [h] at he; cases he⟩

/-- The only operation that introduces an entry to Fact.outs preserves
the stronger no-variable-loan invariant in any accepted transition. -/
theorem intoOut_noVar {c : Cx} {l : Loc} {v : VF} {only : Bool} :
    Tri c (fun w => NoVarOuts w.f) (intoOut l v only)
      fun _ w => NoVarOuts w.f ∧ NoVarVF v := by
  unfold intoOut
  refine tri_bind out_check fun _ => ?_
  refine tri_bind ((tri_toldIn (F := fun f => NoVarOuts f ∧ NoVarVF v)).post fun _ _ h => h.1) fun _ => ?_
  cases only
  · simp only [Bool.false_eq_true,ite_false]
    refine tri_upd fun w h => ⟨?_,h.2⟩
    intro l0 u hu
    exact noVar_joinKey (a := w.f.outs) (b := [(l,{v with has := .full})])
      (fun p hp => h.1 p.1 p.2 (by simpa using hp)) (fun p hp => by cases List.mem_singleton.mp hp; exact h.2) (l0,u) hu
  · simp only [ite_true]
    refine tri_bind (Q := fun _ w => NoVarOuts w.f ∧ NoVarVF v) (tri_upd (fun w h => h)) fun _ => tri_upd fun w h => ⟨?_,h.2⟩
    intro l0 u hu
    exact noVar_joinKey (a := w.f.outs.filter (·.1 != l)) (b := [(l,{v with has := .full})])
      (fun p hp => h.1 p.1 p.2 (by simpa using (List.mem_filter.mp hp).1))
      (fun p hp => by cases List.mem_singleton.mp hp; exact h.2) (l0,u) hu

theorem join_outs_noVar {a b : Fact} (ha : NoVarOuts a) (hb : NoVarOuts b) :
    NoVarOuts (a.join b) := by
  intro l v hv
  exact noVar_joinKey (fun p hp => ha p.1 p.2 (by simpa using hp)) (fun p hp => hb p.1 p.2 (by simpa using hp)) (l,v) hv

#print axioms out_check
#print axioms intoOut_noVar
#print axioms join_outs_noVar
end Ku.Event.Revised

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem other_outs_eq (c : Cx) (l : Loc) (f : Fact) : (c.other l f).outs = f.outs := by
  cases l <;> rfl

theorem actOn_outs_noVar {c : Cx} {now : Nat} {a : Loan} {how : Hit} {by_ : List Nat} {busy : Bool} {f : Fact}
    (h : NoVarOuts f) : NoVarOuts (c.actOn now a how by_ busy f) := by
  unfold Cx.actOn
  by_cases hr : (how == .read) = true
  · simp only [hr,ite_true]
    cases busy <;> exact h
  · simp only [hr,Bool.false_eq_true,ite_false]
    cases busy
    · intro l v hv
      apply h l v
      simpa [other_outs_eq] using hv
    · intro l v hv
      have hm : (l,v) ∈ f.outs.map (fun (k,v) => (k,c.leftOut now a how v)) := by
        simpa [other_outs_eq] using hv
      obtain ⟨⟨l0,v0⟩,h0,ee⟩ := List.mem_map.mp hm
      cases ee
      exact leftOut_noVar (h _ v0 h0)

#print axioms actOn_outs_noVar
end Ku.Event.Revised
