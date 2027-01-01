import Ku.EventReached
import Ku.EventPastCall
namespace Ku.Cover
open Ku.Base Ku.Judge Ku.Event
set_option autoImplicit true

/-- A successful indirect dispatch selects a concrete code AND its
capture environment, not merely a possible code from a VF. -/
theorem who_value_inv {st : St} {ρ : Env} {x j : Nat} {vars : List (Nat × Nat)}
    (h : whoE st ρ (.val x) = .ok (j,vars)) :
    st.var ρ x = .ok (.code j vars) := by
  unfold whoE at h
  cases hv : st.var ρ x with
  | stop => simp [hv,bind,Got.bind] at h
  | bad e => simp [hv,bind,Got.bind] at h
  | ok v =>
    cases v <;> simp [hv,bind,Got.bind] at h
    rename_i k cap
    obtain ⟨rfl,rfl⟩ := h
    rfl

theorem actual_closure_unique {st : St} {ρ : Env} {x j k : Nat}
    {a b : List (Nat × Nat)}
    (first : whoE st ρ (.val x) = .ok (j,a))
    (second : whoE st ρ (.val x) = .ok (k,b)) : j = k ∧ a = b := by
  have h := first.symm.trans second
  simpa using h

theorem concrete_closure_codes {j : Nat} {vars : List (Nat × Nat)}
    {k : Nat} {other : List (Nat × Nat)}
    (h : (k,other) ∈ codesOf (.code j vars)) : k = j ∧ other = vars := by
  simpa [codesOf] using h

theorem concrete_closure_covered {g : Call} {ρ : Env} {st : St}
    {j : Nat} {vars : List (Nat × Nat)} {a : VF}
    (v : Val' g ρ st (.code j vars) a)
    (valid : ∀ why, a.has ≠ .bad why) :
    j ∈ a.codes ∧ ∀ p ∈ vars, ∃ l ∈ a.loans, Is g ρ st l.loc p.2 := by
  exact ⟨(v.codes (j,vars) (by simp [codesOf])).1,
    (v.codes (j,vars) (by simp [codesOf])).2 valid⟩

/-- For G: the selected concrete dispatch must be the one at this slot.
The reverse implication, from an abstract code set alone, is not used. -/
theorem running_cut_actual_slot {w : W} {isClo : Nat → Bool}
    {st : St} {ρ : Env} {j x : Nat} {vars : List (Nat × Nat)} {a : Loan}
    (run : w.running = some j) (loc : a.loc = .var x)
    (actual : whoE st ρ (.val x) = .ok (j,vars))
    (cut : runningCut w isClo a = true) :
    st.var ρ x = .ok (.code j vars) ∧ isClo x = true ∧ j ∈ (w.f.vs.getD x {}).codes := by
  obtain ⟨y,hy,hclo,hj⟩ := runningCut_slot run cut
  have eq : x = y := by simpa [loc] using hy
  subst y
  exact ⟨who_value_inv actual,hclo,hj⟩

#print axioms who_value_inv
#print axioms actual_closure_unique
#print axioms concrete_closure_codes
#print axioms concrete_closure_covered
#print axioms running_cut_actual_slot
end Ku.Cover
