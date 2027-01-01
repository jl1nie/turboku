import Ku.EventRead
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem change_machine {pr : Prog} {rest : Rest} {fuel k i : Nat}
    {fn : Fun} {e : Ev} {p : Place} {ρ : Env} {st : St} {n : NumE}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .change p n) :
    step pr rest fuel (.ev k i ρ) st = (do
      let (z, s) ← n.eval st ρ
      let (a, s) ← s.place ρ p
      match ← s.read a with
      | .list l _ =>
        let z : Int := match n with | .any => z % (l.length + 1) | _ => z
        if 0 ≤ z ∧ z ≤ l.length then doneE rest k e (← s.write a (.list l z.toNat)) ρ else .stop
      | .none => .bad .empty
      | _ => .bad .shape) := by
  rw [step_ev hf he]
  simp only [evE, hw]
  cases n <;> rfl

/-- The special .any case of change always selects a valid list length. -/
theorem change_any_bounds (z : Int) (l : List Val) :
    0 ≤ z % (l.length + 1 : Int) ∧ z % (l.length + 1 : Int) ≤ l.length := by
  have h : (0 : Int) < l.length + 1 := by omega
  exact ⟨Int.emod_nonneg _ (by omega), by have := Int.emod_lt_of_pos z h; omega⟩

#print axioms change_machine
#print axioms change_any_bounds
end Ku.Event
