import Ku.EventCheck
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem size_machine {pr : Prog} {rest : Rest} {fuel k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {n : NumE}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .size x n) :
    step pr rest fuel (.ev k i ρ) st = (do
      let (z, s) ← n.eval st ρ
      match ← s.var ρ x with
      | .ref o w wr (some (i, len)) born node =>
        if 0 ≤ z ∧ z ≤ len then do
          doneE rest k e (← s.write { o := ← ρ.obj x } (.ref o w wr (some (i, z.toNat)) born node)) ρ
        else if s.small then doneE rest k e s ρ else .stop
      | .none => .bad .empty
      | _ => .bad .shape) := by
  rw [step_ev hf he]
  simp only [evE, hw]
  rfl

/-- A size operation does not change the target, way, birth or node bit
of the reference; its bound decreases. -/
theorem size_bound {z : Int} {k : Nat} (h : 0 ≤ z ∧ z ≤ k) :
    (z.toNat : Int) = z ∧ z.toNat ≤ k := by omega

#print axioms size_machine
#print axioms size_bound
end Ku.Event
