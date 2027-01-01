import Ku.EventDefTailGeneral
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- Judge's defLit is the exact integer produced by the actual machine
part and Make.same, without a separate post-value condition. -/
theorem def_lit_actual {st s : St} {ρ : Env} {how : Make} {ps : List Part} {vs : List Val} {v : Val} {z : Int}
    (made : makes st ρ ps = .ok (vs,s)) (build : built s ρ how vs = .ok v)
    (lit : defLit how ps = some z) : v = .int z := by
  cases how <;> try (simp [defLit] at lit; done)
  case same =>
    cases ps with
    | nil => simp [defLit] at lit
    | cons p ps =>
      cases ps with
      | cons => simp [defLit] at lit
      | nil =>
        cases p <;> simp [defLit] at lit
        case num e =>
          cases e <;> simp [defLit] at lit
          rename_i n
          subst z
          simp [makes,Part.make,NumE.eval,bind,Got.bind] at made
          obtain ⟨rfl,rfl⟩ := made
          simpa [built] using build.symm

#print axioms def_lit_actual
end Ku.Event.Revised
