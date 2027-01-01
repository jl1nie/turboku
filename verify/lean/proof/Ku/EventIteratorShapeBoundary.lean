import Ku.Shape
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- These machine iterator views are not yet included in the executable
Shape predicate. Their local semantic proofs cannot by themselves be
counted as a completed case of the current Shape-checked program theorem. -/
theorem iterator_lend_shape_false (S : World) (k : Nat) (p : Place) (t : Ty) (wr : Bool) (as : View)
    (kind : as = .some_ ∨ as = .other ∨ as = .rest) :
    Shape.part S k t (.lend p wr as) = false := by
  cases e : Shape.place S k p with
  | none => simp [Shape.part,e]
  | some q =>
    obtain ⟨u,b,m⟩ := q
    rcases kind with rfl | rfl | rfl <;> cases b <;> simp [Shape.part,e]

/-- An ordinary reference is not a raw pointer in the current type
predicate. Replacing a compiler-generated walk pointer by a lent type
must be justified in Mean/Load, not by silently weakening Shape. -/
theorem shape_lend_ptr_false (S : World) (k : Nat) (p : Place) (t : Ty) (wr : Bool) (as : View) :
    Shape.part S k (.ptr t) (.lend p wr as) = false := by
  cases e : Shape.place S k p with
  | none => simp [Shape.part,e]
  | some q =>
    obtain ⟨u,b,m⟩ := q
    cases as <;> cases b <;> cases u <;> simp [Shape.part,e,Shape.gives,same]

#print axioms iterator_lend_shape_false
#print axioms shape_lend_ptr_false
end Ku.Event.Revised
