import Ku.Shape
namespace Ku.Event.Revised
open Ku.Base Ku.Cover
set_option autoImplicit true

/-- A typed place cannot use the raw-pointer beside step. This is a
consequence of the existing Shape inspection, not an additional
restriction on accepted typed puts. -/
theorem shape_way_no_near {S : World} {k : Nat} {q r : Ty × Bool × Bool}
    {l : List Step} (h : Shape.way S k q l = some r) :
    Step.elem Idx.near ∉ l := by
  induction l generalizing q with
  | nil => simp
  | cons a l ih =>
    cases hs : Shape.step S k q a with
    | none => simp [Shape.way,hs] at h
    | some v =>
      have ht : Shape.way S k v l = some r := by simpa [Shape.way,hs] using h
      have hn : a ≠ Step.elem Idx.near := by
        intro e
        subst a
        obtain ⟨t,b,m⟩ := q
        simp [Shape.step,Shape.index,stepTy] at hs
      simp [Ne.symm hn,ih ht]

theorem shape_place_no_near {S : World} {k : Nat} {p : Place} {r : Ty × Bool × Bool}
    (h : Shape.place S k p = some r) : Step.elem Idx.near ∉ p.way := by
  unfold Shape.place at h
  cases hr : Shape.root S k p.root with
  | none => simp [hr] at h
  | some t => exact shape_way_no_near (by simpa [hr] using h)

theorem typed_elem_not_near {D : Ku.Defs} {t u : Ty} {b : Bool} {i : Idx}
    (h : stepTy D (t,b) (.elem i) = some (u,false)) : i ≠ .near := by
  rintro rfl
  simp [stepTy] at h

#print axioms shape_way_no_near
#print axioms shape_place_no_near
#print axioms typed_elem_not_near
end Ku.Event.Revised
