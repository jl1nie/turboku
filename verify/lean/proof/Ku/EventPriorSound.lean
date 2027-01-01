import Ku.EventDefPartsDead
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem priorPart_eq (extra ptr : Bool) (p : Part) : priorDefPartJ extra ptr p = defPartJ extra ptr p := rfl

/-- I's result is indexed by exactly the prefix state and returned Got
sequence. In particular there is no quantification over unrelated Facts. -/
def DefPriorPlan (c : Cx) (extra ptr : Bool) : List Part → W → List Judge.Got → Prop
  | [], _, _ => True
  | p::ps,w,prior =>
    (∀ x, wholeMove p = some x → priorOff x prior = true) ∧
    DefPriorPlan c extra ptr ps (defPartJ extra ptr p c w).2 (prior ++ [(defPartJ extra ptr p c w).1])

theorem priorDefBad_sound {c : Cx} {extra ptr : Bool} {ps : List Part} {w : W} {prior : List Judge.Got} {i : Nat}
    (h : priorDefBad c extra ptr ps w prior i = []) : DefPriorPlan c extra ptr ps w prior := by
  induction ps generalizing w prior i with
  | nil => trivial
  | cons p ps ih =>
    simp only [priorDefBad,List.append_eq_nil_iff] at h
    refine ⟨?_,?_⟩
    · intro x hx
      rw [hx] at h
      by_cases he : priorOff x prior = true
      · exact he
      · simp [he] at h
    · exact ih (by simpa only [priorPart_eq] using h.2)

theorem defPriorCheck_sound {c : Cx} {extra ptr : Bool} {ps : List Part} {w : W}
    (h : defPriorCheck c extra ptr ps w = true) : DefPriorPlan c extra ptr ps w [] := by
  apply priorDefBad_sound (i := 0)
  simpa [defPriorCheck] using h

#print axioms priorPart_eq
#print axioms priorDefBad_sound
#print axioms defPriorCheck_sound
end Ku.Event.Revised
