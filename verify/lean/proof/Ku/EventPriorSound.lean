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

/-- The same prefix check for arguments whose actual hand moves an owner. -/
def CallPriorPlan (c : Cx) : List Nat → W → List Judge.Got → Prop
  | [], _, _ => True
  | x::xs,w,prior =>
    (c.D.own (c.f.types.getD x .void) = true → priorOff x prior = true) ∧
    CallPriorPlan c xs (hand x c w).2 (prior ++ [(hand x c w).1])

theorem priorCallBad_sound {c : Cx} {xs : List Nat} {w : W} {prior : List Judge.Got} {i : Nat}
    (h : priorCallBad c xs w prior i = []) : CallPriorPlan c xs w prior := by
  induction xs generalizing w prior i with
  | nil => trivial
  | cons x xs ih =>
    simp only [priorCallBad,List.append_eq_nil_iff] at h
    refine ⟨?_,ih h.2⟩
    intro own
    by_cases off : priorOff x prior = true
    · exact off
    · have own' : c.D.own (c.f.types[x]?.getD .void) = true := by simpa using own
      simp [own',off] at h

theorem callPriorCheck_sound {c : Cx} {xs : List Nat} {w : W}
    (h : callPriorCheck c xs w = true) : CallPriorPlan c xs w [] := by
  apply priorCallBad_sound (i := 0)
  simpa [callPriorCheck] using h

/-- Same whole-move prefix requirement for open. This does not claim the
path-wise nested take or final spend/apart preserves all held values. -/
def OpenPriorPlan (c : Cx) (asked : Option (Place × List Nat × List Loc)) :
    List (Nat × Part) → W → List Judge.Got → Prop
  | [], _, _ => True
  | (_,p)::ps,w,prior =>
    let w := {w with f := {w.f with asked}}
    (∀ x, wholeMove p = some x → priorOff x prior = true) ∧
    OpenPriorPlan c asked ps (part p true c w).2 (prior ++ [(part p true c w).1])

theorem priorOpenBad_sound {c : Cx} {asked : Option (Place × List Nat × List Loc)}
    {ps : List (Nat × Part)} {w : W} {prior : List Judge.Got} {i : Nat}
    (h : priorOpenBad c asked ps w prior i = []) : OpenPriorPlan c asked ps w prior := by
  induction ps generalizing w prior i with
  | nil => trivial
  | cons p ps ih =>
    obtain ⟨x,p⟩ := p
    simp only [priorOpenBad,List.append_eq_nil_iff] at h
    refine ⟨?_,ih h.2⟩
    intro x hx
    rw [hx] at h
    by_cases off : priorOff x prior = true
    · exact off
    · simp [off] at h

theorem openPriorCheck_sound {c : Cx} {p : Place} {ps : List (Nat × Part)} {w : W}
    (h : openPriorCheck c p ps w = true) :
    let s := (there p false c w).2
    OpenPriorPlan c s.f.asked ps s [] := by
  apply priorOpenBad_sound (i := 0)
  simpa [openPriorCheck] using h

#print axioms priorCallBad_sound
#print axioms callPriorCheck_sound
#print axioms priorOpenBad_sound
#print axioms openPriorCheck_sound

#print axioms priorPart_eq
#print axioms priorDefBad_sound
#print axioms defPriorCheck_sound
end Ku.Event.Revised
