import Ku.EventZeroFit
namespace Ku.Cover
open Ku.Base
set_option autoImplicit true

/-- Begin before the owner-aware Mean change, for direct comparison. -/
def oldBeginValue (D : Defs) (t : Ty) : Val :=
  if Mean.hasArray D t then Mean.zero D Defs.deep t else .none

def needsOwnedBegin (D : Defs) (t : Ty) : Bool :=
  Mean.hasArray D t && Mean.unmade D Defs.deep t

/-- The changed begin initializer is byte-for-byte the old value on
all types outside the executable affected-type selection. -/
theorem begin_same_unaffected {D : Defs} {t : Ty} (h : needsOwnedBegin D t = false) :
    beginValue D t = oldBeginValue D t := by
  unfold needsOwnedBegin at h
  unfold beginValue oldBeginValue
  cases a : Mean.hasArray D t <;> cases b : Mean.unmade D Defs.deep t <;> simp_all

theorem begin_changed_selected {D : Defs} {t : Ty} (h : beginValue D t ≠ oldBeginValue D t) :
    needsOwnedBegin D t = true := by
  cases e : needsOwnedBegin D t
  · exact (h (begin_same_unaffected e)).elim
  · rfl

/-- For a selected type the new actual initial value is none, not a
merely reclassified initialized value. -/
theorem begin_selected_none {D : Defs} {t : Ty} (h : needsOwnedBegin D t = true) :
    beginValue D t = .none := by
  unfold needsOwnedBegin at h
  simp only [Bool.and_eq_true] at h
  have hu := h.2
  exact begin_value_owned_none hu

#print axioms begin_same_unaffected
#print axioms begin_changed_selected
#print axioms begin_selected_none
end Ku.Cover
