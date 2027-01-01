import Ku.EventZeroFit
open Ku Ku.Cover Ku.Base
theorem no_ref_arr (S : World) (T : Objs) (H : Bool) :
  ¬ Fits S H T (.ref 0 [] false (some (0,16)) 0 false) (.arr 16 .u8) := by
  intro h
  cases h
theorem no_ptr_zero (S : World) (T : Objs) :
  ¬ Fits S false T (Mean.zero S.D Defs.deep (.ptr .u8)) (.ptr .u8) := by
  intro h
  have he : Mean.zero S.D Defs.deep (.ptr .u8) = .int 0 := rfl
  rw [he] at h
  cases h with
  | int h => simp [Ty.int] at h
#print axioms no_ref_arr
#print axioms no_ptr_zero
