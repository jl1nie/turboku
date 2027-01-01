import Ku.Kept
import Ku.Lend
import Ku.NumLink
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem shp_junk_tup_or_num (z : Shp) : z = .num ∨ ∃ l, z.junk = .tup l := by
  cases z with
  | num => exact .inl rfl
  | nil => exact .inr ⟨[], rfl⟩
  | cons a r => simp only [Shp.junk]; split <;> exact .inr ⟨_,rfl⟩

/-- C's current shape check explicitly rules out bare, so there is no
accepted typed bare Make case in F. -/
theorem bare_shape_false (S : World) (k : Nat) (t : Ty) (tag : Nat) (ps : List Part) :
    Shape.make S k t (.bare tag) ps = false := rfl

end Ku.Event.Revised
