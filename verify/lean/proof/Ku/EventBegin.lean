import Ku.Kept
import Ku.Lend
import Ku.NumLink
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-! F, begin: the exact pair of local actions before the common suffix. -/

/-- The two updates commute: unsay only alters flags, not variable values. -/
theorem begin_reorder (x : Nat) :
    (do setV x {}; unsay x : J Unit) = (do unsay x; setV x { has := .none }) := by
  funext c w
  let A : Fact → Fact := fun f => { f with vs := f.vs.setIfInBounds x {} }
  let B : Fact → Fact := fun f => if f.flags.isEmpty then f else
    { f with flags := (f.flags.filter (·.1 != x)).map fun (y, l) => (y, l.map (·.filter (· != x))) }
  change ((), { w with f := B (A w.f) }) =
    ((), { w with f := A (B w.f) })
  by_cases h : w.f.flags = [] <;> simp [A, B, h]

end Ku.Event
