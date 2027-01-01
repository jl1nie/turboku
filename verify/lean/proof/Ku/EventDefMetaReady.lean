import Ku.Kept
import Ku.Lend
import Ku.NumLink
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1500000

/-- Lend, text, new and function parts cannot be interpreted as
integer addresses. This discharges metaReady directly for many
reference-valued def events, with no whole-type exclusion. -/
def addressFreePart : Part → Bool
  | .num _ | .take .. => false
  | _ => true

end Ku.Event.Revised
