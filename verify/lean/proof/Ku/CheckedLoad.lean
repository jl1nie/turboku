import Ku.EventEachCursor
import Ku.EventNicheRewrite
/-! # The loader that the final theorem speaks of

Three corrections go together: the judge's own (`Judge.lean`: an arena somewhere in a value, and the closure that runs meanwhile), the
type of the slot of a typed `each` (`loadEachCandidate`), and the events of a niche that is taken apart (`normalizeBareEvents`). This
file only puts the last two in their order, as the comparison of all programs did. -/
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover

/-- With the events of the compiler (mode 0) nothing is rewritten: then it is the old loader's program, with the types of the slots. -/
def loadChecked (c : String) (mode : Nat) : Except String Loaded := do
  let p ← loadEachCandidate c mode
  return if mode == 0 then p else normalizeBareEvents p

end Ku.Event.Revised
