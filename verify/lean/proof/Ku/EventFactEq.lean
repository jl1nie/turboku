import Ku.Judge

/-! Two facts, and two states of the judge, can be compared. -/

namespace Ku.Event.Revised
open Ku.Judge
deriving instance DecidableEq for Fact
deriving instance DecidableEq for W
end Ku.Event.Revised
