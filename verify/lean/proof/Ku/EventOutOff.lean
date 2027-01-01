import Ku.Kept
import Ku.Lend
import Ku.NumLink
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem other_outs_eq (c : Cx) (l : Loc) (f : Fact) : (c.other l f).outs = f.outs := by
  cases l <;> rfl

end Ku.Event.Revised
