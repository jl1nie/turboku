import Ku.Kept
import Ku.Lend
import Ku.NumLink
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

abbrev newVarG (g : Call) (k x : Nat) : Call := {g with T := g.T.push ⟨g.S.ty k x,false,false⟩}

end Ku.Event.Revised
