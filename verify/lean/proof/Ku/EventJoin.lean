import Ku.Kept
import Ku.Lend
import Ku.NumLink
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def reset (w : W) (i : Nat) : W := { w with gone := [], ends := false, now := i }

end Ku.Event.Revised
