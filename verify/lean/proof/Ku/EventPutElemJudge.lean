import Ku.Kept
import Ku.Lend
import Ku.NumLink
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000

def elemPlace (p : Place) (i : Idx) : Place := {p with way := p.way ++ [.elem i]}

def IdxReady (f : Fact) : Idx → Prop
  | .var x sure => sure = false ∧ (f.vs.getD x {}).has = .full
  | .lit _ sure => sure = false
  | _ => True

end Ku.Event.Revised
