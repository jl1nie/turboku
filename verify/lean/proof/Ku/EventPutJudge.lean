import Ku.Kept
import Ku.Lend
import Ku.NumLink
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def putStoresJ (r : Found) (G : Judge.Got) (base : Judge.Base) : J Unit := do
  for a in r.at_ do store a G r.ty false (r.at_.length == 1 && a.way.isEmpty) base

theorem judge_bind_ite {α β : Type} {p : Prop} [Decidable p]
    {x y : J α} {f : α → J β} :
    ((if p then x else y) >>= f) = (if p then x >>= f else y >>= f) := by
  split <;> rfl

def putStoresW (c : Cx) (r : Found) (G : Judge.Got) (b : Judge.Base) (w : W) :=
  (putStoresJ r G b c w).2

end Ku.Event.Revised
