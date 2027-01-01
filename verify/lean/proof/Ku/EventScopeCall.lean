import Ku.Kept
import Ku.Lend
import Ku.NumLink
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- Destructors are called from values rather than source .call events.
Their exact runtime identifiers require the owner-provenance invariant
in G; this check makes that remaining route explicit. -/
def cleanupScopeCheck (xs : List Nat) (l : List Val) : Bool :=
  l.all fun v => match v with | .own k _ => xs.contains k | _ => true

theorem cleanup_scope {xs : List Nat} {l : List Val} {k : Nat} {fields : List Val}
    (check : cleanupScopeCheck xs l = true) (h : .own k fields ∈ l) : k ∈ xs := by
  simp only [cleanupScopeCheck,List.all_eq_true] at check
  simpa using check (.own k fields) h

end Ku.Event.Revised
