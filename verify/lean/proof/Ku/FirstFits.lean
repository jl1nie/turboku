import Ku.FirstChange
import Ku.FirstCertify

/-! # Which events of an accepted program have what their sites ask for, and why the others do not -/
namespace Ku.First
open Ku Ku.Base Ku.Judge Ku.Cover Ku.Event Ku.Event.Revised
set_option autoImplicit false

/-- What is computed for the event alone. Nothing is computed yet for the names that say so. -/
def siteFit (p : Loaded) (C : Cert) (k i : Nat) : Option Bool := match (mev p C k i).what with
  | .aim q => some (aimFit p C k i q)
  | .look q d => some (lookFit p C k i q d)
  | .check a n le sure => some (checkFit p C k i a n le sure)
  | .size x n => some (sizeFit p C k i x n)
  | .tag q => some (tagFit p C k i q)
  | .change q n => some (changeFit p C k i q n)
  | _ => none

def isTag : Do → Bool | .tag _ => true | _ => false

/-- For whoever looks for the reason. -/
def unfit (p : Loaded) (C : Cert) : List String := (functionScope p).flatMap fun k => (List.range (fn p k).evs.size).flatMap fun i =>
  if !((fc C k).facts.getD i none).isSome then [] else
    let what := ((reprStr (mev p C k i).what).splitOn " ").headD ""
    (if isTag (mev p C k i).what || wayOk p C k i then [] else [s!"way {match (mev p C k i).by_ with | .any => "any" | .tag _ => "tag" | .when [] false _ => "number" | .when [] true _ => "all" | .when _ _ _ => "flags"}{if (after p C k i).ends then " ends" else ""}"]) ++
    (if siteFit p C k i == some false then [s!"site {what}{match (mev p C k i).what with | .look _ true => " deep" | _ => ""}"] else []) ++
    if (siteFit p C k i).isNone && !plainControl (mev p C k i).what then [s!"open {what}"] else []

end Ku.First
