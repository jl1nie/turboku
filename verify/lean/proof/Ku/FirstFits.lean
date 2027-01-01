import Ku.FirstIntoSites
import Ku.FirstEnds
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
  | .change q n => some (changeFit p C k i q n && changeTold p C k i q)
  | .def_ x how ps => some (defFit p C k i x how ps)
  | .put q x => some (putFit p C k i q x)
  | .begin_ x v => some (beginFit p C k i x v)
  | .end_ l | .turn l | .fail l => some (endFit p C k i l)
  | _ => none

def endWhy (c : Cx) : List Nat → W → List String
  | [],_ => []
  | x :: l,w =>
    let w' := ((endOneJ x c) w).2
    (if Ok c w' then [] else [" refused"]) ++ (if marksFit (some x) w.f w'.f then [] else [" marks"]) ++ (if w'.f.nums.has w.f.nums then [] else [" numbers"]) ++ endWhy c l w'

/-- What of it is not so, in the words of its conditions. -/
def siteWhy (p : Loaded) (C : Cert) (k i : Nat) : List String := match (mev p C k i).what with
  | .look _ true => [" deep"]
  | .change q _ => if changeTold p C k i q then [""] else [" told"]
  | .def_ x how ps =>
    let c := cx p C k
    let why := ((defConds p C k i x how ps).filter (!·.2)).map (·.1)
    let parts := partsWhy (S p) c k (bound C k i) (defExtra p C k i) (defPtr c x) ps (makeTypes (S p) (c.f.types.getD x .void) how ps) (start C k i) []
    if why.contains "parts" then parts.map (" part: " ++ ·) else why.map (" " ++ ·)
  | .put q x =>
    let form := match q.root,q.way with
      | .var _,[] => " variable "
      | _,_ => match element q with | some (_,.last) => " last " | some _ => " element " | none => " root "
    ((putConds p C k i q x).filter (!·.2)).map fun q => form ++ q.1
  | .begin_ x v => ((beginConds p C k i x v).filter (!·.2)).map fun q => " " ++ q.1
  | .end_ l | .turn l | .fail l => (endWhy (cx p C k) l ((cleanJ (mev p C k i).gone (cx p C k)) (start C k i)).2)
  | _ => [""]

def isTag : Do → Bool | .tag _ => true | _ => false

/-- For whoever looks for the reason. -/
def unfit (p : Loaded) (C : Cert) : List String := (functionScope p).flatMap fun k => (List.range (fn p k).evs.size).flatMap fun i =>
  if !((fc C k).facts.getD i none).isSome then [] else
    let what := ((((reprStr (mev p C k i).what).replace "\n" " ").splitOn " ").headD "").replace "Ku.Base.Do." ""
    (if isTag (mev p C k i).what || wayOk p C k i then [] else [s!"way {match (mev p C k i).by_ with | .any => "any" | .tag _ => "tag" | .when [] false _ => "number" | .when [] true _ => "all" | .when _ _ _ => "flags"}{if (after p C k i).ends then " ends" else ""}"]) ++
    (if siteFit p C k i == some false then (siteWhy p C k i).eraseDups.map fun s => s!"site {what}{s}" else []) ++
    if (siteFit p C k i).isNone && !plainControl (mev p C k i).what then [s!"open {what}"] else []

end Ku.First
