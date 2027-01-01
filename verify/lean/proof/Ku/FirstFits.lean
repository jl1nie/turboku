import Ku.FirstIntoSites
import Ku.FirstDeep
import Ku.FirstCall
import Ku.FirstCertify

/-! # Which events of an accepted program have what their sites ask for, and why the others do not -/
namespace Ku.First
open Ku Ku.Base Ku.Judge Ku.Cover Ku.Event Ku.Event.Revised
set_option autoImplicit false

/-- What is computed for the event alone. Nothing is computed yet for the names that say so. -/
def siteFit (p : Loaded) (C : Cert) (k i : Nat) : Option Bool := match (mev p C k i).what with
  | .aim q => some (aimFit p C k i q)
  | .look q d => some (seeFit p C k i q d)
  | .check a n le sure => some (checkFit p C k i a n le sure)
  | .size x n => some (sizeFit p C k i x n)
  | .tag q => some (tagFit p C k i q)
  | .change q n => some (changeFit p C k i q n && changeTold p C k i q)
  | .def_ x how ps => some (defFit p C k i x how ps)
  | .put q x => some (putFit p C k i q x)
  | .begin_ x v => some (beginFit p C k i x v)
  | .end_ l | .turn l | .fail l => some (endFit p C k i l)
  | .open_ q names apart => some (anyOpenFit p C k i q names apart)
  | .drop x => some (dropFit p C k i x)
  | .ret x => some (retFit p C k i x)
  | .call r f args => some (callFit p C k i r f args)
  | _ => none

def endWhy (c : Cx) : List Nat → W → List String
  | [],_ => []
  | x :: l,w =>
    let w' := ((endOneJ x c) w).2
    (if Ok c w' then [] else [" refused"]) ++ (if marksFit (some x) w.f w'.f then [] else [" marks"]) ++ (if without x w.f.nums w'.f.nums then [] else [" numbers"]) ++ endWhy c l w'

/-- What form of it there is, for the names that nothing is computed for. -/
def openForm (p : Loaded) (C : Cert) (k i : Nat) : String := match (mev p C k i).what with
  | .open_ q names apart =>
    let c := cx p C k
    let f := fact C k i
    let way := if q.way.isEmpty then " root" else if q.way == [.to] then " through" else " place"
    let ty := match tyOf c q with | some (.enum ..,false) => " enum" | some (_,false) => "" | _ => " bare"
    let asked := match f.asked with | none => " unasked" | some (r,l,v) => if r == q then (if l.length == 1 then " asked" else s!" asked of {l.length}") ++ (if v == [rootLoc q.root] then "" else " elsewhere") else " asked other"
    let kinds := (names.map fun x => match x.2 with | .num _ => " num" | .take _ true => " out" | .take _ false => " copy" | .lend .. => " lend" | _ => " other").eraseDups
    let steps := (names.flatMap fun x => match x.2 with
      | .num (.cut _ _ (.at_ r)) | .take r _ | .lend r .. => if r.root == q.root && r.way.take q.way.length == q.way then [if r.way.length == q.way.length then " whole" else if r.way.length == q.way.length + 1 then "" else " further"] else [" else"]
      | _ => [" else"]).eraseDups.filter (· != "")
    way ++ ty ++ asked ++ String.join kinds ++ String.join steps ++ (if apart then (if c.D.own (match tyOf c q with | some (t,_) => t | none => .void) then " apart owner" else " apart") else "")
  | .swap x q y => if q.way.isEmpty then " root" else match q.way.getLast? with | some (.elem _) => " element" | _ => " place"
  | _ => ""

def openWhy (p : Loaded) (C : Cert) (k i : Nat) (q : Place) (names : List (Nat × Part)) (apart : Bool) : List String :=
  let c := cx p C k
  let form := openForm p C k i
  let say (l : List (String × Bool)) (more : List String) := ((l.filter (!·.2)).map (·.1)).flatMap fun w => if w == "names" || w == "gets" then more else [w]
  match q with
  | ⟨.var y,[]⟩ =>
    let H := openHead p C k i y
    (if names.any (fun x => tookPart x.2) then match takesOf names with
      | some l => say (takenConds p C k i y l apart) (getsWhy c (mfun p C k) (mev p C k i) (dead C k i) (bound C k i) y (openTakenGots c y l (start C k i)) (takenLeft p C k i y l apart))
      | none => ["another name"]
    else say (openConds p C k i y names apart) (namesWhy (S p) c k (mfun p C k) (mev p C k i) (dead C k i) y H.1.1 (openHolds c (names.map (·.1))) H.1.2.2.1 names H.2)).map fun w => s!" {w}:{form}"
  | _ => [" elsewhere:" ++ form]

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
  | .open_ q names apart => openWhy p C k i q names apart
  | .call r f args => ((callConds p C k i r f args).filter (!·.2)).flatMap fun q => if q.1 == "handed" then (argsWhy (cx p C k) args (start C k i) []).map (" handed: " ++ ·) else [" " ++ q.1]
  | .end_ l | .turn l | .fail l => (endWhy (cx p C k) l ((cleanJ (mev p C k i).gone (cx p C k)) (start C k i)).2)
  | _ => [""]

def isTag : Do → Bool | .tag _ => true | _ => false

/-- For whoever looks for the reason. -/
def unfit (p : Loaded) (C : Cert) : List String := (functionScope p).flatMap fun k => (List.range (fn p k).evs.size).flatMap fun i =>
  if !((fc C k).facts.getD i none).isSome then [] else
    let what := ((((reprStr (mev p C k i).what).replace "\n" " ").splitOn " ").headD "").replace "Ku.Base.Do." ""
    (if isTag (mev p C k i).what || wayOk p C k i then [] else [s!"way {match (mev p C k i).by_ with | .any => "any" | .tag _ => "tag" | .when [] false _ => "number" | .when [] true _ => "all" | .when _ _ _ => "flags"}{if (after p C k i).ends then " ends" else ""}"]) ++
    (if siteFit p C k i == some false then (siteWhy p C k i).eraseDups.map fun s => s!"site {what}{s}" else []) ++
    if (siteFit p C k i).isNone && !plainControl (mev p C k i).what then [s!"open {what}{openForm p C k i}"] else []

end Ku.First
