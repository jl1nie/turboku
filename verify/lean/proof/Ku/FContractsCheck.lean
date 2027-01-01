import Lean
import Ku.FContracts
/-! # The lists of `FContracts.lean` are complete

It imports `Lean` itself: a cut-down distribution without `Lean.olean` cannot build this one file. Nothing imports it. -/
namespace Ku.Event.Revised.Contracts
open Lean Meta Elab Command

/-- The predicates in the fields of `FLocalContracts`, and in the fields of those. -/
partial def asked (env : Environment) : List Name → NameSet → NameSet → NameSet
  | [], _, out => out
  | n :: todo, seen, out =>
    if seen.contains n then asked env todo seen out else
    let used := match env.find? n with
      | some (.inductInfo v) => v.ctors.flatMap fun c => match env.find? c with | some k => k.type.getUsedConstants.toList | none => []
      | some (.defnInfo d) => if [``EventSites, ``EndSites, ``ControlSites, ``OpenTakeRule].contains n then d.value.getUsedConstants.toList else
          -- a definition by recursion has its body in `_f`
          if [``OpenNamesRules, ``OpenTakenParts, ``TakenGetsRules, ``TakenThere].contains n then match env.find? (n ++ `_f) with | some (.defnInfo d) => d.value.getUsedConstants.toList | _ => [] else []
      | _ => []
    let used := used.filter fun d => (`Ku).isPrefixOf d && !d.isInternal
    asked env (used ++ todo) (seen.insert n) (used.foldl .insert out)

run_cmd liftTermElabM do
  let env ← getEnv
  let all := shape ++ words ++ g ++ h ++ i ++ sides
  let mut found : NameSet := {}
  for n in asked env [``FLocalContracts] {} {} do
    let prop ← forallTelescopeReducing (← getConstInfo n).type fun _ b => return (← whnf b) == .sort .zero
    unless prop do continue
    if (n.getString!).endsWith "Site" then continue
    found := found.insert n
    unless all.contains n do throwError "{n} is asked for and in no list"
  for n in all do unless found.contains n || n == ``FLocalContracts do throwError "{n} is in a list and not asked for"
  unless all.length == (all.foldl NameSet.insert {}).size do throwError "a name is in two lists"

end Ku.Event.Revised.Contracts
