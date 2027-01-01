import Ku.EventScope
import Ku.EventBareMake
import Ku.EventEachCursor
/-! Which events of a dump do not fit their types: one line for each kind, with how many and an example. -/
namespace Ku
partial def Ty.scopeWord : Ty → Ty
  | .usize => .u16
  | .ptr t => .ptr t.scopeWord | .lent t m => .lent t.scopeWord m | .ref t => .ref t.scopeWord | .arr n t => .arr n t.scopeWord | .slice t m => .slice t.scopeWord m | .list n t => .list n t.scopeWord
  | .fn p r => .fn (p.map scopeWord) r.scopeWord | .clo p r => .clo (p.map scopeWord) r.scopeWord
  | .struct n l => .struct n (l.map scopeWord) | .enum n l => .enum n (l.map scopeWord)
  | t => t
def Defs.scopeWords (D : Defs) : Defs := { D with structs := D.structs.map fun s => { s with fields := s.fields.map fun (n, t) => (n, t.scopeWord) }, enums := D.enums.map fun e => { e with variants := e.variants.map fun (n, l) => (n, l.map (·.scopeWord)) } }
end Ku
open Ku Ku.Judge Ku.Cover in
def scopeWorld (p : Loaded) : World :=
  let f (k : Nat) : FunI := p.fs.getD k default
  let ty (k x : Nat) : Ty := ((f k).types.getD x .void).scopeWord
  { D := p.D.scopeWords, ty, params := fun k => (f k).params.map (ty k),
    ret := fun k => match (f k).sig with
      | some s => s.ret.scopeWord
      | none => ((f k).evs.toList.findSome? fun e => match e.what with | .ret (some x) => some (ty k x) | _ => none).getD .void
    globs := p.case.pr.globs.length, glob := fun g => (p.D.globals.getD (g - 1) default).ty.scopeWord }
/-- The events that somebody gets to. -/
partial def scopeReachEvents (evs : Array Ku.Mean.Node) (todo : List Nat) (seen : Array Bool) : Array Bool := match todo with
  | [] => seen
  | i :: r => if seen.getD i true then scopeReachEvents evs r seen else scopeReachEvents evs ((evs.getD i default).to ++ r) (seen.setIfInBounds i true)

open Ku Ku.Base Ku.Judge Ku.Event.Revised

def scopeFailures (p : Loaded) (mark : Bool) : Nat := Id.run do
  let S := scopeWorld p
  let xs := functionScope p
  let mut failed := 0
  for (f,k) in p.fs.zipIdx do
    if f.prim != .no || !xs.contains k || (mark && f.name == "arena.mark") then continue
    let seen := scopeReachEvents f.evs [0] (f.evs.map fun _ => false)
    for (e,i) in f.evs.zipIdx do if seen.getD i false then
      if (evShapeExtended S k (Mean.machineWhat p.D f.types e.what)).isSome then failed := failed+1
  return failed

def machineClean (line : String) : Bool :=
  let lost := (((line.splitOn " lost ").getD 1 "").splitOn " ").headD ""
  let bad := (line.splitOn " ").getLastD ""
  lost == "0" && bad == "0"

def main (args : List String) : IO Unit := do
  let mut programs := 0; let mut missing := 0; let mut selected := 0; let mut selectedSlots := 0
  let mut oldAccept := 0; let mut newAccept := 0
  let mut oldYesNewNo := 0; let mut oldNoNewYes := 0
  let mut oldOk := 0; let mut newOk := 0
  let mut pairedOldOk := 0; let mut pairedNewOk := 0; let mut machineRuns := 0
  for file in args do
    for row in ((← IO.FS.readFile file).splitOn "### ").drop 1 do
      match load row 1, loadEachCandidate row 1 with
      | .ok p,.ok q =>
        if !p.fs.any (fun f => f.name == "main" || f.name.startsWith "t_") ||
            p.fs.any (fun f => (f.name == "main" || f.name.startsWith "t_") && f.evs.isEmpty) then
          missing := missing+1
          continue
        if !q.fs.any (fun f => f.name == "main" || f.name.startsWith "t_") ||
            q.fs.any (fun f => (f.name == "main" || f.name.startsWith "t_") && f.evs.isEmpty) then
          throw (IO.userError "candidate entry tree differs")
        programs := programs+1
        let changed : Nat := p.fs.toList.zip q.fs.toList |>.foldl (fun n (a,b) =>
          n + (a.types.toList.zip b.types.toList |>.filter (fun (x,y) => x != y)).length +
          (if a.types.size == b.types.size then 0 else 1)) 0
        if changed > 0 then selected := selected+1; selectedSlots := selectedSlots+changed
        let r := solve p.D p.fs p.code p.globs {atUse := true}
        let r2 := if changed > 0 then solve q.D q.fs q.code q.globs {atUse := true} else r
        let old := r.errs.all List.isEmpty
        let new := r2.errs.all List.isEmpty
        if old then oldAccept := oldAccept+1
        if new then newAccept := newAccept+1
        if old && !new then oldYesNewNo := oldYesNewNo+1; IO.println s!"VERDICT old-accept new-reject {p.name}"
        if !old && new then oldNoNewYes := oldNoNewYes+1; IO.println s!"VERDICT old-reject new-accept {p.name}"
        let oldF := scopeFailures p true
        let newF := if changed > 0 then scopeFailures q true else oldF
        if old && oldF == 0 then oldOk := oldOk+1
        if new && newF == 0 then newOk := newOk+1
        if old && new then
          if oldF == 0 then pairedOldOk := pairedOldOk+1
          if newF == 0 then pairedNewOk := pairedNewOk+1
        if changed > 0 && new then
          let result := q.runs r2 12 2500
          machineRuns := machineRuns+1
          if !machineClean result then
            throw (IO.userError s!"STOP new accepted bad/lost: {q.name} {result}")
        if changed > 0 then IO.println s!"CURSOR {p.name}\t{changed}\t{old}\t{new}\t{oldF}\t{newF}"
      | .error _,.error _ => missing := missing+1
      | _,_ => throw (IO.userError "different load status")
  IO.println s!"SUM programs {programs} missing {missing} selected {selected} changedSlots {selectedSlots} oldAccept {oldAccept} newAccept {newAccept} oldAcceptNewReject {oldYesNewNo} oldRejectNewAccept {oldNoNewYes} oldShapeOk {oldOk} newShapeOk {newOk} pairedOldOk {pairedOldOk} pairedNewOk {pairedNewOk} machineRuns {machineRuns}"
