import Ku.EventScope
import Ku.EventBareMake
import Ku.EventNicheRewrite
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

def bareCount (p : Loaded) : Nat :=
  p.fs.toList.foldl (fun n f => n + (f.evs.toList.filter (fun e => match e.what with | .def_ _ (.bare _) _ => true | _ => false)).length) 0

def main (args : List String) : IO Unit := do
  let mut programs := 0; let mut targets := 0; let mut missing := 0; let mut changedPrograms := 0
  let mut bareOld := 0; let mut bareRemaining := 0
  let mut oldAccept := 0; let mut newAccept := 0
  let mut oldYesNewNo := 0; let mut oldNoNewYes := 0
  let mut oldOk := 0; let mut newOk := 0
  let mut pairedOldOk := 0; let mut pairedNewOk := 0; let mut machineRuns := 0
  let mut oldAcceptedBadLost := 0; let mut newRejectedBadLost := 0; let mut oldAcceptNewRejectBadLost := 0
  for file in args do
    for row in ((← IO.FS.readFile file).splitOn "### ").drop 1 do
      match load row 1 with
      | .error _ => missing := missing+1
      | .ok p =>
        -- Match fullroom-old-all and owned-begin-audit: a partial tree is
        -- not an executable program for the corpus comparison.
        if !p.fs.any (fun f => f.name == "main" || f.name.startsWith "t_") ||
            p.fs.any (fun f => (f.name == "main" || f.name.startsWith "t_") && f.evs.isEmpty) then
          missing := missing+1
          continue
        programs := programs+1
        let n := bareCount p
        if n == 0 then continue
        targets := targets+1
        let q := normalizeBareEvents p
        let remaining := bareCount q
        if remaining > n then throw (IO.userError "bare count unexpectedly increased")
        let changed := n-remaining
        bareOld := bareOld+n; bareRemaining := bareRemaining+remaining
        if changed > 0 then changedPrograms := changedPrograms+1
        let r := solve p.D p.fs p.code p.globs {atUse := true}
        let r2 := if changed > 0 then solve q.D q.fs q.code q.globs {atUse := true} else r
        let old := r.errs.all List.isEmpty
        let new := r2.errs.all List.isEmpty
        if old then oldAccept := oldAccept+1
        if new then newAccept := newAccept+1
        if old && !new then oldYesNewNo := oldYesNewNo+1
        if !old && new then oldNoNewYes := oldNoNewYes+1
        let oldF := scopeFailures p true
        let newF := if changed > 0 then scopeFailures q true else oldF
        if old && oldF == 0 then oldOk := oldOk+1
        if new && newF == 0 then newOk := newOk+1
        if old && new then
          if oldF == 0 then pairedOldOk := pairedOldOk+1
          if newF == 0 then pairedNewOk := pairedNewOk+1
        let oldRun := p.runs r 12 2500
        let newRun := if changed > 0 then q.runs r2 12 2500 else oldRun
        machineRuns := machineRuns+1
        if old && !machineClean oldRun then oldAcceptedBadLost := oldAcceptedBadLost+1
        if !new && !machineClean newRun then newRejectedBadLost := newRejectedBadLost+1
        if old && !new && !machineClean newRun then oldAcceptNewRejectBadLost := oldAcceptNewRejectBadLost+1
        IO.println s!"NICHE {p.name}\t{n}\t{remaining}\t{old}\t{new}\t{oldF}\t{newF}\tOLD {oldRun}\tNEW {newRun}"
        if old != new then
          IO.println s!"VERDICT_CHANGE {p.name} old={old} new={new}"
          if !new && machineClean newRun then
            let extra := q.runs r2 96 2500
            IO.println s!"RECHECK {p.name} {extra}"
        if old && !machineClean oldRun then
          throw (IO.userError s!"STOP old accepted bad/lost: {p.name} {oldRun}")
        if new && !machineClean newRun then
          throw (IO.userError s!"STOP new accepted bad/lost: {q.name} {newRun}")
  IO.println s!"SUM programs {programs} missing {missing} targets {targets} changedPrograms {changedPrograms} bareOld {bareOld} bareRemaining {bareRemaining} oldAccept {oldAccept} newAccept {newAccept} oldAcceptNewReject {oldYesNewNo} oldRejectNewAccept {oldNoNewYes} oldShapeOk {oldOk} newShapeOk {newOk} pairedOldOk {pairedOldOk} pairedNewOk {pairedNewOk} machineRuns {machineRuns} oldAcceptedBadLost {oldAcceptedBadLost} newRejectedBadLost {newRejectedBadLost} oldAcceptNewRejectBadLost {oldAcceptNewRejectBadLost}"
