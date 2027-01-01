import Ku.EventScope
import Ku.EventBareMake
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

/-- Independent literal copy of solve's local runs loop to compare with
the finite version used by the proof. -/
partial def judgeRunsCopy (p : Loaded) : Array Bool := Id.run do
  let n := p.fs.size
  let mut runs := Array.replicate n false
  let mut next := (List.range n).filter (fun k =>
    let f := p.fs.getD k default
    f.name == "main" || f.name.startsWith "t_") ++ p.globs.toList.flatMap (·.codes)
  while !next.isEmpty do
    let now := next.filter fun k => !runs.getD k true
    for k in now do runs := runs.setIfInBounds k true
    next := now.flatMap fun k => let f := p.fs.getD k default
      Judge.names p.D p.code f ++ f.evs.toList.flatMap fun e =>
        match e.what with
        | .def_ _ _ l => l.filterMap (fun | .fn j => some j | _ => none)
        | _ => []
  return runs

structure ScopeCounts where
  events : Nat := 0
  failedOld : Nat := 0
  failedNew : Nat := 0
  okOld : Nat := 0
  okNew : Nat := 0
  deriving Inhabited, Repr

def ScopeCounts.add (s : ScopeCounts) (n old new : Nat) : ScopeCounts :=
  { events := s.events+n, failedOld := s.failedOld+old, failedNew := s.failedNew+new,
    okOld := s.okOld+(if old=0 then 1 else 0), okNew := s.okNew+(if new=0 then 1 else 0) }

def main (args : List String) : IO Unit := do
  let mut programs := 0; let mut accepted := 0; let mut missing := 0
  let mut all : ScopeCounts := {}; let mut reached : ScopeCounts := {}; let mut conditional : ScopeCounts := {}
  let mut markOnly : ScopeCounts := {}; let mut bareStatic : ScopeCounts := {}
  let mut markPolicyOk := 0; let mut bareCandidates := 0; let mut bareTyped := 0
  let mut mismatch := 0; let mut graphBad := 0; let mut eventBad := 0; let mut scopeOk := 0
  let mut contracts : List (String × Nat) := []
  let mut unknownPrim : List (String × Nat) := []
  let mut failures : List (String × Nat × String) := []
  for file in args do
    for row in ((← IO.FS.readFile file).splitOn "### ").drop 1 do
      match load row 1 with
      | .error _ => missing := missing+1
      | .ok p =>
        if !p.fs.any (fun f => f.name == "main" || f.name.startsWith "t_") ||
            p.fs.any (fun f => (f.name == "main" || f.name.startsWith "t_") && f.evs.isEmpty) then
          missing := missing+1
          continue
        programs := programs+1
        let r := solve p.D p.fs p.code p.globs {atUse := true}
        if !r.errs.all List.isEmpty then continue
        accepted := accepted+1
        let S := scopeWorld p
        let xs := functionScope p
        let j := judgeRunsCopy p
        if (List.range p.fs.size).any (fun i => xs.contains i != j.getD i false) then
          mismatch := mismatch+1; IO.println s!"RUNS_MISMATCH {p.name}"
        if !functionScopeCheck p xs then graphBad := graphBad+1; IO.println s!"GRAPH_CHECK {p.name}"
        if scopedShapeCheck p S xs then scopeOk := scopeOk+1
        if scopedPolicyCheck p S xs ["arena.mark"] then markPolicyOk := markPolicyOk+1
        let mut n := 0; let mut old := 0; let mut new := 0
        let mut rn := 0; let mut ro := 0; let mut rb := 0
        let mut cn := 0; let mut co := 0; let mut cb := 0
        let mut mn := 0; let mut mo := 0; let mut mb := 0; let mut bs := 0
        for (f,k) in p.fs.zipIdx do
          let inScope := xs.contains k
          let external := isExternalScope f
          if inScope && external then
            contracts := (f.name,(contracts.lookup f.name).getD 0+1) :: contracts.filter (·.1 != f.name)
          if inScope && !external && f.prim != .no then
            unknownPrim := (f.name,(unknownPrim.lookup f.name).getD 0+1) :: unknownPrim.filter (·.1 != f.name)
          if f.prim != .no then continue
          let evs := scopeReachEvents f.evs [0] (f.evs.map fun _ => false)
          if inScope && (!eventScopeCheck f || (List.range f.evs.size).any (fun i => (eventScope f).contains i != evs.getD i false)) then
            eventBad := eventBad+1; IO.println s!"EVENT_SCOPE {p.name} {f.name}"
          for (e,i) in f.evs.zipIdx do if evs.getD i false then
            let d := Mean.machineWhat p.D f.types e.what
            let bOld := (Shape.ev S k d).isSome
            let err := evShapeExtended S k d
            let bNew := err.isSome
            n := n+1; old := old+(if bOld then 1 else 0); new := new+(if bNew then 1 else 0)
            if inScope then
              rn := rn+1; ro := ro+(if bOld then 1 else 0); rb := rb+(if bNew then 1 else 0)
              if f.name != "arena.mark" then
                mn := mn+1; mo := mo+(if bOld then 1 else 0); mb := mb+(if bNew then 1 else 0)
                let bareGood := match d with
                  | .def_ x (.bare tag) ps => barePartShape S k (S.ty k x) tag ps
                  | _ => false
                if let .def_ _ (.bare _) _ := d then
                  bareCandidates := bareCandidates+1
                  if bareGood then bareTyped := bareTyped+1
                bs := bs+(if bNew && !bareGood then 1 else 0)
              if !external then
                cn := cn+1; co := co+(if bOld then 1 else 0); cb := cb+(if bNew then 1 else 0)
                if let some why := err then
                  let key := s!"{f.name} {why}"
                  let ex := s!"{p.name} #{i}: {reprStr d}"
                  failures := match failures.lookup key with
                    | some (m,y) => (key,m+1,y) :: failures.filter (·.1 != key)
                    | none => (key,1,ex) :: failures
        all := all.add n old new
        reached := reached.add rn ro rb
        conditional := conditional.add cn co cb
        markOnly := markOnly.add mn mo mb
        bareStatic := bareStatic.add mn mo bs
        IO.println s!"PROG\t{p.name}\t{new}\t{rb}\t{mb}\t{bs}\t{cb}"
  IO.println s!"SUM programs {programs} missing {missing} accepted {accepted} mismatch {mismatch} graphBad {graphBad} eventBad {eventBad} scopedShapeOk {scopeOk}"
  IO.println s!"ALL {reprStr all}"
  IO.println s!"REACHED {reprStr reached}"
  IO.println s!"MARK_ONLY {reprStr markOnly}"
  IO.println s!"BARE_STATIC_POTENTIAL {reprStr bareStatic} (not verified active tags)"
  IO.println s!"MARK_POLICY_OK {markPolicyOk} BARE_CANDIDATES {bareCandidates} BARE_TYPED {bareTyped}"
  IO.println s!"CONDITIONAL {reprStr conditional}"
  for (name,n) in contracts do IO.println s!"CONTRACT {n}\t{name}"
  for (name,n) in unknownPrim do IO.println s!"UNKNOWN_PRIM {n}\t{name}"
  for (w,m,ex) in failures do IO.println s!"FAIL {m}\t{w}\t{(ex.replace "\n" " ").take 700}"
