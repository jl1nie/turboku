import Ku.Load
open Ku Ku.Base Ku.Judge
def main (a : List String) : IO Unit := do
  let raw ← IO.FS.readFile (a.getD 0 "")
  for s in (raw.splitOn "### ").drop 1 do
    let .ok p := load s 1 | throw (IO.userError "dump")
    let r := solve p.D p.fs p.code p.globs { atUse := true }
    IO.println s!"{p.name}: judge={r.errs.all List.isEmpty}"
    if !(r.errs.all List.isEmpty) then throw (IO.userError "judge rejected")
    let q := p.case
    let globs := q.pr.globs.zipIdx.map fun (v,i) => if i = 0 then v else Mean.globalSlots p.D Defs.deep ((p.D.globals.getD (i-1) default).ty) v
    if p.name == "global60000" || p.name == "initial70" then
      let g := ((p.D.globals.findIdx? (·.name == "b")).getD p.D.globals.size)+1
      let .tup l := globs.getD g .none | throw (IO.userError "global shape")
      let len := if p.name == "global60000" then 60000 else 70
      if l.length != len then throw (IO.userError s!"global length {l.length}")
      IO.println s!"global length={l.length}; last={reprStr (l.getLast?.getD .none)}"
      if p.name == "initial70" && reprStr (l.getLast?.getD .none) != reprStr (Val.int 70) then
        throw (IO.userError "initial value lost")
    IO.println (p.runs r 10 2500)

def slots (v : Val) : Nat := match v with | .tup l | .list l _ => l.length | _ => 0
#guard slots (Mean.zero default Defs.deep (.arr 90 .u8)) == 90
#guard slots (Mean.zero default Defs.deep (.list 1000 .u8)) == 1000
#guard slots (Mean.shape default (.arr 100 .u8)).junk == 100
def PP : Defs := { (default : Defs) with structs := #[{ (default : StructDef) with fields := [("a", .arr 100 .u8)] }] }
#guard slots (Mean.zero PP Defs.deep (.arr 20 (.struct 0 []))) == 20
#guard match Mean.zero PP Defs.deep (.arr 20 (.struct 0 [])) with
  | .tup l => l.all fun | .tup [v] => slots v == 100 | _ => false
  | _ => false
#guard slots (Mean.globalSlots default Defs.deep (.arr 60000 .u8) (.tup [.junk])) == 60000
#guard match Mean.machineWhat default #[.list 1000 .u8] (.def_ 0 (.empty 1000) []) with
  | .def_ _ how ps => match built { objs := [], orc := [] } [] how [] with
    | .ok v => ps.isEmpty && slots v == 1000
    | _ => false
  | _ => false
