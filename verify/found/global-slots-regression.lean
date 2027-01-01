import Ku.Load
open Ku Ku.Base Ku.Judge
def main (a : List String) : IO Unit := do
  let raw ← IO.FS.readFile (a.getD 0 "")
  let s := (raw.splitOn "### ").getD 1 raw
  let .ok p := load s 1 | throw (IO.userError "dump")
  let r := solve p.D p.fs p.code p.globs {atUse := true}
  if !(r.errs.all List.isEmpty) then throw (IO.userError "judge rejected")
  let q := p.case
  let funs := p.fs.toList.zipIdx.map fun (f,k) =>
    let was := q.pr.funs.getD k {params := f.params, evs := []}
    let solo := (List.range f.types.size).filter fun x => p.D.own (f.types.getD x .void)
    let evs := (f.evs.mapIdx fun i e => ({ what := Mean.machineWhat p.D f.types e.what, to := e.to, by_ := e.by_, gone := (r.gone.getD k #[]).getD i [] } : Ev)).toList
    { was with solo, evs }
  let main_ := (p.fs.findIdx? (·.name == "main")).getD 0
  let globs := q.pr.globs.zipIdx.map fun (v,i) => if i = 0 then v else Mean.globalSlots p.D Defs.deep ((p.D.globals.getD (i-1) default).ty) v
  let idx := ((p.D.globals.findIdx? (·.name == "g")).getD p.D.globals.size) + 1
  IO.println s!"g = {reprStr (globs.getD idx .none)}"
  if reprStr (globs.getD idx .none) != reprStr (Val.list [.tup [.junk,.junk],.tup [.junk,.junk]] 0) then throw (IO.userError "g shape")
  IO.println (Case.runs {q with pr := {q.pr with funs, globs}, main := main_} 10 2500 false)
