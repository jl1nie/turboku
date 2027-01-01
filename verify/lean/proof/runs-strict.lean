import Ku.Load
open Ku Ku.Judge
def go : IO Unit := do
  let t ← IO.FS.readFile "/tmp/rl.d"
  for c in (t.splitOn "### ").drop 1 do
    match load c 1 with
    | .error e => IO.println e
    | .ok p =>
      let r := solve p.D p.fs p.code p.globs {}
      let q := p.case
      let funs := p.fs.toList.zipIdx.map fun (f, k) => { (q.pr.funs.getD k { params := f.params, evs := [] }) with evs := (f.evs.mapIdx fun i e => ({ what := Mean.machineWhat p.D f.types e.what, to := e.to, by_ := e.by_, gone := (r.gone.getD k #[]).getD i [], anew := writesArena p.D f.types e.what } : Base.Ev)).toList }
      let globs := q.pr.globs.zipIdx.map fun (v,i) => if i = 0 then v else Mean.globalSlots p.D Defs.deep ((p.D.globals.getD (i-1) default).ty) v
      let m := (p.fs.findIdx? (·.name == "main")).getD 0
      IO.println s!"{p.name} errs {(r.errs.map (·.length)).foldl (· + ·) 0}: {Base.Case.runs { q with pr := { q.pr with funs, globs }, main := m } 6 2500}"
#eval go
