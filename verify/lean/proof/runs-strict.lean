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
      let funs := p.fs.toList.zipIdx.map fun (f, k) => { (q.pr.funs.getD k { params := f.params, evs := [] }) with evs := (f.evs.mapIdx fun i e => ({ what := e.what, to := e.to, by_ := e.by_, gone := (r.gone.getD k #[]).getD i [] } : Base.Ev)).toList }
      let m := (p.fs.findIdx? (·.name == "main")).getD 0
      IO.println s!"{p.name} errs {(r.errs.map (·.length)).foldl (· + ·) 0}: {Base.Case.runs { q with pr := { q.pr with funs }, main := m } 6 2500 false}"
#eval go
