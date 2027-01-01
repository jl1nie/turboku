import Ku.Mean
import Ku.TypedRead
import Ku.BaseRead
/-! Runs each program of a dump on the machine, with the events that Lean gets from the typed tree: right order (`first`), or as
the compiler has them. What is cleaned up where is what the compiler decided. -/
open Ku Ku.Mean in
def main (a : List String) : IO Unit := do
  let t ← IO.FS.readFile (a.getD 0 "")
  let seeds := (a.getD 1 "12").toNat!; let steps := (a.getD 2 "2500").toNat!; let first := a.getD 3 "1" == "1"
  for c in (t.splitOn "### ").drop 1 do
    let l := c.splitOn "\n"
    match Whole.read c with
    | .error e => IO.println s!"{l.headD ""}\tnot read: {e}"
    | .ok p =>
      let q := Base.Case.read c
      let ids := (l.filter (·.startsWith "F ")).map fun x => (x.splitOn " ").getD 1 ""
      let code (f n : Nat) := (ids.findIdx? (· == s!"f{f}_{n}")).getD ids.length
      let mut funs := q.pr.funs.toArray
      for f in p.last do for n in List.range (f.clos.size + 1) do
        let k := code f.id n
        let (mine, types) := eventsT { D := p.defs, F := f, code, first } n
        let gone := (q.pr.funs.getD k { params := [], evs := [] }).evs.toArray.map (·.gone)
        let at_ := mine.foldl (fun (l, i) e => if e.extra then (l.push [], i) else (l.push (gone.getD i []), i + 1)) (#[], 0) |>.1
        funs := funs.modify k fun x => { x with evs := (mine.mapIdx fun i e => { what := machineWhat p.defs types e.what, to := e.to, by_ := e.by_, gone := at_.getD i [] }).toList }
      let mains := q.fnames.findIdx? (·.startsWith "t_")
      let globs := q.pr.globs.zipIdx.map fun (v,i) => if i = 0 then v else globalSlots p.defs Defs.deep ((p.defs.globals.getD (i-1) default).ty) v
      let q := { q with pr := { q.pr with funs := funs.toList, globs }, main := (q.fnames.findIdx? (· == "main")).getD (mains.getD 0) }
      IO.println (q.runs seeds steps)
