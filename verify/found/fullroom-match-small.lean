import Ku.Load
open Ku Ku.Base Ku.Judge
def main (a : List String) : IO Unit := do
  let d ← IO.FS.readFile (a.getD 0 "")
  let raw := (d.splitOn "### ").getD 1 ""
  match load raw 1 with
  | .error e => IO.println e
  | .ok p =>
    let r := solve p.D p.fs p.code p.globs {atUse := true}
    let q := p.case
    let globs := q.pr.globs.zipIdx.map fun (v,i) => if i = 0 then v else Mean.globalSlots p.D Defs.deep ((p.D.globals.getD (i-1) default).ty) v
    let funs := p.fs.toList.zipIdx.map fun (f,k) =>
      let was := q.pr.funs.getD k {params := f.params, evs := []}
      let gone := r.gone.getD k #[]
      { was with solo := (List.range f.types.size).filter fun x => p.D.own (f.types.getD x .void), evs := (f.evs.mapIdx fun i e => ({what := Mean.machineWhat p.D f.types e.what,to := e.to,by_ := e.by_,gone := gone.getD i []} : Base.Ev)).toList }
    let pr := {q.pr with funs,globs}
    let mains := (p.fs.findIdx? (·.name.startsWith "t_")).getD 0
    let k := (p.fs.findIdx? (·.name == "main")).getD mains
    let seeds := (a.getD 1 "96").toNat?.getD 96
    let rs := (List.range seeds).map fun seed =>
      let orc := (if seed % 2 = 0 then coins else few) 400 (seed * 7919 + 1)
      pr.go 2500 k orc true
    let bad := rs.filterMap fun | .bad why => some (reprStr why |>.replace "Ku.Base.Why." "") | _ => none
    let ok := (rs.filter fun | .ok _ => true | _ => false).length
    let lost := (rs.filter fun | .ok (_, st) => st.lost | _ => false).length
    let changed := (rs.filter fun | .ok (_, st) => st.changed | _ => false).length
    IO.println s!"MACHINE\t{q.name}\t{q.name}\t{q.said}\tok {ok} stop {rs.length - ok - bad.length} changed {changed} lost {lost} bad {bad.eraseDups} {bad.length}"
