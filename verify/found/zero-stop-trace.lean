import Ku.Load
open Ku Ku.Base Ku.Judge

/-- Inspect the predicate of an actual .check, without changing the state
passed to Base.step. The recursive continuation remains Base.step. -/
def traceRun (pr : Prog) : Nat → Rest
  | 0 => fun _ _ => .stop
  | n+1 => fun todo st =>
    let checkFailed : Option (Nat × Nat × Int × Int × Bool × Bool) := do
      let .ev k i ρ := todo | none
      let e ← (pr.funs[k]?).bind (·.evs[i]?)
      let .check a b le sure := e.what | none
      let .ok (x,s) := a.eval st ρ | none
      let .ok (y,_) := b.eval s ρ | none
      if 0 ≤ x ∧ x + (if le then 0 else 1) ≤ y then none else some (k,i,x,y,le,sure)
    match checkFailed with
    | some (k,i,x,y,le,sure) =>
      dbg_trace s!"failed check: function={k} event={i} a={x} n={y} le={le} sure={sure} small={st.small} remaining={n}"
      step pr (traceRun pr n) n todo st
    | none => step pr (traceRun pr n) n todo st

def main (args : List String) : IO Unit := do
  let raw ← IO.FS.readFile (args.getD 0 "")
  let .ok p := load ((raw.splitOn "### ").getD 1 "") 1 | throw (IO.userError "load")
  let r := solve p.D p.fs p.code p.globs {atUse := true}
  let q := p.case
  let globs := q.pr.globs.zipIdx.map fun (v,i) => if i = 0 then v else Mean.globalSlots p.D Defs.deep ((p.D.globals.getD (i-1) default).ty) v
  let funs := p.fs.toList.zipIdx.map fun (f,k) =>
    let was := q.pr.funs.getD k {params := f.params, evs := []}
    let gone := r.gone.getD k #[]
    {was with solo := (List.range f.types.size).filter fun x => p.D.own (f.types.getD x .void), evs := (f.evs.mapIdx fun i e => ({what := Mean.machineWhat p.D f.types e.what, to := e.to, by_ := e.by_, gone := gone.getD i []} : Base.Ev)).toList}
  let main := (p.fs.findIdx? (·.name == "main")).getD 0
  let pr : Prog := {funs,globs}
  for s in List.range 12 do
    let orc := (if s % 2 = 0 then coins else few) 400 (s * 7919 + 1)
    let st : St := {objs := globs.map fun v => {val := v},orc,small := s % 2 = 1}
    let result := traceRun pr 2500 (.call main [] []) st
    IO.println s!"seed {s}: {match result with | .stop => "stop" | .ok _ => "ok" | .bad v => reprStr v}"
