import Ku.Load
open Ku Ku.Judge Ku.Base
initialize seen : IO.Ref (List (Nat × Nat)) ← IO.mkRef []
@[noinline, never_extract] unsafe def tickU (k i : Nat) : Nat :=
  match unsafeIO (seen.modifyGet fun a => (a.length + 1, (k,i)::a)) with
  | .ok n => n
  | .error _ => 1
@[implemented_by tickU, never_extract] opaque tick (k i : Nat) : Nat
def runT (pr : Prog) : Nat → Rest
  | 0 => fun _ _ => .stop
  | n+1 => fun j st => match j with
    | .ev k i _ => if tick k i = 0 then .stop else step pr (runT pr n) n j st
    | _ => step pr (runT pr n) n j st
def status : Got (Val × St) → String
  | .ok _ => "ok"
  | .bad w => reprStr w
  | .stop => "stop"
def main (a : List String) : IO Unit := do
  let raw ← IO.FS.readFile (a.getD 0 "")
  let .ok p := load ((raw.splitOn "### ").getD 1 raw) 1 | throw (IO.userError "dump")
  let r := solve p.D p.fs p.code p.globs {atUse := true}
  IO.println s!"judge={r.errs.all List.isEmpty}"
  let q := p.case
  let funs := p.fs.toList.zipIdx.map fun (f,k) =>
    let was := q.pr.funs.getD k {params := f.params, evs := []}
    { was with solo := (List.range f.types.size).filter fun x => p.D.own (f.types.getD x .void), evs := (f.evs.mapIdx fun i e => ({what := Mean.machineWhat p.D f.types e.what, to := e.to, by_ := e.by_, gone := (r.gone.getD k #[]).getD i []} : Ev)).toList }
  let globs := q.pr.globs.zipIdx.map fun (v,i) => if i = 0 then v else Mean.globalSlots p.D Defs.deep ((p.D.globals.getD (i-1) default).ty) v
  let pr : Prog := {q.pr with funs, globs}
  let k := (p.fs.findIdx? (·.name == "main")).getD 0
  for s in List.range 12 do
    let orc := (if s % 2 = 0 then coins else few) 400 (s*7919+1)
    for small in [false,true] do
      seen.set []
      let g := runT pr 2500 (.call k [] []) {objs := globs.map fun v => {val := v}, orc, small}
      let l ← seen.get
      let (k,i) := l.headD (0,0)
      let ev := ((pr.funs[k]?).bind (·.evs[i]?)).map (·.what)
      IO.println s!"seed={s} small={small} {status g} last={(p.fs.getD k default).name} #{i} {reprStr ev}"
