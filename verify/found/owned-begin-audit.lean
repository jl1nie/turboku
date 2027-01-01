import Ku.Load
open Ku Ku.Base Ku.Judge
/-- Independent copy of the selection condition, so both the original
and the updated Mean can compile the same audit entry point. -/
def auditUnmade (D : Defs) : Nat → Ty → Bool
  | 0, _ => false
  | d+1, t => match t with
    | .struct i a => (D.structs.getD i default).own || (D.fields i a).any (auditUnmade D d)
    | .arr _ u => auditUnmade D d u
    | _ => false

def affected (p : Loaded) : Bool :=
  p.fs.any fun f => f.types.any fun t => Mean.hasArray p.D t && auditUnmade p.D Defs.deep t

def main (a : List String) : IO Unit := do
  let text ← IO.FS.readFile (a.getD 0 "")
  let seeds := (a.getD 1 "12").toNat?.getD 12
  let select := a.getD 2 "run" == "select"
  for raw in (text.splitOn "### ").drop 1 do
    let name := (raw.splitOn "\n").headD ""
    match load raw 1 with
    | .error _ => if !select then IO.println s!"NO_TREE\t{name}"
    | .ok p =>
      if select then
        if affected p then IO.println s!"SELECT\t{name}"
        continue
      if !p.fs.any (fun f => f.name == "main" || f.name.startsWith "t_") || p.fs.any (fun f => (f.name == "main" || f.name.startsWith "t_") && f.evs.isEmpty) then
        IO.println s!"NO_TREE\t{name}"
        continue
      let r := solve p.D p.fs p.code p.globs {atUse := true}
      let accepted := r.errs.all List.isEmpty
      IO.println s!"MACHINE\t{name}\t{accepted}\t{p.runs r seeds 2500}"
