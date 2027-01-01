import Ku.Load
open Ku Ku.Base Ku.Judge
def main (a : List String) : IO Unit := do
  let text ← IO.FS.readFile (a.getD 0 "")
  let seeds := (a.getD 1 "12").toNat?.getD 12
  for raw in (text.splitOn "### ").drop 1 do
    let name := (raw.splitOn "\n").headD ""
    match load raw 1 with
    | .error _ => IO.println s!"NO_TREE\t{name}"
    | .ok p =>
      if !p.fs.any (fun f => f.name == "main" || f.name.startsWith "t_") || p.fs.any (fun f => (f.name == "main" || f.name.startsWith "t_") && f.evs.isEmpty) then
        IO.println s!"NO_TREE\t{name}"
        continue
      let r := solve p.D p.fs p.code p.globs {atUse := true}
      let accepted := r.errs.all List.isEmpty
      IO.println s!"MACHINE\t{name}\t{accepted}\t{p.runs r seeds 2500}"
