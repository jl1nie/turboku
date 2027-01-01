import Ku.Load
open Ku Ku.Judge
def main (a : List String) : IO Unit := do
  let text ← IO.FS.readFile (a.getD 0 "")
  let seeds := (a.getD 1 "12").toNat?.getD 12
  let o : Opt := {atUse := true}
  for raw in (text.splitOn "### ").drop 1 do
    let name := (raw.splitOn "\n").headD ""
    match load raw 1 with
    | .error _ => IO.println s!"VERDICT\t{name}\tno_tree"
    | .ok p =>
      if !p.fs.any (fun f => f.name == "main" || f.name.startsWith "t_") || p.fs.any (fun f => (f.name == "main" || f.name.startsWith "t_") && f.evs.isEmpty) then
        IO.println s!"VERDICT\t{name}\tno_tree"
        continue
      let r := solve p.D p.fs p.code p.globs o
      IO.println s!"VERDICT\t{name}\t{r.errs.all List.isEmpty}"
      IO.println s!"MACHINE\t{name}\t{p.runs r seeds 2500}"
