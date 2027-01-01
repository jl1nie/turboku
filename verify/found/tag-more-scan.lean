import Ku.Load
open Ku Ku.Base Ku.Judge

def randomStep : Step → Bool
  | .elem .any | .elem .near => true
  | _ => false

def main (args : List String) : IO Unit := do
  let raw ← IO.FS.readFile (args.getD 0 "")
  for row in (raw.splitOn "### ").drop 1 do
    let name := (row.splitOn "\n").headD ""
    match load row 1 with
    | .error _ => IO.println s!"CASE\t{name}\t0\t0\t0\t0\tfalse"
    | .ok p =>
      let r := solve p.D p.fs p.code p.globs {atUse := true}
      let mut tags := 0
      let mut badTag := 0
      let mut more := 0
      let mut badMore := 0
      for (f,k) in p.fs.zipIdx do
        if f.prim != .no then continue
        for (e,i) in f.evs.zipIdx do
          match e.what with
          | .tag _ =>
            tags := tags + 1
            let gone := (r.gone.getD k #[]).getD i []
            if !gone.isEmpty then
              badTag := badTag + 1
              IO.println s!"TAG_GONE\t{name}\t{f.name}\t{i}\t{reprStr gone}"
          | .put q _ =>
            if q.way.getLast? == some (.elem .last) then
              more := more + 1
              if q.way.dropLast.any randomStep then
                badMore := badMore + 1
                IO.println s!"MORE_RANDOM\t{name}\t{f.name}\t{i}\t{reprStr q}"
          | _ => pure ()
      IO.println s!"CASE\t{name}\t{tags}\t{badTag}\t{more}\t{badMore}\t{r.errs.all List.isEmpty}"
