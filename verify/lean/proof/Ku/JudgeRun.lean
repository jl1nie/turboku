import Ku.Load
/-! The judge on each program of a dump, beside what the compiler said and what the machine does. Arguments: dump, mode, whether
R5 is asked where what a mark left behind is looked at (0), where the mark goes (m) or where something is stored (1), seeds of the machine (0: not run), names of functions whose tables are shown. -/
open Ku Ku.Judge in
def main (a : List String) : IO Unit := do
  let t ← IO.FS.readFile (a.getD 0 "")
  let mode := (a.getD 1 "1").toNat!; let j := (a.getD 2 "0").splitOn ":"; let o : Opt := { just := j.getD 1 "",  atStore := a.getD 2 "0" == "1", atUse := j.getD 0 "" != "1" && j.getD 0 "" != "m", tell := a.getD 2 "0" == "t" }; let seeds := (a.getD 3 "0").toNat!
  for c in (t.splitOn "### ").drop 1 do
    match load c mode with
    | .error e => IO.println s!"{(c.splitOn "\n").headD ""}\t?\tnot read: {e}"
    | .ok p =>
      if !p.fs.any (fun f => f.name == "main" || f.name.startsWith "t_") || p.fs.any (fun f => (f.name == "main" || f.name.startsWith "t_") && f.evs.isEmpty) then
        IO.println s!"{p.name}\t{p.said}\tno tree"
        continue
      let r := solve p.D p.fs p.code p.globs o
      let names (f : FunI) (s : String) : String := " ".intercalate ((s.splitOn " ").map fun w =>
        let b := (w.replace "(" "").replace ")" ""
        if b.isNat && !w.startsWith "R" then w.replace b s!"'{(f.names.getD b.toNat! "")}'{b}" else w)
      let bad := (p.fs.zip r.errs).filter fun (_, e) => !e.isEmpty
      let m := if seeds = 0 then "" else ((p.runs r seeds 2500).splitOn "\t").getLastD ""
      IO.println s!"{p.name}\t{p.said}\t{if bad.isEmpty then "taken" else if bad.any (·.2.any (·.startsWith "no tree")) then "no tree" else "refused"}\trounds {r.rounds}\t{m}"
      let all := (r.checks.toList).flatten
      if !all.isEmpty then IO.println s!"  checks {all.length} left out {(all.filter (·.2.1)).length} may be {(all.filter (·.2.2)).length}"
      if a.length > 4 then for (f, k) in p.fs.zipIdx do if (a.drop 4).contains f.name then IO.println s!"  {f.name}: {reprStr (r.t.sums.getD k {})}"
      for (f, e) in bad do for x in e.take (if a.length == 4 then 4 else 400) do IO.println s!"    {f.name}: {names f x}"
