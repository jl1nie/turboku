import Ku.FirstCertify
/-! `accepts` beside the judge's own `solve`, on the programs of a dump: both have to say the same of the programs in the scope. What they say
of the others is told too. The machine runs the program that the theorem speaks of (`pr`). -/
open Ku Ku.Base Ku.Judge Ku.First
def add (l : List (String × Nat × String)) (s e : String) : List (String × Nat × String) :=
  if l.any (·.1 == s) then l.map fun (x, n, m) => if x == s then (x, n + 1, m) else (x, n, m) else (s, 1, e) :: l
def main (args : List String) : IO Unit := do
  let mut n := 0; let mut count : List (String × Nat × String) := []; let mut why : List (String × Nat × String) := []
  for file in args do
    for row in ((← IO.FS.readFile file).splitOn "### ").drop 1 do
      match load row 1 with
      | .error _ => pure ()
      | .ok p0 =>
        if !p0.fs.any (fun f => f.name == "main" || f.name.startsWith "t_") || p0.fs.any (fun f => (f.name == "main" || f.name.startsWith "t_") && f.evs.isEmpty) then continue
        n := n + 1
        let p := norm p0
        let taken := (solve p0.D p0.fs p0.code p0.globs {atUse := true}).errs.all List.isEmpty
        let C := certify p
        let yes := accepts p C
        let inside := Scope p
        let runs := (List.range 6).map fun s => (pr p C).go 2500 (Ku.First.main p) ((if s % 2 = 0 then coins else few) 400 (s * 7919 + 1)) (s % 2 = 1)
        let broken := runs.any fun | .bad _ => true | _ => false
        let ends := runs.any fun | .ok _ => true | _ => false
        count := add count s!"{if inside then "in scope" else "out"}, solve {if taken then "takes" else "refuses"}, accepts {if yes then "takes" else "refuses"}{if broken then ", breaks" else if ends then "" else ", never ends"}" p.name
        if taken && !yes then for s in (refused p C).eraseDups do why := add why ((if inside then "in " else "out ") ++ s) p.name
  IO.println s!"programs {n}"
  for (s, a, e) in count.mergeSort (fun x y => x.2.1 ≥ y.2.1) do IO.println s!"{a}\t{s}\t{e}"
  for (s, a, e) in why.mergeSort (fun x y => x.2.1 ≥ y.2.1) do IO.println s!"WHY\t{a}\t{s}\t{e}"
