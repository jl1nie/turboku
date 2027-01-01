import Ku.FirstScope
/-! Of the programs of a dump that the judge takes: how many are in the scope of the first whole proof, and what keeps the others out. -/
open Ku Ku.Base Ku.Judge Ku.First
def add (l : List (String × Nat × Nat)) (s : String) (a b : Nat) : List (String × Nat × Nat) :=
  if l.any (·.1 == s) then l.map fun (x, n, m) => if x == s then (x, n + a, m + b) else (x, n, m) else (s, a, b) :: l
def main (args : List String) : IO Unit := do
  let mut n := 0; let mut acc := 0; let mut inside := 0; let mut plain := 0
  let mut why : List (String × Nat × Nat) := []; let mut first : List String := []
  let mut kinds : List (String × Nat × Nat) := []
  for file in args do
    for row in ((← IO.FS.readFile file).splitOn "### ").drop 1 do
      match load row 1 with
      | .error _ => pure ()
      | .ok p =>
        if !p.fs.any (fun f => f.name == "main" || f.name.startsWith "t_") || p.fs.any (fun f => (f.name == "main" || f.name.startsWith "t_") && f.evs.isEmpty) then continue
        n := n + 1
        let r := solve p.D p.fs p.code p.globs {atUse := true}
        if !r.errs.all List.isEmpty then continue
        acc := acc + 1
        let out := scopeOut p
        for s in out do why := add why s 1 (if out.length == 1 then 1 else 0)
        let kind := ", ".intercalate ((out.map fun s => (s.splitOn ":").headD "").eraseDups.mergeSort (fun a b => a ≤ b))
        kinds := add kinds (if out.isEmpty then (if NoOwner p then "IN, no owner" else "IN, owners") else kind) 1 0
        if out.isEmpty then
          inside := inside + 1
          if NoOwner p then plain := plain + 1
          if first.length < 12 then first := p.name :: first
  IO.println s!"programs {n} accepted {acc} in scope {inside} of these without an owner {plain}"
  for (s, a, _) in kinds.mergeSort (fun x y => x.2.1 ≥ y.2.1) do IO.println s!"KIND\t{a}\t{s}"
  for (s, a, b) in why.mergeSort (fun x y => x.2.1 ≥ y.2.1) do IO.println s!"OUT\t{a}\talone {b}\t{s}"
  for s in first do IO.println s!"IN\t{s}"
