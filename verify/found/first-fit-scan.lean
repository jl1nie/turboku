import Ku.FirstFits
/-! For the accepted programs in the scope: of how many events the sites have all that they ask for by computation (`siteFit`, `wayOk`), and why not. -/
open Ku Ku.Base Ku.Judge Ku.First
def add (l : List (String × Nat × Nat × String)) (s e : String) (a : Nat) : List (String × Nat × Nat × String) :=
  if l.any (·.1 == s) then l.map fun (x, n, k, m) => if x == s then (x, n + 1, k + a, m) else (x, n, k, m) else (s, 1, a, e) :: l
def main (args : List String) : IO Unit := do
  let mut taken := 0; let mut inside := 0; let mut whole := 0; let mut why : List (String × Nat × Nat × String) := []
  for file in args do
    for row in ((← IO.FS.readFile file).splitOn "### ").drop 1 do
      match load row 1 with
      | .error _ => pure ()
      | .ok p0 =>
        if !p0.fs.any (fun f => f.name == "main" || f.name.startsWith "t_") || p0.fs.any (fun f => (f.name == "main" || f.name.startsWith "t_") && f.evs.isEmpty) then continue
        let p := norm p0
        if !Scope p then continue
        inside := inside + 1
        let C := certify p
        if !accepts p C then continue
        taken := taken + 1
        let l := unfit p C
        if l.all (·.startsWith "open") then whole := whole + 1
        for s in l.eraseDups do why := add why s p.name (l.filter (· == s)).length
  IO.println s!"in scope {inside} accepted {taken} all that is computed so far is so {whole}"
  for (s, a, k, e) in why.mergeSort (fun x y => x.2.1 ≥ y.2.1) do IO.println s!"{a} programs\t{k} events\t{s}\t{e}"
