import Ku.BaseRead
open Ku.Base in
def main (a : List String) : IO Unit := do
  let t ← IO.FS.readFile (a.getD 0 "")
  let n := (a.getD 1 "20").toNat!; let steps := (a.getD 2 "4000").toNat!
  for c in (t.splitOn "### ").drop 1 do IO.println ((Case.read c).runs n steps)
