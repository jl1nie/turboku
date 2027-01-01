import Ku.Load
open Ku Ku.Judge
def main (a : List String) : IO Unit := do
  let raw ← IO.FS.readFile (a.getD 0 "")
  let .ok p := load ((raw.splitOn "### ").getD 1 raw) 1 | throw (IO.userError "dump")
  let r := solve p.D p.fs p.code p.globs {atUse := true}
  IO.println (p.runs r 10 2500)
