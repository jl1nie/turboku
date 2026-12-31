import Ku.SyntaxRead
open Ku.Syntax in
def main (a : List String) : IO Unit := do
  let t ← IO.FS.readFile (a.getD 0 "")
  for c in (t.splitOn "### ").drop 1 do match Program.read c with
    | .ok p => IO.println s!"{(c.splitOn "\n").headD ""}\tread {p.length}"
    | .error e => IO.println s!"{(c.splitOn "\n").headD ""}\tnot read: {e}"
