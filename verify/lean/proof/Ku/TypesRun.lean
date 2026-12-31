import Ku.TypedRead
/-! Asks the rules of types about each program of a dump: name, `=` or `!` of the compiler, and what the rules say. -/
open Ku in
def main (a : List String) : IO Unit := do
  let t ← IO.FS.readFile (a.getD 0 "")
  let mut seen : List String := []
  for c in (t.splitOn "### ").drop 1 do
    let l := c.splitOn "\n"
    let say (s : String) := IO.println s!"{l.headD ""}\t{((l.getD 1 "").take 60).toString}\t{s}"
    match Whole.read c with
    | .error e => say s!"not read: {e}"
    | .ok p =>
      if let .error e := p.defs.ok then say s!"defs: {e}"
      for f in p.fns do if let .error e := Fn.ok p.defs f then say s!"{(p.defs.sigs.getD f.id default).name}: {e}"
      if (p.fns.all fun f => (Fn.ok p.defs f).isOk) then say s!"ok {p.fns.length}"
