import Ku.Load
/-! The programs of a dump in which something is taken apart, as they were: dump, out. Only these can come out otherwise when what has no
owner in it is no longer given up there. -/
open Ku Ku.Judge in
def main (a : List String) : IO Unit := do
  let t ← IO.FS.readFile (a.getD 0 "")
  let h ← IO.FS.Handle.mk (a.getD 1 "") .write
  let mut n := 0; let mut m := 0
  for c in (t.splitOn "### ").drop 1 do
    n := n + 1
    match load c 1 with
    | .error _ => pure ()
    | .ok p => if p.fs.any fun f => f.evs.any fun e => match e.what with | .open_ _ _ true => true | _ => false then
        m := m + 1
        h.putStr ("### " ++ c)
  IO.println s!"{n} programs, {m} with something taken apart"
