import Ku.Mean
import Ku.TypedRead
import Ku.BaseRead
open Ku Ku.Mean
def Ku.Mean.show_ (e : Node) : String := s!"{reprStr e.what} → {e.to} {reprStr e.by_}"
def main (a : List String) : IO Unit := do
  let t ← IO.FS.readFile (a.getD 0 "")
  let c := ((t.splitOn "### ").drop 1).getD (a.getD 1 "0").toNat! ""
  match Whole.read c with
  | .error e => IO.println e
  | .ok p => for f in p.last do
      if (a.drop 2).contains (p.defs.sigs.getD f.id default).name then
        let l := c.splitOn "\n"
        let ids := (l.filter (·.startsWith "F ")).map fun x => (x.splitOn " ").getD 1 ""
        for n in List.range (f.clos.size + 1) do
          IO.println s!"== {(p.defs.sigs.getD f.id default).name}.{n} {f.vars.toList.zipIdx.map fun (v, i) => (i, v.name, v.level)}"
          let mut i := 0
          for e in events { D := p.defs, F := f, code := (fun f n => (ids.findIdx? (· == s!"f{f}_{n}")).getD 0), first := true } n do
            let s := (((show_ e).replace "Ku.Base." "").replace "{ root := Root.var " "«").replace "Pick." ""
            IO.println s!"{i} {(s.replace "\n" " ").replace "way := " ""}"
            i := i + 1
