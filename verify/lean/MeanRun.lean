import Ku.Mean
import Ku.TypedRead
import Ku.BaseRead
/-! The events that Lean gets from the typed tree of each function, against those of the compiler. -/
namespace Ku.Mean
/-- Without the points that `moves` puts between statements. -/
instance : Inhabited Base.Ev := ⟨{ what := .join, to := [] }⟩
instance : Inhabited Base.Fun := ⟨{ params := [], evs := [] }⟩
def noPoints (l : List Base.Ev) : List Base.Ev :=
  let a := l.toArray
  let isP (n : Nat) : Bool := match a[n]? with | some e => (match e.what with | .point => true | _ => false) | none => false
  let rec go (d n : Nat) : List Nat := match d with | 0 => [n] | d + 1 => if isP n = true then ((a[n]!).to.map (go d)).flatten else [n]
  let num (n : Nat) := ((List.range n).filter (!isP ·)).length
  (l.filter fun e => match e.what with | .point => false | _ => true).map fun e => { e with to := ((e.to.map (go 50)).flatten).map num, gone := [] }
def show_ (e : Node) : String := s!"{reprStr e.what} → {e.to} {reprStr e.by_}"
def same (a b : List Node) : Option String :=
  let i := (List.range (max a.length b.length)).find? fun i => (a[i]?).map show_ != (b[i]?).map show_
  i.map fun i => s!"{i}: {((a[i]?).map show_).getD "nothing"}\n    compiler: {((b[i]?).map show_).getD "nothing"}"
end Ku.Mean
open Ku Ku.Mean in
def main (a : List String) : IO Unit := do
  let t ← IO.FS.readFile (a.getD 0 "")
  for c in (t.splitOn "### ").drop 1 do
    let l := c.splitOn "\n"
    let name := l.headD ""
    match Whole.read c with
    | .error e => IO.println s!"{name}\tnot read: {e}"
    | .ok p =>
      let q := Base.Case.read c
      if q.pr.funs.isEmpty then IO.println s!"{name}\tno events" else
      let ids := (l.filter (·.startsWith "F ")).map fun x => (x.splitOn " ").getD 1 ""
      let code (f n : Nat) := (ids.findIdx? (· == s!"f{f}_{n}")).getD ids.length
      let mut ok := 0
      for f in p.last do for n in List.range (f.clos.size + 1) do
        let mine := (events { D := p.defs, F := f, code, asIs := true } n).toList
        let theirs := ((q.pr.funs.getD (code f.id n) default).evs).map fun e => { what := e.what, to := e.to, by_ := e.by_ : Node }
        if theirs.isEmpty then continue
        match same mine theirs with
        | none => ok := ok + 1
        | some s => IO.println s!"{name}\t{(p.defs.sigs.getD f.id default).name}.{n}\t{s}"
      IO.println s!"{name}\tsame {ok}"
