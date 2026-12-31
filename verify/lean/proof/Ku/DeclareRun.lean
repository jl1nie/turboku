import Ku.Declare
import Ku.TypedRead
/-! What Lean works out of the syntax of each program of a dump, against what the compiler has. -/
namespace Ku
deriving instance Repr, BEq for StructDef, EnumDef, Sig, Global
def firstDiff [BEq α] [Repr α] (a b : List α) : Option String :=
  if a.length ≠ b.length then some s!"{a.length} and {b.length}" else ((a.zip b).find? fun (x, y) => !(x == y)).map fun (x, y) => ((reprStr x).take 300).toString ++ "\n    compiler: " ++ ((reprStr y).take 300).toString
end Ku
open Ku in
def main (a : List String) : IO Unit := do
  let t ← IO.FS.readFile (a.getD 0 "")
  for c in (t.splitOn "### ").drop 1 do
    let l := c.splitOn "\n"
    let say (s : String) := IO.println s!"{l.headD ""}\t{((l.getD 1 "").take 90).toString}\t{s}"
    match Whole.read c with
    | .error e => say s!"not read: {e}"
    | .ok p => match declare p.tree with
      | .error e => say s!"Lean: {e}"
      | .ok d =>
        if p.defs.sigs.isEmpty then (if d.ok.isOk then say "nothing to compare" else say s!"refused by both: {match d.ok with | .error e => e | _ => ""}") else
        let r := [firstDiff d.structs.toList p.defs.structs.toList, firstDiff d.enums.toList p.defs.enums.toList, firstDiff d.sigs.toList p.defs.sigs.toList, firstDiff d.globals.toList p.defs.globals.toList]
        match r.filterMap id with
        | [] => say s!"same {d.structs.size} {d.enums.size} {d.sigs.size} {d.globals.size}"
        | x :: _ => say s!"differs: {x}"
