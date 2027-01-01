open Ku Ku.Base Ku.Judge Ku.Event.Revised Ku.Event.Revised.Forms

def bump (l : List (String × Nat × Nat)) (k : String) (n m : Nat) : List (String × Nat × Nat) :=
  if l.any (·.1 == k) then l.map fun (a, x, y) => if a == k then (a, x + n, y + m) else (a, x, y) else l ++ [(k, n, m)]

/-- The types of the variables that it makes, and of those whose places it reads. -/
def typesOf (S : Cover.World) (k : Nat) (e : Do) : String :=
  let sh (x : Nat) := s!"{x} " ++ ((reprStr (S.ty k x)).replace "\n" " ").replace "Ku.Ty." ""
  let ofPart : Part → List Nat | .take p _ | .lend p _ _ | .num (.at_ p) | .num (.cut _ _ (.at_ p)) => (match p.root with | .var x => [x] | _ => []) | _ => []
  match e with
  | .def_ x _ ps => "; ".intercalate ((x :: ps.flatMap ofPart).map sh)
  | .look p _ => match p.root with | .var x => sh x | .glob g => ((reprStr (S.glob g)).replace "\n" " ")
  | _ => ""

/-- Of the programs that the judge takes: the events of functions that run, reached in the last pass, by name, and those that
fit no site (`formGaps`) or whose types do not (`shapeGaps`), with the number of programs they are in. For an `open_` both orders are run, that of the judge and that of the
machine (EventOpenSerial.lean): where they come out at another fact,
that is a gap. -/
def main (args : List String) : IO Unit := do
  let mut n := 0; let mut skipped := 0; let mut acc := 0; let mut whole := 0; let mut events := 0; let mut lacking := 0
  let mut names : List (String × Nat × Nat) := []; let mut gaps : List (String × Nat × Nat) := []; let mut alone : List (String × Nat × Nat) := []
  let mut kinds : List (String × Nat × Nat) := []
  let mut first : List (String × String) := []
  for file in args do
    for row in ((← IO.FS.readFile file).splitOn "### ").drop 1 do
      match load row 1 with
      | .error _ => skipped := skipped + 1
      | .ok p =>
        if !p.fs.any (fun f => f.name == "main" || f.name.startsWith "t_") ||
            p.fs.any (fun f => (f.name == "main" || f.name.startsWith "t_") && f.evs.isEmpty) then
          skipped := skipped + 1
          continue
        n := n + 1
        let r := solve p.D p.fs p.code p.globs {atUse := true}
        if !r.errs.all List.isEmpty then continue
        acc := acc + 1
        let mut here : List (String × Nat × Nat) := []; let mut mine : List (String × Nat × Nat) := []
        let xs := functionScope p
        let S := world p
        for (f, k) in p.fs.zipIdx do
          if !xs.contains k || f.prim != .no || f.evs.isEmpty then continue
          let c : Cx := {D := p.D, fs := p.fs, code := p.code, t := r.t, me := k, f, o := {atUse := true}, nums := true}
          let (_, _, l) := flowForms c
          for (i, g) in l do
            let e := Mean.machineWhat p.D f.types (f.evs.getD i default).what
            let g := g ++ (shapeGaps S k e).map fun s => s ++ (if (f.name.splitOn ".").length > 1 then " in " ++ f.name else "")
            mine := bump mine (formName c i) 1 0
            events := events + 1
            unless g.isEmpty do lacking := lacking + 1
            for s in g do
              here := bump here s 1 0
              unless first.any (·.1 == s) do first := first ++ [(s, s!"{p.name} {f.name} {i}" ++ if s.startsWith "types" then s!" {((reprStr e).replace "\n" " ").replace "Ku.Base." ""} : {typesOf S k e}" else "")]
        for (s, a, _) in mine do names := bump names s a 1
        for (s, a, _) in here do gaps := bump gaps s a 1
        for k in (here.map fun (s, _, _) => (s.splitOn ":").headD "").eraseDups do kinds := bump kinds k 0 1
        match here with
        | [] => whole := whole + 1
        | [(s, _, _)] => alone := bump alone s 0 1
        | _ => pure ()
  IO.println s!"SUM programs {n} skipped {skipped} accepted {acc} allCovered {whole} events {events} uncovered {lacking}"
  for (s, _, b) in kinds do IO.println s!"KIND\t{s}\t{b}"
  for (s, a, b) in names.mergeSort (fun x y => x.2.1 ≥ y.2.1) do IO.println s!"EVENT\t{s}\t{a}\t{b}"
  for (s, a, b) in gaps.mergeSort (fun x y => x.2.2 ≥ y.2.2) do IO.println s!"GAP\t{s}\t{a}\t{b}\talone {((alone.find? (·.1 == s)).map (·.2.2)).getD 0}\t{((first.find? (·.1 == s)).map (·.2)).getD ""}"
