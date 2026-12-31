import Ku.Load
/-! How far the machine gets: for each program that the judge takes, whether some run comes to the end, with what the runs stop, and which events of
its own functions no run passes. The machine itself is that of `Base.lean`; only where it is is written down here. Arguments: dump, seeds, steps. -/
open Ku Ku.Judge
initialize seenRef : IO.Ref (Array (Nat × Nat)) ← IO.mkRef #[]
/-- Writes it down; how many there are then. -/
@[noinline, never_extract] unsafe def tickU (k i : Nat) : Nat := match unsafeIO (seenRef.modifyGet fun a => (a.size + 1, a.push (k, i))) with | .ok n => n | .error _ => 1
@[implemented_by tickU, never_extract] opaque tick (k i : Nat) : Nat
namespace Ku.Base
def runT (pr : Prog) : Nat → Rest
  | 0 => fun _ st => if tick 1000000 0 = 0 then .ok (.int 0, st) else .stop
  | n + 1 => fun j st => match j with
    | .ev k i _ => if tick k i = 0 then .stop else step pr (runT pr n) n j st
    | _ => step pr (runT pr n) n j st
end Ku.Base
def Ku.Loaded.ready (p : Loaded) (r : Said) : Base.Prog × Nat × Bool :=
  let q := p.case
  let funs := p.fs.toList.zipIdx.map fun (f, k) =>
    let was := q.pr.funs.getD k { params := f.params, evs := [] }
    let gone := r.gone.getD k #[]
    let list (x : Nat) : Bool := match f.types.getD x .void with | .list _ t => !p.D.numbers Defs.deep t | _ => false
    let what : Base.Do → Base.Do
      | .def_ x (.empty n) _ => .def_ x (.empty n) (if list x then [.num (.lit 0)] else [])
      | .begin_ x (.list l n) => .begin_ x (.list (if list x then l.map fun _ => .none else l) n)
      | d => d
    { was with evs := (f.evs.mapIdx fun i e => ({ what := what e.what, to := e.to, by_ := e.by_, gone := gone.getD i [] } : Base.Ev)).toList }
  let long (t : Ty) : Bool := p.D.some_ (fun | .arr n _ | .list n _ => n > Mean.ROOM | _ => false) Defs.deep t
  let small := p.D.globals.any (fun g => long g.ty) || p.fs.any fun f => f.types.any long
  let mains := (p.fs.findIdx? (·.name.startsWith "t_")).getD 0
  ({ q.pr with funs }, (q.fnames.findIdx? (· == "main")).getD mains, small)
/-- The events that a way leads to. -/
partial def ways (f : Base.Fun) (todo : List Nat) (seen : Array Bool) : Array Bool := match todo with
  | [] => seen
  | i :: r => if seen.getD i true then ways f r seen else ways f ((f.evs[i]?.map (·.to)).getD [] ++ r) (seen.set! i true)
def word (s : String) : String := ((s.replace "\n" " " |>.splitOn " ").headD "").replace "Ku.Base.Do." ""
def main (a : List String) : IO Unit := do
  let t ← IO.FS.readFile (a.getD 0 ""); let seeds := (a.getD 1 "12").toNat!; let steps := (a.getD 2 "2500").toNat!
  for c in (t.splitOn "### ").drop 1 do
    match load c 1 with
    | .error e => IO.println s!"{(c.splitOn "\n").headD ""}\tnot read {e}"
    | .ok p =>
      if !p.fs.any (fun f => f.name == "main") || p.fs.any (fun f => f.name == "main" && f.evs.isEmpty) then IO.println s!"{p.name}\tno tree"; continue
      let r := solve p.D p.fs p.code p.globs {}
      if !(p.fs.zip r.errs).all (·.2.isEmpty) then IO.println s!"{p.name}\trefused"; continue
      let (pr, main_, small) := p.ready r
      let mut all : Array (Nat × Nat) := #[]; let mut ok := 0; let mut bad := 0; let mut ch := 0; let mut ends : List String := []
      for s in List.range seeds do
        seenRef.set #[]
        let orc := (if s % 2 = 0 then Base.coins else Base.few) 400 (s * 7919 + 1)
        let g := Base.runT pr steps (Base.Todo.call main_ [] []) { objs := pr.globs.map fun v => { val := v }, orc := orc, small := small || s % 2 = 1 }
        let (o, b, c) := match g with | .ok (_, st) => (1, 0, if st.changed then 1 else 0) | .bad _ => (0, 1, 0) | .stop => (0, 0, 0)
        ok := ok + o; bad := bad + b; ch := ch + c
        let seen ← seenRef.get
        all := all ++ seen.toList.eraseDups.toArray
        if o + b = 0 then
          let steps_ := seen.any (·.1 == 1000000)
          let (k, i) := seen.back?.getD (0, 0)
          let e := ((pr.funs[k]?).bind (·.evs[i]?))
          ends := ends ++ [if steps_ then "steps" else match e with | some e => word (reprStr e.what) ++ (if e.to.isEmpty then "(no way on)" else "") ++ " in " ++ (p.fs.getD k default).name | none => "?"]
      let own := pr.funs.zipIdx.filter fun (_, k) => let n := (p.fs.getD k default).name; !(n.splitOn ".").any (fun w => ["arena", "mem", "str", "fmt", "names", "os", "stream", "con"].contains w) && all.contains (k, 0)
      let own := own.map fun (f, k) => (f, k, ways f [0] (Array.replicate f.evs.length false))
      let tot := own.foldl (fun n (_, _, w) => n + (w.filter id).size) 0
      let miss := own.flatMap fun (f, k, w) => (f.evs.zipIdx.filter fun (_, i) => w.getD i false && !all.contains (k, i)).filterMap fun (e, i) =>
        -- the first one behind one that was passed, and by what that one goes on
        match f.evs.zipIdx.find? fun (b, j) => b.to.contains i && all.contains (k, j) with
        | some (b, _) => some s!"{(p.fs.getD k default).name}:{i}:{word (reprStr e.what)}<{word (reprStr b.what)}/{match b.by_ with | .when _ _ c => (word (reprStr c)).replace "Ku.Base." "" | .tag l => s!"tag{l.length}" | _ => "any"}{(b.to.findIdx? (· == i)).getD 0}"
        | none => none
      IO.println s!"{p.name}\tok {ok} bad {bad} changed {ch} of {seeds}\tevents {if miss.isEmpty then 1 else 0}/1\t{" | ".intercalate ends.eraseDups}\t{" ".intercalate (miss.take 40)}"
