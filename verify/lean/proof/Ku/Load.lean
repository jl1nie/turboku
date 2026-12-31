import Ku.Judge
import Ku.TypedRead
import Ku.BaseRead
/-! One program of a dump: the functions for the judge, and the program for the machine with what the judge has cleaned up. -/
namespace Ku
open Ku.Judge
structure Loaded where
  name : String
  said : String
  D : Defs
  fs : Array FunI
  code : Nat → Nat
  case : Base.Case
  globs : Array VF
/-- `mode` 0: events and clean-ups as the compiler has them; 1: those of Lean. -/
def load (c : String) (mode : Nat) : Except String Loaded := do
  let l := c.splitOn "\n"
  let p ← Whole.read c
  let q := Base.Case.read c
  let has := (l.filter (·.startsWith "F ")).map fun x => (x.splitOn " ").getD 1 ""
  -- One that was refused early has no events there.
  let more := (p.last.map fun g => (List.range (g.clos.size + 1)).map fun n => s!"f{g.id}_{n}").flatten.filter (!has.contains ·)
  let ids := (has ++ more).toArray
  let code (f n : Nat) := (ids.findIdx? (· == s!"f{f}_{n}")).getD ids.size
  let mut fs : Array FunI := ((q.pr.funs.map fun (f : Base.Fun) => ({ name := "", evs := #[], types := #[], mine := #[], params := f.params, prim := f.prim } : FunI)) ++ more.map fun _ => default).toArray
  for g in p.last do for n in List.range (g.clos.size + 1) do
    let k := code g.id n
    let was := q.pr.funs.getD k { params := if n = 0 then List.range g.params else (g.clos.getD (n - 1) default).params, evs := [] }
    let (evs, types) := Mean.eventsT { D := p.defs, F := g, code, first := mode == 1, asIs := mode == 0 } n
    let sig := p.defs.sigs.getD g.id default
    let mine := (Array.range types.size).map fun x => x ≥ g.vars.size || (g.vars.getD x default).level == n
    let caught := if n = 0 then [] else (g.clos.getD (n - 1) default).caught
    let gone := if mode == 0 then some ((was.evs.map (·.gone)).toArray) else none
    let f : FunI := { name := if n = 0 then sig.name else s!"{sig.name}.{n}", evs := evs, types := types, mine := mine, params := was.params, names := g.vars.map (fun v => v.name), prim := was.prim, sig := (if n = 0 then some sig else none), caught := caught, gone := gone, hidden := g.vars.map (fun v => v.kind != .named), ptrs := types.map fun t => !p.defs.some_ (fun | .slice .. | .lent .. | .clo .. => true | _ => false) Defs.deep t }
    fs := fs.setIfInBounds k f
  for (f, k) in p.defs.sigs.toList.zipIdx do
    fs := fs.modify (code k 0) fun g => if g.name == "" then { g with name := f.name, sig := some f, types := f.params.toArray } else g
  let globs := (q.pr.globs.map (ofVal q.pr.globs.length)).toArray
  return { name := l.headD "", said := l.getD 1 "", D := p.defs, fs, code := (code · 0), case := q, globs }
/-- With the events of Lean, and cleaned up where the judge says. -/
def Loaded.runs (p : Loaded) (r : Said) (seeds steps : Nat) : String :=
  let q := p.case
  let funs := p.fs.toList.zipIdx.map fun (f, k) =>
    let was := q.pr.funs.getD k { params := f.params, evs := [] }
    let gone := r.gone.getD k #[]
    let list (x : Nat) : Bool := match f.types.getD x .void with | .list _ t => !p.D.numbers Defs.deep t | _ => false
    let what : Base.Do → Base.Do
      | .def_ x (.empty n) _ => .def_ x (.empty n) (if list x then [.num (.lit 0)] else [])
      | .begin_ x (.list l n) => .begin_ x (.list (if list x then l.map fun _ => .none else l) n)
      | d => d
    { was with solo := (List.range f.types.size).filter fun x => p.D.own (f.types.getD x .void), evs := (f.evs.mapIdx fun i e => ({ what := what e.what, to := e.to, by_ := e.by_, gone := gone.getD i [] } : Base.Ev)).toList }
  -- Whether there is an array longer than what is kept of one.
  let long (t : Ty) : Bool := p.D.some_ (fun | .arr n _ | .list n _ => n > Mean.ROOM | _ => false) Defs.deep t
  let small := p.D.globals.any (fun g => long g.ty) || p.fs.any fun f => f.types.any long
  let mains := (p.fs.findIdx? (·.name.startsWith "t_")).getD 0
  Base.Case.runs { q with pr := { q.pr with funs }, main := (p.fs.findIdx? (·.name == "main")).getD mains } seeds steps small
end Ku
