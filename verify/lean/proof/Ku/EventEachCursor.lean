import Ku.EventCursorRest
import Ku.Load
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover

/- A conservative experimental classifier: exactly the pointer slot of
a typed Each statement, not every Made variable, not the raw end
sentinels of chain.start. The source compiler emits a Lent type
already for Each slots whose element place is writable. -/
mutual
partial def eachCursorE (e : TE) : List Nat :=
  (match e.k with | .do_ b _ => eachCursorB b | _ => []) ++ (Mean.TE.parts e).flatMap eachCursorE
partial def eachCursorB (b : List TS) : List Nat :=
  b.flatMap fun s =>
    (match s with | .each p _ _ _ _ => [p] | _ => []) ++
    let (es,bs) := Mean.TS.inside s
    es.flatMap eachCursorE ++ bs.flatMap eachCursorB
end

def eachCursorNames (f : Fn) : List Nat :=
  (eachCursorB f.body ++ f.clos.toList.flatMap (fun k => eachCursorB k.body)).eraseDups

def eachCursorVar (f : Fn) (x : Nat) : Bool :=
  (eachCursorNames f).contains x &&
    match f.vars[x]? with
    | some v => v.kind != .named && !v.param && !v.caught && (match v.ty with | .ptr _ => true | _ => false)
    | none => false

/-- Only those compiler-created cursor slots which were previously raw
pointer types are converted to read-only lent. Already typed mutable
Lent slots are unchanged. Candidate only: the production Mean is
intentionally untouched during the fixed-Judge/Mean corpus audit. -/
def eachCursorType (f : Fn) (x : Nat) (t : Ty) : Ty :=
  if eachCursorVar f x then match t with | .ptr u => .lent u false | _ => t else t

def eachCursorFn (f : Fn) : Fn :=
  {f with vars := f.vars.mapIdx (fun i v => {v with ty := eachCursorType f i v.ty})}

def eachEventsT (c : Mean.Cfg) (n : Nat) : Array Mean.Node × Array Ty :=
  Mean.eventsT (if c.asIs then c else {c with F := eachCursorFn c.F}) n

theorem each_type_only_selected {f : Fn} {x : Nat} {t : Ty}
    (h : eachCursorVar f x = false) : eachCursorType f x t = t := by simp [eachCursorType,h]

theorem each_type_readonly {f : Fn} {x : Nat} {u : Ty}
    (h : eachCursorVar f x = true) : eachCursorType f x (.ptr u) = .lent u false := by simp [eachCursorType,h]

theorem each_type_not_raw_pointer {f : Fn} {x : Nat} {t : Ty}
    (h : eachCursorType f x t ≠ t) :
    ∃ u, t = .ptr u ∧ eachCursorType f x t = .lent u false ∧ eachCursorVar f x = true := by
  cases e : eachCursorVar f x
  · exact (h (each_type_only_selected e)).elim
  · cases t <;> simp [eachCursorType,e] at h
    case ptr u => exact ⟨u,rfl,each_type_readonly e,rfl⟩

/- Experimental loader: the only change from Ku.load is the call to eachEventsT. This lets the audit compare both Judge and execution with the identical source dump. -/
def loadEachCandidate (c : String) (mode : Nat) : Except String Loaded := do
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
    let (evs, types) := eachEventsT { D := p.defs, F := g, code, first := mode == 1, asIs := mode == 0 } n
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

#print axioms each_type_only_selected
#print axioms each_type_readonly
#print axioms each_type_not_raw_pointer
end Ku.Event.Revised
