import Ku.First
import Ku.Words

/-! # From what `solve` finds to a `Cert`

Nothing is proved of this and nothing has to be: `accepts` goes over the result again. The facts are found by going round until nothing is
new, in the way that `flow` of the judge does, which keeps them to itself. -/
namespace Ku.First
open Ku Ku.Base Ku.Judge Ku.Event.Revised
set_option autoImplicit false

/-- The same program with `usize` as the number of 16 bits that it is, and with the events that the machine has (`Mean.machineWhat`: what an empty
list is filled with). -/
def norm (p : Loaded) : Loaded :=
  { p with D := p.D.words, fs := p.fs.map fun f => { f with
      types := f.types.map (·.word_), evs := f.evs.map fun e => { e with what := Mean.machineWhat p.D f.types e.what }
      sig := f.sig.map fun s => { s with params := s.params.map (·.word_), ret := s.ret.word_ } } }

/-- `flow`, with the facts of the last pass. -/
partial def factsOf (c : Cx) : Array (Option Fact) × Bool := Id.run do
  let n := c.f.evs.size
  let mut preds := Array.replicate n 0
  for e in c.f.evs do for t in e.to do preds := preds.modify t (· + 1)
  let mut at_ : Array (Option Fact) := (Array.replicate n none).setIfInBounds 0 (some (begins c))
  let mut todo : Array Bool := (Array.replicate n false).setIfInBounds 0 true
  let mut w : W := { f := {vs := #[]} }
  let mut seen : Array (Option Fact) := Array.replicate n none
  let mut last := false
  let mut i := 0
  let mut rounds := 0
  let mut turned : Array Nat := Array.replicate n 0
  let head (t : Nat) : Bool := match (c.f.evs.getD t default).what with | .head => true | _ => false
  let meet (h g : Fact) (t times : Nat) : Fact := if c.nums && head t then { h.join g with nums := h.nums.turn (fullOf c.f.types) g.nums (times > 1) } else h.join g
  while true do
    if i ≥ n then
      if last then break
      if !todo.any id || rounds > 60 then last := true; todo := at_.map (·.isSome)
      i := 0; rounds := rounds + 1
      continue
    if !todo.getD i false then i := i + 1; continue
    todo := todo.setIfInBounds i false
    let some f := at_.getD i none | i := i + 1; continue
    let mut k := i
    w := { w with f := f }
    while true do
      if last && (seen.getD k none).isNone then seen := seen.setIfInBounds k (some w.f)
      let (w', l) := goes c k w
      w := { w' with f := {vs := #[]} }
      match l with
      | [(t, g)] =>
        if preds.getD t 0 = 1 then k := t; w := { w with f := g }; continue
        match at_.getD t none with
        | none => at_ := at_.setIfInBounds t (some g); todo := todo.setIfInBounds t true
        | some h => if !h.has g then turned := turned.modify t (· + 1); at_ := at_.setIfInBounds t (some (meet h g t (turned.getD t 0))); todo := todo.setIfInBounds t true
      | l =>
        for (t, g) in l do
          match at_.getD t none with
          | none => at_ := at_.setIfInBounds t (some g); todo := todo.setIfInBounds t true
          | some h =>
            if preds.getD t 0 = 1 then
              if !h.has g || !g.has h then at_ := at_.setIfInBounds t (some g); todo := todo.setIfInBounds t true
            else if !h.has g then turned := turned.modify t (· + 1); at_ := at_.setIfInBounds t (some (meet h g t (turned.getD t 0))); todo := todo.setIfInBounds t true
      break
    i := i + 1
  return (seen, w.mixed)

/-- What holds on all ways (`all`) or on some way to an event, from the event before on. `top`: of an event that nobody gets to. -/
partial def along (evs : Array Mean.Node) (all : Bool) (start top : List Nat) (step : Nat → List Nat → List Nat) : Array (List Nat) := Id.run do
  let n := evs.size
  let mut a : Array (List Nat) := (Array.replicate n top).setIfInBounds 0 start
  let mut more := true
  while more do
    more := false
    for i in [0:n] do
      let out := step i (a.getD i [])
      for t in (evs.getD i default).to do
        let was := a.getD t []
        let now := if all then was.filter out.contains else un was out
        if now.length != was.length then a := a.setIfInBounds t now; more := true
  return a

def certify (p : Loaded) : Cert := Id.run do
  let r := solve p.D p.fs p.code p.globs {atUse := true}
  let fns := (Array.range p.fs.size).map fun k => Id.run do
    let f := p.fs.getD k default
    let c : Cx := { D := p.D, fs := p.fs, code := p.code, t := r.t, me := k, f := { f with gone := some (r.gone.getD k #[]) }, o := {atUse := true}, nums := true }
    if f.prim != .no || f.evs.isEmpty then return ({} : FnCert)
    let (facts, mixed) := factsOf c
    -- How many are in an array or a list that a variable has is not kept from one event to the next: that is not in what the proof says of numbers.
    let kept (k : Num.Key) : Bool := match k with | .var _ => true | .len x => match f.types.getD x .void with | .slice .. => true | _ => false
    let facts := facts.map (·.map fun g => { g with nums := { span := g.nums.span.filter (kept ·.1), gap := g.nums.gap.filter fun q => kept q.1.1 && kept q.1.2 } })
    let what (i : Nat) : Do := (f.evs.getD i default).what
    let gone (i : Nat) := (r.gone.getD k #[]).getD i []
    let lits : Array (Option (Nat × Int)) := (Array.range f.evs.size).map fun t => Id.run do
      let from_ := (List.range f.evs.size).filter fun i => (f.evs.getD i default).to.contains t
      let one (i : Nat) : Option (Nat × Int) := match what i, (f.evs.getD i default).by_ with
        | .def_ x .same [.num (.lit n)], .any => if (gone i).isEmpty then some (x, n) else none
        | _, _ => none
      match from_ with
      | [] => return none
      | i :: l => return if t != 0 && l.all (one · == one i) then one i else none
    return { facts, mixed, gone := (Array.range f.evs.size).map gone, lit := lits
             dead := along f.evs false [] [] fun i l => un l (ended (what i))
             bound := along f.evs true f.params (List.range f.types.size) fun i l => un l (Ku.Event.Revised.binds (what i)) }
  return { t := r.t, fns }

/-- What in it is not accepted, for whoever looks for the reason. -/
def refused (p : Loaded) (C : Cert) : List String :=
  let xs := functionScope p
  (if functionScopeCheck p xs && xs.contains (main p) && main p < p.fs.size && (fn p (main p)).params.isEmpty && p.fs.size == p.case.pr.funs.length then [] else ["the functions"]) ++
  xs.flatMap fun k =>
    (if (fn p k).evs.size > 0 && (fc C k).facts.size == (fn p k).evs.size && entryOk p C k then [] else [s!"where {(fn p k).name} begins"]) ++
    (List.range (fn p k).evs.size).flatMap fun i =>
      let say (b : Bool) (s : String) := if b then [] else [s!"{s}: {((reprStr (fn p k |>.evs.getD i default).what).splitOn " ").headD ""}"]
      say (namesOk p C k i) "names" ++ if !((fc C k).facts.getD i none).isSome then [] else
        say (decide (Ku.Cover.Ok (cx p C k) (goes (cx p C k) i (at_ C k i)).1)) "a complaint" ++ say (waysOk p C k i) "the next fact" ++ say (tablesOk p C k i) "the tables" ++
        say (Ku.Event.Revised.evShapeExtended (S p) k (fn p k |>.evs.getD i default).what).isNone "types"

end Ku.First
