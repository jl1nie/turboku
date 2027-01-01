import Ku.Load
import Ku.EventPriorCheck
import Ku.EventSettledCheck
open Ku Ku.Base Ku.Judge Ku.Event.Revised

partial def flowPrior (c : Cx) : List (Nat × String × Nat × Nat) × Nat := Id.run do
  let mut violations : List (Nat × String × Nat × Nat) := []
  let mut checked := 0
  let n := c.f.evs.size
  let mut preds := Array.replicate n 0
  for e in c.f.evs do for t in e.to do preds := preds.modify t (· + 1)
  let mut at_ : Array (Option Fact) := (Array.replicate n none).setIfInBounds 0 (some (begins c))
  let mut todo : Array Bool := (Array.replicate n false).setIfInBounds 0 true
  let mut w : W := { f := {vs := #[]} }
  let mut last := false
  let mut i := 0
  let mut rounds := 0
  let mut gone : Array (List (Nat × Bool)) := Array.replicate n []
  let mut turned : Array Nat := Array.replicate n 0
  let head (t : Nat) : Bool := match (c.f.evs.getD t default).what with | .head => true | _ => false
  -- Where turns of a loop meet, numbers that move on go all the way.
  let meet (h g : Fact) (t times : Nat) : Fact := if c.nums && head t then { h.join g with nums := h.nums.turn (fullOf c.f.types) g.nums (times > 1) } else h.join g
  while true do
    if i ≥ n then
      if last then break
      if !todo.any id || rounds > 60 then
        last := true; todo := at_.map (·.isSome); w := { w with errs := if rounds > 60 then ["no end"] else [] }
      i := 0; rounds := rounds + 1
      continue
    if !todo.getD i false then i := i + 1; continue
    todo := todo.setIfInBounds i false
    let some f := at_.getD i none | i := i + 1; continue
    let mut k := i
    w := { w with f := f }
    while true do
      if last then
        checked := checked + 1
        for (kind, part, x) in eventPriorBad c k w do
          if !(violations.contains (k,kind,part,x)) then violations := (k,kind,part,x) :: violations
      let (w', l) := goes c k w
      w := { w' with f := {vs := #[]} }
      gone := gone.setIfInBounds k w'.gone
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
    if last then i := i + 1
    else i := i + 1
  return (violations, checked)

def potential (c : Cx) (e : Mean.Node) : Bool := match e.what with
  | .def_ _ how ps => match how with | .clo .. => false | _ => ps.drop 1 |>.any (fun p => (wholeMove p).isSome)
  | .call _ _ xs => (xs.drop 1).any (fun x => c.D.own (c.f.types.getD x .void))
  | .open_ _ ps _ => (ps.drop 1).any (fun p => (wholeMove p.2).isSome)
  | _ => false

partial def oldShape (D : Defs) : Ty → Shp
  | .arr n t => (List.replicate (min n Mean.ROOM) (oldShape D t)).foldr .cons .nil
  | .struct i a => ((D.fields i a).map (oldShape D)).foldr .cons .nil
  | _ => .num
def main (a : List String) : IO Unit := do
  let text ← IO.FS.readFile (a.getD 0 "")
  let o : Opt := { atUse := true }
  let fingerprints := a.contains "fingerprint"
  let emptyOnly := a.contains "empty-only"
  for raw in (text.splitOn "### ").drop 1 do
    let name := (raw.splitOn "\n").headD ""
    match load raw 1 with
    | .error _ => IO.println s!"CASE {name} no_tree 0 0 0 0 0 0"
    | .ok p =>
      if fingerprints then
        let sig := p.fs.map fun f => (f.name,f.evs.map (fun e => (e.what,e.to,e.by_,e.extra)),f.types,f.mine,f.params,f.caught,f.prim)
        IO.println s!"HASH {name} {hash (reprStr (sig,p.globs))}"
        continue
      if !p.fs.any (fun f => f.name == "main" || f.name.startsWith "t_") || p.fs.any (fun f => (f.name == "main" || f.name.startsWith "t_") && f.evs.isEmpty) then
        IO.println s!"CASE {name} no_tree 0 0 0 0 0 0"
        continue
      let mut candidates := 0
      let mut events := 0
      let mut functions := 0
      let mut untyped := 0
      let mut staticBad : List (String × Nat × String × String) := []
      for (f,k) in p.fs.zipIdx do
        if f.prim != .no || f.evs.isEmpty then continue
        functions := functions + 1
        let c : Cx := {D := p.D,fs := p.fs,code := p.code,t := default,me := k,f,o,nums := true}
        candidates := candidates + (f.evs.filter (potential c)).size
        events := events + f.evs.size
        for (e,i) in f.evs.zipIdx do
          untyped := untyped + untypedTakes c e
          for bad in settledEventBad c e do
            if emptyOnly && !(bad.startsWith "empty-") then continue
            staticBad := (f.name,i,bad,(reprStr e.what).replace "\n" " ") :: staticBad
      let tys := ((p.fs.toList.flatMap fun f => f.types.toList) ++ p.D.globals.toList.map (·.ty)).eraseDups
      let shapeBad := tys.any fun t => !p.D.endless t && oldShape p.D t != Mean.shape p.D t
      if shapeBad then
        IO.println s!"BAD\t{name}\tshape-equivalence"
        IO.println s!"CASE {name} refused {events} {functions} {candidates} 0 0 1"
        return
      if emptyOnly then
        for (fn,i,kind,detail) in staticBad.reverse do IO.println s!"BAD\t{name}\t{fn}\t{i}\t{kind}\t{detail}"
        IO.println s!"CASE {name} unchecked {events} {functions} 0 0 0 {staticBad.length}"
        if !staticBad.isEmpty then return
        continue
      let r := solve p.D p.fs p.code p.globs o
      let accepted := r.errs.all List.isEmpty
      IO.println s!"VERDICT\t{name}\t{accepted}\t{untyped}"
      if accepted then IO.println s!"MACHINE\t{name}\t{p.runs r 12 2500}"
      if !staticBad.isEmpty then
        for (fn,i,kind,detail) in staticBad.reverse do
          IO.println s!"BAD\t{name}\t{fn}\t{i}\t{kind}\t{detail}\t{accepted}"
        IO.println s!"CASE {name} {if accepted then "taken" else "refused"} {events} {functions} {candidates} 0 0 {staticBad.length}"
        return
      if candidates == 0 then
        IO.println s!"CASE {name} {if accepted then "taken" else "refused"} {events} {functions} 0 0 0 0"
        continue
      let mut checked := 0
      let mut bad := 0
      let mut funcs := 0
      for (f,k) in p.fs.zipIdx do
        if f.prim != .no || f.evs.isEmpty then continue
        let c : Cx := {D := p.D,fs := p.fs,code := p.code,t := r.t,me := k,f,o,nums := true}
        if !f.evs.any (potential c) then continue
        funcs := funcs + 1
        let (bs,n) := flowPrior c
        checked := checked + n; bad := bad + bs.length
        for (i,kind,j,x) in bs do
          IO.println s!"BAD\t{name}\t{f.name}\t{i}\tprior-{kind}\tpart={j}, x={x}\t{accepted}"
      IO.println s!"CASE {name} {if accepted then "taken" else "refused"} {events} {functions} {candidates} {funcs} {checked} {bad}"
      if bad > 0 then return
