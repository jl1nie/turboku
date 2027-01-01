import Ku.Load
open Ku Ku.Base Ku.Judge

def partStep : Step → Bool | .part _ => true | _ => false
def strongPlace (p : Place) : Bool :=
  match p.way with
  | .to :: w => w.all partStep
  | w => w.all partStep
def producesMore (e : Mean.Node) : Bool := match e.what with
  | .put q _ => q.way.getLast? == some (.elem .last)
  | _ => false

partial def flowMore (c : Cx) : Nat × Nat × Nat × Nat := Id.run do
  let mut callMore := 0
  let mut cleanMore := 0
  let mut defMore := 0
  let mut putGoneMore := 0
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
      let (w', l) := goes c k w
      if last then
        let remains := l.any (fun (_,f) => f.more.isSome)
        let kept := w.f.more.isSome && l.any (fun (_,f) => f.more == w.f.more)
        let what := (c.f.evs.getD k default).what
        match what with
        | .call .. => if remains then callMore := callMore + 1
        | .def_ .. => if kept then defMore := defMore + 1
        | _ => pure ()
        if !w'.gone.isEmpty && remains then
          match what with
          | .put .. => putGoneMore := putGoneMore + 1
          | _ => cleanMore := cleanMore + 1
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
  return (callMore,cleanMore,defMore,putGoneMore)

def main (args : List String) : IO Unit := do
  let raw ← IO.FS.readFile (args.getD 0 "")
  for row in (raw.splitOn "### ").drop 1 do
    let name := (row.splitOn "\n").headD ""
    match load row 1 with
    | .error _ => IO.println s!"CASE\t{name}\t0\t0\t0\t0\t0\t0\t0\t0\t0\t0\t0\tfalse"
    | .ok p =>
      let r := solve p.D p.fs p.code p.globs {atUse := true}
      let mut tags := 0
      let mut badTag := 0
      let mut more := 0
      let mut badMore := 0
      let mut changes := 0
      let mut badChange := 0
      let mut badSub := 0
      let mut callMore := 0
      let mut cleanMore := 0
      let mut defMore := 0
      let mut putGoneMore := 0
      for (f,k) in p.fs.zipIdx do
        if f.prim != .no then continue
        for (e,i) in f.evs.zipIdx do
          match e.what with
          | .tag _ =>
            tags := tags + 1
            let gone := (r.gone.getD k #[]).getD i []
            if !gone.isEmpty then
              badTag := badTag + 1
              IO.println s!"TAG_GONE\t{name}\t{f.name}\t{i}\t{reprStr gone}"
          | .put q _ =>
            if q.way.getLast? == some (.elem .last) then
              more := more + 1
              if !(strongPlace {q with way := q.way.dropLast}) then
                badMore := badMore + 1
                IO.println s!"MORE_COMPLEX\t{name}\t{f.name}\t{i}\t{reprStr q}"
          | .change q n =>
            changes := changes + 1
            if !strongPlace q then
              badChange := badChange + 1
              match n with
              | .bin 1 (.len _) (.lit _) =>
                badSub := badSub + 1
                IO.println s!"CHANGE_SUB_COMPLEX\t{name}\t{f.name}\t{i}\t{reprStr q}"
              | _ => pure ()
          | _ => pure ()
        if f.evs.any producesMore then
          let c : Cx := {D := p.D,fs := p.fs,code := p.code,t := r.t,me := k,f := {f with gone := some (r.gone.getD k #[])},o := {atUse := true},nums := true}
          let (a,b,d,e) := flowMore c
          callMore := callMore + a
          cleanMore := cleanMore + b
          defMore := defMore + d
          putGoneMore := putGoneMore + e
          if a+b > 0 then IO.println s!"CALL_CLEAN_MORE\t{name}\t{f.name}\t{a}\t{b}"
      IO.println s!"CASE\t{name}\t{tags}\t{badTag}\t{more}\t{badMore}\t{changes}\t{badChange}\t{badSub}\t{callMore}\t{cleanMore}\t{defMore}\t{putGoneMore}\t{r.errs.all List.isEmpty}"
