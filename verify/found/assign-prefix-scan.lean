import Ku.EventScope
import Ku.EventBareMake
import Ku.EventAssignSites
import Ku.EventAssignOpenMany
import Ku.EventSwapTailLink
import Ku.EventSwapWholeTail
open Ku Ku.Base Ku.Judge Ku.Event Ku.Event.Revised

/-- Adapted from the user's independently checked least may-dead scan. -/
def deadSets (f : FunI) : Array (List Nat) := Id.run do
  let n := f.evs.size
  let mut d : Array (List Nat) := Array.replicate n []
  let mut go := true
  while go do
    go := false
    for i in [0:n] do
      let e := f.evs.getD i default
      let b := d.getD i []
      let a := match e.what with | .begin_ x _ => b.filter (· != x) | w => un b (killsSlot w)
      for t in e.to do if t < n then
        let o := d.getD t []
        let u := un o a
        if u.length != o.length then d := d.setIfInBounds t u; go := true
  return d

def modelFun (c : Cx) : Fun :=
  { params := c.f.params, prim := c.f.prim, evs := c.f.evs.toList.map fun e =>
      { what := Mean.machineWhat c.D c.f.types e.what, to := e.to, by_ := e.by_ } }

/-- For ordinary def and call, the very prefix used by F. For open,
inspect both the real delayed Judge installation schedule and the
serial per-name schedule (the latter is used only by suitable F
subcases, so it is counted separately). -/
def assignPrefixes (c : Cx) (i : Nat) (w : W) : List (String × Nat × Fact) := Id.run do
  let e := c.f.evs.getD i default
  let w := reset w i
  match e.what with
  | .def_ x how ps =>
    match how with
    | .clo .. => return []
    | .mark .. => return [("mark.parts",x,(defPartsJ e.extra (defPtr c x) ps c w).2.f)]
    | _ => return [("def.prepare",x,(defPrepare c x e.extra ps c w).2.f)]
  | .call x f args =>
    if callComes c w f args then return [("call.cleared",x,(callCleared c w f args).f)] else return []
  | .open_ p ns _ =>
    let (r,mid) := there p false c w
    let owned := c.D.own r.ty
    let v := match p.root,p.way with
      | .var x,[] => if c.f.mine.getD x true || owned then some x else none
      | _,_ => none
    let marks := match v with
      | some x => mid.f.marks.filterMap fun m => if m.var == x then some x else none
      | none => []
    let (got,after) := openPartsJ mid.f.asked ns c mid
    let mut current := after
    let mut result := []
    for (x,g) in got.2 do
      -- Mark preparation precedes gets in openBindJ; the scanner also
      -- inspects that exact prepared fact, not just event entry/exit.
      let pre := if marky c.D (c.f.types.getD x .void) then
        let f := current.f
        let ms := (f.marks.filter fun m => marks.contains m.var).map (fun m => { m with var := 1000005 }) ++ f.marks
        { current with f := { f with marks :=
          if marks.isEmpty && (match r.ty with | .enum .. => true | _ => false) then ⟨1000005, [], [], [], []⟩ :: ms else ms } }
        else current
      result := result ++ [("open.delayed",x,pre.f)]
      current := (openBindJ c r marks [(x,g)] c current).2
    if ns.length == 1 then
      for (x,q) in ns do result := result ++ [("open.single",x,(openSinglePart c w p q).2.f)]
    -- Only numerical, mark-free names: inspect the concrete serial
    -- prefix schedule used by EventAssignOpenMany.
    if ns.all (fun (x,q) => (match q with | .num _ => true | _ => false) && !marky c.D (c.f.types.getD x .void)) then
      let mut serial := mid
      for (x,q) in ns do
        let (g,pre) := part q true c { serial with f := { serial.f with asked := mid.f.asked } }
        result := result ++ [("open.numeric.serial",x,pre.f)]
        serial := (gets x {g with marks := []} c pre).2
    return result
  | .swap old p x =>
    let h := swapHandW c w x
    let r := swapThereW c w x p
    -- The no-arena suffix is the proven F fragment, not an assumed
    -- implementation of the arena-reset branch.
    if arenaTy c.D r.1.ty then return []
    match swapWhole c p with
    | some y =>
      let was := swapWasWholeW c w x y
      return [("swap.whole",old,(swapReplacedW c was.2 y old h.1 was.1).f)]
    | none =>
      let was := swapWasW c w x p
      return [("swap.other",old,(swapMarked c r.1 h.1 was.1 was.2 old).f)]
  | _ => return []

structure PrefixCounts where
  count : Nat := 0
  bad : Nat := 0
  withDead : Nat := 0
  withArena : Nat := 0
  deriving Inhabited, Repr

structure PrefixAudit where
  stages : List (String × PrefixCounts) := []
  bare : Nat := 0
  bareRoot : Nat := 0
  bareAsked : Nat := 0
  examples : List String := []
  deriving Inhabited

def PrefixAudit.merge (a b : PrefixAudit) : PrefixAudit :=
  { stages := b.stages.foldl (fun acc (k,n) =>
      let old := (acc.lookup k).getD {}
      (k,{count := old.count+n.count,bad := old.bad+n.bad,withDead := old.withDead+n.withDead,withArena := old.withArena+n.withArena}) :: acc.filter (·.1 != k)) a.stages
    bare := a.bare+b.bare, bareRoot := a.bareRoot+b.bareRoot, bareAsked := a.bareAsked+b.bareAsked
    examples := (a.examples++b.examples).take 20 }

def checkPrefixes (c : Cx) (i : Nat) (w : W) (dead : List Nat) (nm : String) : PrefixAudit := Id.run do
  let e := c.f.evs.getD i default
  let m := modelFun c
  let me : Ev := {what := Mean.machineWhat c.D c.f.types e.what,to := e.to,by_ := e.by_}
  let mut a : PrefixAudit := {}
  for (stage,x,f) in assignPrefixes c i w do
    let old := (a.stages.lookup stage).getD {}
    let good := assignSiteCheck c.f m me dead f && arenaNamesCheck f
    let n : PrefixCounts := {
      count := old.count+1
      bad := old.bad+(if good then 0 else 1)
      withDead := old.withDead+(if dead.isEmpty then 0 else 1)
      withArena := old.withArena+(if (f.last++f.marks.flatMap (·.arenas)).isEmpty then 0 else 1) }
    a := {a with stages := (stage,n) :: a.stages.filter (·.1 != stage)}
    if !good && a.examples.length < 20 then
      a := {a with examples := a.examples ++ [s!"PREFIX {nm} #{i} {stage} x{x} site={assignSiteCheck c.f m me dead f} arena={arenaNamesCheck f}"]}
  match e.what with
  | .def_ _ (.bare tag) ps =>
    a := {a with bare := a.bare+1}
    if let [.take ⟨r,[]⟩ _] := ps then
      a := {a with bareRoot := a.bareRoot+1,bareAsked := a.bareAsked+(if bareRootActiveCheck w.f r tag then 1 else 0)}
  | _ => pure ()
  return a

partial def flowPrefixes (c : Cx) (nm : String) (dead : Array (List Nat)) : PrefixAudit := Id.run do
  let mut audit : PrefixAudit := {}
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
      if last then audit := audit.merge (checkPrefixes c k w (dead.getD k []) nm)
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
  return audit

def main (args : List String) : IO Unit := do
  let mut programs := 0; let mut accepted := 0; let mut skipped := 0
  let mut audit : PrefixAudit := {}
  for file in args do
    for row in ((← IO.FS.readFile file).splitOn "### ").drop 1 do
      match load row 1 with
      | .error _ => skipped := skipped+1
      | .ok p =>
        if !p.fs.any (fun f => f.name == "main" || f.name.startsWith "t_") ||
            p.fs.any (fun f => (f.name == "main" || f.name.startsWith "t_") && f.evs.isEmpty) then
          skipped := skipped+1
          continue
        programs := programs+1
        let r := solve p.D p.fs p.code p.globs {atUse := true}
        if !r.errs.all List.isEmpty then continue
        accepted := accepted+1
        for (f,k) in p.fs.zipIdx do
          if f.prim != .no || f.evs.isEmpty then continue
          let c : Cx := {D := p.D,fs := p.fs,code := p.code,t := r.t,me := k,f := {f with gone := some (r.gone.getD k #[])},o := {atUse := true},nums := true}
          audit := audit.merge (flowPrefixes c (p.name ++ " " ++ f.name) (deadSets f))
  IO.println s!"SUM programs {programs} accepted {accepted} skipped {skipped}"
  for (name,n) in audit.stages do IO.println s!"PREFIX {name}: {reprStr n}"
  IO.println s!"BARE total {audit.bare} root {audit.bareRoot} singletonAsked {audit.bareAsked}"
  for e in audit.examples do IO.println e
