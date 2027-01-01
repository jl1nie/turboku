import Ku.Judge

/-! # `open_`: what the judge does, in parts, and one name after the other

The judge looks at every part before any name gets its own. The machine makes a part and gives it to its name at once. Here is
the judge's order, cut in parts, and the machine's order, done by the judge: where both come out at the same fact (`openSerialSame`),
each name can be followed by itself. That is decided by running both. -/

namespace Ku.Event.Revised
open Ku.Base Ku.Judge
set_option autoImplicit true

/-- The judge computes every Part before installing any destination.
The machine installs each result immediately; later proofs must bridge
this precise scheduling difference. -/
def openPartsJ (asked : Option (Place × List Nat × List Loc))
    (names : List (Nat × Part)) : J (Bool × List (Nat × Judge.Got)) :=
  forIn names (false,[]) fun x acc => do
    upd fun f => { f with asked := asked }
    match x.2 with
    | .take _ true => do
      let g ← part x.2 true
      pure (.yield (true, acc.2 ++ [(x.1,g)]))
    | _ => do
      let g ← part x.2 true
      pure (.yield (acc.1, acc.2 ++ [(x.1,g)]))

def openBindJ (c : Cx) (r : Found) (marks : List Nat)
    (all : List (Nat × Judge.Got)) : J Unit :=
    let holds := all.filter fun (x, _) => marky c.D (c.f.types.getD x .void)
    -- Each name that has marks in it may have any of them.
    forIn all PUnit.unit fun x _ => do
      if holds.any (·.1 == x.1) then
        upd fun f => { f with marks := (f.marks.filter fun (m : MF) => marks.contains m.var).map (fun m => { m with var := 1000005 }) ++ f.marks }
        -- An enum of which no mark is known has none: nobody gets here.
        if marks.isEmpty && (match r.ty with | .enum .. => true | _ => false) then upd fun f => { f with marks := ⟨1000005, [], [], [], []⟩ :: f.marks }
        gets x.1 { x.2 with marks := [1000005] }
        pure (.yield PUnit.unit)
      else do
        gets x.1 { x.2 with marks := [] }
        pure (.yield PUnit.unit)

def openFinishJ (c : Cx) (r : Found) (v : Option Nat)
    (asked : Option (Place × List Nat × List Loc)) (names : List (Nat × Part))
    (took apart : Bool) (gone : List (Nat × Bool)) : J Unit := do
    if took || apart then
      if let some x := v then
        -- What has an owner of its own and got no name.
        let mvs := names.filterMap fun (_, q) => match q with | .take q true => (q.way.getLast?).map (fun | .in_ t n _ => .in_ t n none | s => s) | _ => none
        let fields : List (Step × Ty) := match r.ty with
          | .struct i a => (c.D.fields i a).mapIdx fun n t => (.part n, t)
          | .enum i a => match asked with | some (_, [t], _) => ((c.D.variants i a).getD t []).mapIdx fun n u => (.in_ t n none, u) | _ => []
          | _ => []
        for (s, t) in fields do if c.D.own t && !mvs.contains s then err "R2 a part with an owner gets no name"
        moveOut x
        upd fun f => { f with marks := f.marks.filter (·.var != x) }
      else if ← isOwned r.ty then err "R2 a part is taken out of what is somewhere else"
    modify fun w => {w with gone := gone}
    gone.forM fun (x,m) => Ku.Judge.clean x m
    modify fun w => {w with held := []}

def openFullJ (p : Place) (names : List (Nat × Part)) (apart : Bool) (gone : List (Nat × Bool)) : J Unit := do
    let c ← read
    let r ← there p
    -- A variable outside of a closure stays as it is, if it has no owner in it.
    let owned ← isOwned r.ty
    let v := match p.root, p.way with | .var x, [] => if c.f.mine.getD x true || owned then some x else none | _, _ => none
    let ms : List MF := (← get).f.marks
    let marks : List Nat := match v with | some x => ms.filterMap fun (m : MF) => if m.var == x then some x else none | none => []
    let asked := (← get).f.asked
    let got ← openPartsJ asked names
    let took := got.1
    let all := got.2
    openBindJ c r marks all
    openFinishJ c r v asked names took apart gone

def openBindOneJ (c : Cx) (r : Found) (marks : List Nat) (x : Nat × Judge.Got) : J Unit := do
  if marky c.D (c.f.types.getD x.1 .void) then
    upd fun f => { f with marks := (f.marks.filter fun (m : MF) => marks.contains m.var).map (fun m => { m with var := 1000005 }) ++ f.marks }
    if marks.isEmpty && (match r.ty with | .enum .. => true | _ => false) then
      upd fun f => { f with marks := ⟨1000005, [], [], [], []⟩ :: f.marks }
    gets x.1 { x.2 with marks := [1000005] }
  else gets x.1 { x.2 with marks := [] }

def tookPart (p : Part) : Bool := match p with | .take _ true => true | _ => false

/-- What is asked before any part: what is looked into, the variable that it is, and its marks. -/
def openHeadJ (p : Place) : J (Found × Option Nat × List Nat × Option (Place × List Nat × List Loc)) := do
  let c ← read
  let r ← there p
  let owned ← isOwned r.ty
  let v := match p.root, p.way with | .var x, [] => if c.f.mine.getD x true || owned then some x else none | _, _ => none
  let ms : List MF := (← get).f.marks
  let marks : List Nat := match v with | some x => ms.filterMap fun (m : MF) => if m.var == x then some x else none | none => []
  return (r,v,marks,(← get).f.asked)

/-- What is left is given up, where a part was taken out or all is taken apart. -/
def openRestJ (c : Cx) (r : Found) (v : Option Nat)
    (asked : Option (Place × List Nat × List Loc)) (names : List (Nat × Part)) (took apart : Bool) : J Unit := do
    if took || apart then
      if let some x := v then
        let mvs := names.filterMap fun (_, q) => match q with | .take q true => (q.way.getLast?).map (fun | .in_ t n _ => .in_ t n none | s => s) | _ => none
        let fields : List (Step × Ty) := match r.ty with
          | .struct i a => (c.D.fields i a).mapIdx fun n t => (.part n, t)
          | .enum i a => match asked with | some (_, [t], _) => ((c.D.variants i a).getD t []).mapIdx fun n u => (.in_ t n none, u) | _ => []
          | _ => []
        for (s, t) in fields do if c.D.own t && !mvs.contains s then err "R2 a part with an owner gets no name"
        moveOut x
        upd fun f => { f with marks := f.marks.filter (·.var != x) }
      else if ← isOwned r.ty then err "R2 a part is taken out of what is somewhere else"

/-- One name: its part is looked at, and it gets it. -/
def openStepJ (c : Cx) (r : Found) (marks : List Nat) (x : Nat × Part) : J Unit := do
  let g ← part x.2 true
  openBindOneJ c r marks (x.1,g)

/-- What is known of the marks of what is looked into is known of 1000005 as well: that will be the name. -/
def openMarksJ (c : Cx) (r : Found) (marks : List Nat) (x : Nat) : J Unit := do
  if marky c.D (c.f.types.getD x .void) then
    upd fun f => { f with marks := (f.marks.filter fun (m : MF) => marks.contains m.var).map (fun m => { m with var := 1000005 }) ++ f.marks }
    if marks.isEmpty && (match r.ty with | .enum .. => true | _ => false) then
      upd fun f => { f with marks := ⟨1000005, [], [], [], []⟩ :: f.marks }

/-- The judge's order, up to what is cleaned up. -/
def openMidJ (p : Place) (names : List (Nat × Part)) (apart : Bool) : J Unit := do
  let (r,v,marks,asked) ← openHeadJ p
  let (took,all) ← openPartsJ asked names
  openBindJ (← read) r marks all
  openRestJ (← read) r v asked names took apart

/-- The machine's order. -/
def openSerialJ (p : Place) (names : List (Nat × Part)) (apart : Bool) : J Unit := do
  let (r,v,marks,asked) ← openHeadJ p
  names.forM (openStepJ (← read) r marks)
  openRestJ (← read) r v asked names (names.any fun x => tookPart x.2) apart

/-- One name, to which a part goes that is taken out: here what is left is given up before the name gets it. In between, what is
looked into would have a value with a hole in it, of which no fact is true. -/
def openTakenJ (p : Place) (x : Nat) (q : Part) (apart : Bool) : J Unit := do
  let (r,v,marks,asked) ← openHeadJ p
  let g ← part q true
  openMarksJ (← read) r marks x
  openRestJ (← read) r v asked [(x,q)] true apart
  gets x { g with marks := if marky (← read).D ((← read).f.types.getD x .void) then [1000005] else [] }

end Ku.Event.Revised
