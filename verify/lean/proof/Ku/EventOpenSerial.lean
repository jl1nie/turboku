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
    forIn (openNamed (holds.map (·.1)) marks all) PUnit.unit fun x _ => do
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
    openFinishJ c r v asked names took (apart && owned) gone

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

/-- The names that will have marks in them. -/
def openHolds (c : Cx) (names : List Nat) : List Nat := names.filter fun x => marky c.D (c.f.types.getD x .void)
/-- One part as `openNamed` leaves it: a mark in it may be called by any of these names. -/
def openName (holds marks : List Nat) (g : Judge.Got) : Judge.Got :=
  if holds.isEmpty then g else holds.foldl (fun g h => g.named marks h) (g.named marks 1000005)

/-- One name: its part is looked at, and it gets it. -/
def openStepJ (c : Cx) (r : Found) (holds marks : List Nat) (x : Nat × Part) : J Unit := do
  let g ← part x.2 true
  openBindOneJ c r marks (x.1,openName holds marks g)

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
  openRestJ (← read) r v asked names took (apart && (← read).D.own r.ty)

/-- The machine's order. -/
def openSerialJ (p : Place) (names : List (Nat × Part)) (apart : Bool) : J Unit := do
  let (r,v,marks,asked) ← openHeadJ p
  names.forM (openStepJ (← read) r (openHolds (← read) (names.map (·.1))) marks)
  openRestJ (← read) r v asked names (names.any fun x => tookPart x.2) (apart && (← read).D.own r.ty)

def addMarks (l : List MF) (w : W) : W := {w with f := {w.f with marks := l ++ w.f.marks}}

/-- `openMarksJ`, as what it does to the state. -/
def openMarksW (c : Cx) (r : Found) (marks : List Nat) (x : Nat) (w : W) : W :=
  if marky c.D (c.f.types.getD x .void) then
    let w := addMarks ((w.f.marks.filter fun (m : MF) => marks.contains m.var).map (fun m => { m with var := 1000005 })) w
    if marks.isEmpty && (match r.ty with | .enum .. => true | _ => false) then addMarks [⟨1000005, [], [], [], []⟩] w else w
  else w

def openGot (c : Cx) (x : Nat) (G : Judge.Got) : Judge.Got :=
  {G with marks := if marky c.D (c.f.types.getD x .void) then [1000005] else []}

/-! ## Where parts are taken out

Here all parts are looked at, then what is left is given up, and then the names get theirs. In between, what is looked into would have a
value with a hole in it, of which no fact is true. -/

/-- How a name gets its part: it is taken out of there, copied, or a number that is read there. -/
inductive How | out | copy | num (lo hi : Int) deriving DecidableEq
def How.part (q : Place) : How → Part | .out => .take q true | .copy => .take q false | .num lo hi => .num (.cut lo hi (.at_ q))
def How.isOut : How → Bool | .out => true | _ => false
/-- A name, and the place of its part. -/
abbrev Take := Nat × Place × How
def takes (l : List Take) : List (Nat × Part) := l.map fun x => (x.1,x.2.2.part x.2.1)
def takesOf : List (Nat × Part) → Option (List Take)
  | [] => some []
  | (x,.take q mv)::l => (takesOf l).map ((x,q,if mv then .out else .copy) :: ·)
  | (x,.num (.cut lo hi (.at_ q)))::l => (takesOf l).map ((x,q,.num lo hi) :: ·)
  | _ => none

/-- Steps into a value that ask nothing. -/
def fixedStep : Step → Bool | .part _ | .in_ .. => true | _ => false
def selsOf (l : List Step) : List Sel := l.filterMap fun | .part n => some (.part n) | .in_ t n raw => some (.in_ t n raw) | _ => none

/-- Two ways into a value that part before either ends. -/
def partWays : List Sel → List Sel → Bool
  | s :: r, t :: u => if s = t then partWays r u else match s,t with
    | .part n,.part m => n != m
    | .in_ a n _,.in_ b m _ => a == b && n != m
    | _,_ => false
  | _,_ => false

def takenPartsW (c : Cx) : List Take → W → List (Nat × Judge.Got) × W
  | [],w => ([],w)
  | (x,q,h)::l,w => ((x,(part (h.part q) true c w).1) :: (takenPartsW c l (part (h.part q) true c w).2).1,
      (takenPartsW c l (part (h.part q) true c w).2).2)
def takenMarksW (c : Cx) (r : Found) (marks : List Nat) : List Take → W → W
  | [],w => w
  | x::l,w => takenMarksW c r marks l (openMarksW c r marks x.1 w)
def takenGetsW (c : Cx) : List (Nat × Judge.Got) → W → W
  | [],w => w
  | (x,G)::l,w => takenGetsW c l (gets x (openGot c x G) c w).2

/-- After all parts were looked at; after what is left was given up; after the names got theirs. -/
def openTakenPartW (c : Cx) (y : Nat) (l : List Take) (w : W) : W :=
  takenMarksW c (openHeadJ ⟨.var y,[]⟩ c w).1.1 (openHeadJ ⟨.var y,[]⟩ c w).1.2.2.1 l (takenPartsW c l (openHeadJ ⟨.var y,[]⟩ c w).2).2
def openTakenLeftW (c : Cx) (y : Nat) (l : List Take) (apart : Bool) (w : W) : W :=
  (openRestJ c (openHeadJ ⟨.var y,[]⟩ c w).1.1 (some y) (openHeadJ ⟨.var y,[]⟩ c w).1.2.2.2 (takes l) (l.any fun x => x.2.2.isOut)
    (apart && c.D.own (openHeadJ ⟨.var y,[]⟩ c w).1.1.ty) c
    (openTakenPartW c y l w)).2
/-- What the names get. -/
def openTakenGots (c : Cx) (y : Nat) (l : List Take) (w : W) : List (Nat × Judge.Got) :=
  (takenPartsW c l (openHeadJ ⟨.var y,[]⟩ c w).2).1.map fun x =>
    (x.1,openName (openHolds c (l.map (·.1))) (openHeadJ ⟨.var y,[]⟩ c w).1.2.2.1 x.2)
def openTakenW (c : Cx) (y : Nat) (l : List Take) (apart : Bool) (w : W) : W :=
  takenGetsW c (openTakenGots c y l w) (openTakenLeftW c y l apart w)

end Ku.Event.Revised
