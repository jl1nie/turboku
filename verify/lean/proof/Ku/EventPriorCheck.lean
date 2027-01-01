import Ku.Judge
namespace Ku.Event.Revised
open Ku.Base Ku.Judge

/-- I's executable prior-loan check at one concrete judge prefix. -/
def priorOff (x : Nat) (gs : List Judge.Got) : Bool :=
  gs.all (fun G => G.v.loans.all (fun l => l.loc != .var x))

def wholeMove : Part → Option Nat
  | .take ⟨.var x, []⟩ true => some x
  | _ => none

/-- Same exact per-part operation as the non-closure def in Judge.does. -/
def priorDefPartJ (extra ptr : Bool) (p : Part) : J Judge.Got := match p with
  | .lend q wr as => if extra then lend q wr false .other else lend q wr false as ptr
  | _ => part p

def priorDefBad (c : Cx) (extra ptr : Bool) : List Part → W → List Judge.Got → Nat → List (Nat × Nat)
  | [], _, _, _ => []
  | p::ps, w, gs, i =>
    let bad := match wholeMove p with | some x => if priorOff x gs then [] else [(i,x)] | none => []
    let r := priorDefPartJ extra ptr p c w
    bad ++ priorDefBad c extra ptr ps r.2 (gs ++ [r.1]) (i+1)

def defPriorCheck (c : Cx) (extra ptr : Bool) (ps : List Part) (w : W) : Bool :=
  (priorDefBad c extra ptr ps w [] 0).isEmpty

/-- Calls execute hand in order; a move of the owning argument is what
requires Off of the actual earlier returned Got list. -/
def priorCallBad (c : Cx) : List Nat → W → List Judge.Got → Nat → List (Nat × Nat)
  | [], _, _, _ => []
  | x::xs, w, gs, i =>
    let own := c.D.own (c.f.types.getD x .void)
    let bad := if own && !priorOff x gs then [(i,x)] else []
    let r := hand x c w
    bad ++ priorCallBad c xs r.2 (gs ++ [r.1]) (i+1)

/-- open's initial there and resetting asked before each part match
Judge.does. Only whole-variable take causes an immediate moveOut here;
final apart/moveOut is a separate event suffix after all gets. -/
def priorOpenBad (c : Cx) (asked : Option (Place × List Nat × List Loc)) :
    List (Nat × Part) → W → List Judge.Got → Nat → List (Nat × Nat)
  | [], _, _, _ => []
  | (_,p)::ps, w, gs, i =>
    let w := { w with f := { w.f with asked } }
    let bad := match wholeMove p with | some x => if priorOff x gs then [] else [(i,x)] | none => []
    let r := part p true c w
    bad ++ priorOpenBad c asked ps r.2 (gs ++ [r.1]) (i+1)

def eventPriorBad (c : Cx) (i : Nat) (w : W) : List (String × Nat × Nat) :=
  let e := c.f.evs.getD i default
  let w := { w with gone := [], ends := false, now := i }
  match e.what with
  | .def_ x how ps => match how with
    | .clo .. => []
    | _ => let ptr := match c.f.types.getD x .void with | .ptr _ => true | _ => false
           (priorDefBad c e.extra ptr ps w [] 0).map fun (a,b) => ("def",a,b)
  | .call _ _ xs => (priorCallBad c xs w [] 0).map fun (a,b) => ("call",a,b)
  | .open_ p ps _ =>
    let s := (there p false c w).2
    (priorOpenBad c s.f.asked ps s [] 0).map fun (a,b) => ("open",a,b)
  | _ => []

def callPriorCheck (c : Cx) (xs : List Nat) (w : W) : Bool :=
  (priorCallBad c xs w [] 0).isEmpty

def openPriorCheck (c : Cx) (p : Place) (ps : List (Nat × Part)) (w : W) : Bool :=
  let s := (there p false c w).2
  (priorOpenBad c s.f.asked ps s [] 0).isEmpty

end Ku.Event.Revised
