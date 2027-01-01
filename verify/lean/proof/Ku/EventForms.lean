import Ku.EventShapeMakeExtended
import Ku.EventFactEq
import Ku.EventOpenSerial
/-! # Which forms of an event F has a theorem for

`formGaps c f i` names what of event `i`, reached with fact `f`, fits no site of `FContracts.lean`, or no lemma for a part of
it. Empty: there is one. It can be run on a program: what is counted with it is in `verify/found/f-forms-ja.md`. For I this is
the check that every event that is reached is covered. A way through a reference is no form of its own: after an arena was reset H owes
`Renewed` for it (`FindReady`). -/
namespace Ku.Event.Revised.Forms
open Ku.Base Ku.Judge

def bare (p : Place) : Bool := p.way.isEmpty && match p.root with | .var _ => true | .glob _ => false
def tyOf (c : Cx) (x : Nat) : Ty := c.f.types.getD x .void

/-- A part of a value that is made by `def_`. -/
def partGaps (extra ptr : Bool) : Part → List String
  | .num _ | .fn _ | .text _ => []
  | .new => ["def: a new node among others"]
  | .take p mv => if mv && !bare p then ["def: moved out of a place"] else []
  | .lend _ _ as => if ptr then (if extra then ["def: lent to a pointer, by the compiler"] else if as matches .one | .some_ then [] else ["def: lent to a pointer, another view"]) else []

/-- The types of the event, by the check that the sites ask for (`OrdinaryDefSite.shape`). -/
def shapeGaps (S : Cover.World) (k : Nat) (e : Do) : List String := match evShapeExtended S k e with | none => [] | some w => ["types: " ++ w]


/-- A name that `open_` gives to a part that stays where it is (`OpenPartRule`). -/
def nameHas : Nat × Part → Bool
  | (_, .num (.cut _ _ (.at_ q))) | (_, .take q false) | (_, .lend q _ .one) | (_, .lend q _ .all) => !q.way.isEmpty
  | _ => false

/-- Both orders come out at the same, and nothing is said against either (EventOpenSerial.lean). -/
def inTurn (c : Cx) (f : Fact) (p : Place) (names : List (Nat × Part)) (apart : Bool) : Bool :=
  let w : W := {f}
  let a := (openMidJ p names apart c w).2
  let b := match p, takesOf names with
    | ⟨.var y, []⟩, some l => if l.any (fun x => x.2.2.isOut) then openTakenW c y l apart w else (openSerialJ p names apart c w).2
    | _, _ => (openSerialJ p names apart c w).2
  a.errs.isEmpty && b.errs.isEmpty && a.f == b.f

/-- No part is taken out of where a later one lies. -/
def partedB : List Take → Bool
  | [] => true
  | x :: l => (!x.2.2.isOut || l.all fun z => partWays (selsOf x.2.1.way) (selsOf z.2.1.way)) && partedB l

def openGaps (c : Cx) (f : Fact) (p : Place) (names : List (Nat × Part)) (apart : Bool) : List String :=
  let owner := match p with | ⟨.var y, []⟩ => c.D.own (tyOf c y) | _ => false
  if !inTurn c f p names apart then ["open: another order, another fact"]
  else if apart && !owner then ["open: taken apart, and it has no owner"]
  else if names.any fun x => tookPart x.2 then match p, takesOf names with
    | ⟨.var y, []⟩, some l =>
      if owner && l.all (fun x => x.1 != y && x.2.1.root == p.root && !x.2.1.way.isEmpty && x.2.1.way.all fixedStep && (x.2.2 != .copy || !c.D.own (tyOf c x.1))) &&
        partedB l then [] else ["open: taken out of a place"]
    | _, _ => ["open: taken out, and another form of name"]
  else if names.all nameHas then [] else ["open: another part"]

def formGaps (c : Cx) (f : Fact) (i : Nat) : List String :=
  let e := c.f.evs.getD i default
  match e.what with
  | .def_ x how ps =>
    let ptr := match tyOf c x with | .ptr _ => true | _ => false
    match how, ps with
    | .same, [.new] => []
    | .mark .., _ | .clo .., _ => []
    | _, _ => (ps.flatMap (partGaps e.extra ptr)).eraseDups
  | .put p x => if bare p && arenaTy c.D (tyOf c x) then ["put: an arena into a variable"] else []
  | .swap _ p x => if arenaTy c.D (tyOf c x) then ["swap: an arena"] else []
  | .open_ p names apart => openGaps c f p names apart
  | _ => []

/-- The name of the event, with the form that it has where there are several. -/
def formName (c : Cx) (i : Nat) : String := match (c.f.evs.getD i default).what with
  | .join => "join" | .either => "either" | .head => "head" | .out => "out" | .point => "point" | .begin_ .. => "begin" | .def_ .. => "def"
  | .put .. => "put" | .swap .. => "swap" | .fill .. => "fill" | .look .. => "look" | .aim .. => "aim" | .tag .. => "tag" | .check .. => "check"
  | .size .. => "size" | .change .. => "change" | .open_ .. => "open" | .call .. => "call" | .drop .. => "drop" | .end_ .. => "end"
  | .turn .. => "turn" | .fail .. => "fail" | .ret .. => "ret"

end Ku.Event.Revised.Forms
