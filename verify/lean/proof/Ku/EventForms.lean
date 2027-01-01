import Ku.EventFactEq
import Ku.EventOpenSerial
/-! # Which forms of an event F has a theorem for

`formGaps c f i` names what of event `i`, reached with fact `f`, fits no site of `FContracts.lean`, or no lemma for a part of
it. Empty: there is one. It can be run on a program: what is counted with it is in `verify/found/f-forms-ja.md`. For I this is
the check that every event that is reached is covered. -/
namespace Ku.Event.Revised.Forms
open Ku.Base Ku.Judge

def goesTo (p : Place) : Bool := p.way.contains .to
/-- A way through a reference after an arena was reset (`FindReady`). -/
def late (f : Fact) (p : Place) : List String := if goesTo p && f.old then ["a way through a reference after a reset"] else []
def lateN (f : Fact) : NumE → List String
  | .any | .lit _ => []
  | .at_ p | .len p => late f p
  | .bin _ a b => lateN f a ++ lateN f b
  | .cut _ _ a => lateN f a
def bare (p : Place) : Bool := p.way.isEmpty && match p.root with | .var _ => true | .glob _ => false
def tyOf (c : Cx) (x : Nat) : Ty := c.f.types.getD x .void

/-- A part of a value that is made by `def_`. -/
def partGaps (f : Fact) (extra ptr : Bool) : Part → List String
  | .num e => lateN f e
  | .fn _ | .text _ => []
  | .new => ["def: a new node among others"]
  | .take p mv => late f p ++ if mv && !bare p then ["def: moved out of a place"] else []
  | .lend p _ _ => late f p ++ if ptr && !extra then ["def: lent to a pointer"] else []

def fixed : Step → Bool | .part _ | .in_ .. => true | _ => false

/-- A name that `open_` gives to a part that stays where it is (`OpenPartRule`). -/
def nameHas : Nat × Part → Bool
  | (_, .num (.cut _ _ (.at_ q))) | (_, .take q false) | (_, .lend q _ .one) | (_, .lend q _ .all) => !q.way.isEmpty
  | _ => false

/-- Both orders come out at the same, and nothing is said against either (EventOpenSerial.lean). -/
def inTurn (c : Cx) (f : Fact) (p : Place) (names : List (Nat × Part)) (apart : Bool) : Bool :=
  let w : W := {f}
  let a := (openMidJ p names apart c w).2
  let b := match names with
    | [(x, .take q true)] => (openTakenJ p x (.take q true) apart c w).2
    | _ => (openSerialJ p names apart c w).2
  a.errs.isEmpty && b.errs.isEmpty && a.f == b.f

def openGaps (c : Cx) (f : Fact) (p : Place) (names : List (Nat × Part)) (apart : Bool) : List String :=
  let owner := match p with | ⟨.var y, []⟩ => c.D.own (tyOf c y) | _ => false
  if !inTurn c f p names apart then ["open: another order, another fact"]
  else if names.any fun x => tookPart x.2 then match names with
    | [(_, .take q true)] => if owner && q.root == p.root && !q.way.isEmpty && q.way.all fixed then [] else ["open: taken out of a place"]
    | _ => ["open: taken out, and another name"]
  else if apart && !owner then ["open: taken apart, and it has no owner"]
  else if names.all nameHas then [] else ["open: another part"]

def formGaps (c : Cx) (f : Fact) (i : Nat) : List String :=
  let e := c.f.evs.getD i default
  match e.what with
  | .def_ x how ps =>
    let ptr := match tyOf c x with | .ptr _ => true | _ => false
    match how, ps with
    | .same, [.new] => []
    | .mark .., _ | .clo .., _ => []
    | _, _ => (ps.flatMap (partGaps f e.extra ptr)).eraseDups
  | .put p x =>
    late f p ++ if bare p then if arenaTy c.D (tyOf c x) then ["put: an arena into a variable"] else []
    else match p.way.getLast? with
      | some (.elem (.var _ true)) | some (.elem (.lit _ true)) => ["put: an element, its check left out"]
      | some (.elem .near) => ["put: another element than this (near)"]
      | _ => []
  | .swap _ p x => late f p ++ if arenaTy c.D (tyOf c x) then ["swap: an arena"] else []
  | .fill p _ => late f p
  | .look p _ | .aim p | .tag p => late f p
  | .change p n => late f p ++ lateN f n
  | .check a n .. => lateN f a ++ lateN f n
  | .size _ n => lateN f n
  | .open_ p names apart => late f p ++ openGaps c f p names apart
  | _ => []

/-- The name of the event, with the form that it has where there are several. -/
def formName (c : Cx) (i : Nat) : String := match (c.f.evs.getD i default).what with
  | .join => "join" | .either => "either" | .head => "head" | .out => "out" | .point => "point" | .begin_ .. => "begin" | .def_ .. => "def"
  | .put .. => "put" | .swap .. => "swap" | .fill .. => "fill" | .look .. => "look" | .aim .. => "aim" | .tag .. => "tag" | .check .. => "check"
  | .size .. => "size" | .change .. => "change" | .open_ .. => "open" | .call .. => "call" | .drop .. => "drop" | .end_ .. => "end"
  | .turn .. => "turn" | .fail .. => "fail" | .ret .. => "ret"

end Ku.Event.Revised.Forms
