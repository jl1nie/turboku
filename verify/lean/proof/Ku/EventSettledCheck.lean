import Ku.ShapeJunk
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover

/-- I: the place's actual type, not the destination type, decides whether
Part.take moves its value. None is an ill-typed place, covered by Shape. -/
def takeModeCheck (c : Cx) : Part → Bool
  | .take p mv => match wayTy c.D (rootTy c p.root,false) p.way with
    | some (t,_) => mv == c.D.own t
    | none => true
  | _ => true

def untypedTake (c : Cx) : Part → Bool
  | .take p _ => (wayTy c.D (rootTy c p.root,false) p.way).isNone
  | _ => false

def untypedTakes (c : Cx) (e : Mean.Node) : Nat := match e.what with
  | .def_ _ _ ps => (ps.filter (untypedTake c)).length
  | .open_ _ ps _ => (ps.filter fun (_,p) => untypedTake c p).length
  | _ => 0

def numBool (t : Ty) : Bool := t.int || t == .bool

def settledPart : Part → Bool
  | .num _ => true
  | .take ⟨.var _,[]⟩ _ => true
  | _ => false

def settledDest (c : Cx) (x : Nat) (p : Part) : Bool :=
  !numBool (c.f.types.getD x .void) || settledPart p

def settledSwap (c : Cx) (x : Nat) (p : Place) : Bool :=
  !numBool (c.f.types.getD x .void) || match p with | ⟨.var _,[]⟩ => true | _ => false

def settledBegin (c : Cx) (x : Nat) (v : Val) : Bool :=
  !numBool (c.f.types.getD x .void) || (match v with | .junk => false | _ => true)

def emptyRoomCheck (c : Cx) (x : Nat) (slot : Shp) (ps : List Part) : Bool :=
  match c.f.types.getD x .void with
  | .list _ u => if ps.isEmpty then c.D.numbers Defs.deep u && slot == Mean.shape c.D u else !c.D.numbers Defs.deep u
  | _ => false

/-- I: storage that is materialized by the machine must not be clipped.
For an empty numeric list this is the same condition used by numerical_shape_fits.
For a begin aggregate also check its outer/nested list rooms. -/
def storageRoomCheck (c : Cx) (e : Mean.Node) : Bool :=
  match e.what with
  | .def_ x (.empty ..) _ =>
    match c.f.types.getD x .void with
    | .list _ u => !c.D.numbers Defs.deep u || !clipped c.D Defs.deep u
    | _ => true
  | .begin_ x (.tup _) | .begin_ x (.list ..) | .begin_ x (.alt ..) =>
    !clipped c.D Defs.deep (c.f.types.getD x .void)
  | _ => true

/-- Inspect the actual Mean event before any abstract fact is needed.
Swap/open/begin are separate diagnostics for preservation of Settled. -/
def settledEventBad (c : Cx) (e : Mean.Node) : List String :=
  (if storageRoomCheck c e then [] else ["empty-clipped-room"]) ++
  match e.what with
  | .def_ x how ps =>
    (if ps.all (takeModeCheck c) then [] else ["take-mv"]) ++
    (match how with
     | .same => if !numBool (c.f.types.getD x .void) || (match ps with | [p] => settledPart p | _ => false)
                then [] else ["settled-def"]
     | .empty .. => match Mean.machineWhat c.D c.f.types e.what with
         | .def_ _ (.empty _ slot) mps => if emptyRoomCheck c x slot mps then [] else ["empty-room"]
         | _ => ["empty-translation"]
     | _ => [])
  | .open_ _ ps _ =>
    (if ps.all fun (_,p) => takeModeCheck c p then [] else ["take-mv-open"]) ++
    (if ps.all fun (x,p) => settledDest c x p then [] else ["settled-open"])
  | .swap x p _ => if settledSwap c x p then [] else ["settled-swap"]
  | .begin_ x v => if settledBegin c x v then [] else ["settled-begin"]
  | _ => []
end Ku.Event.Revised
