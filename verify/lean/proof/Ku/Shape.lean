import Ku.Keep
import Ku.ShapeJunk
/-! # Each event fits its types: a check that is run, and what it says

`Shape.ev` says nothing against an event if every place in it is there by the types, and what is put anywhere is of the type of that place. -/
namespace Ku.Shape
set_option autoImplicit true
open Ku.Base Ku.Judge Ku.Cover
/-- Where `b` is wanted, `a` will do. -/
def gives (a b : Ty) : Bool := same a b || match a, b with
  | .slice x _, .slice y false | .lent x _, .lent y false => same x y
  | _, _ => false
/-- Is this place there, of which type, does a slice lead there, and may one write there. -/
def index (S : World) (k : Nat) : Step → Bool | .elem (.var x _) => (S.ty k x).int | _ => true
def step (S : World) (k : Nat) : Ty × Bool × Bool → Step → Option (Ty × Bool × Bool)
  | (t, b, m), s => if index S k s then (stepTy S.D (t, b) s).map fun (u, c) => (u, c, mutOn t m s) else none
def way (S : World) (k : Nat) : Ty × Bool × Bool → List Step → Option (Ty × Bool × Bool)
  | q, [] => some q
  | q, s :: l => (step S k q s).bind (way S k · l)
def root (S : World) (k : Nat) : Root → Option Ty
  | .var x => some (S.ty k x)
  | .glob g => if g < S.globs then some (S.glob g) else none
def place (S : World) (k : Nat) (p : Place) : Option (Ty × Bool × Bool) := (root S k p.root).bind fun t => way S k (t, false, true) p.way
def num (S : World) (k : Nat) : NumE → Bool
  | .any | .lit _ => true
  | .at_ p => match place S k p with | some (t, false, _) => isNum t | _ => false
  | .len p => match place S k p with | some (.slice .., _) | some (.arr .., _) | some (.list .., _) => true | _ => false
  | .bin _ a b => num S k a && num S k b
  | .cut _ _ a => num S k a
def part (S : World) (k : Nat) (t : Ty) : Part → Bool
  | .num e => isNum t && num S k e
  | .take p _ => match place S k p with | some (u, false, _) => gives u t | _ => false
  | .lend p w as => match place S k p with
    | none => false
    | some (u, b, m) => (m || !w) && match as, b, u with
      | .one, false, _ => gives (.lent u w) t
      | .one, true, _ | .all, true, _ | .cut, true, _ => gives (.slice u w) t
      | .all, false, .arr _ u | .cut, false, .arr _ u | .all, false, .list _ u | .cut, false, .list _ u => gives (.slice u w) t
      | _, _, _ => false
  | .text _ => gives (.slice .u8 false) t
  | .new => !S.bare && match t with | .ref _ => true | _ => false
  | .fn j => !S.bare && (same t (.fn (S.params j) (S.ret j)) || same t (.clo (S.params j) (S.ret j)))
def parts (S : World) (k : Nat) : List Ty → List Part → Bool
  | [], [] => true
  | t :: r, p :: l => part S k t p && parts S k r l
  | _, _ => false
/-- What a struct, or this variant of an enum, is made of. -/
def fields (S : World) : Ty → Option (List Ty) | .struct i a => some (S.D.fields i a) | _ => none
def variant (S : World) (n : Nat) : Ty → Option (List Ty) | .enum i a => (S.D.variants i a)[n]? | _ => none
def element : Ty → Option (Nat × Ty) | .arr n u => some (n, u) | _ => none
def listed : Ty → Option (Nat × Ty) | .list n u => some (n, u) | _ => none
def make (S : World) (k : Nat) (t : Ty) (how : Make) (l : List Part) : Bool := match how with
  | .same => match l with | [p] => part S k t p | _ => false
  | .tup => match fields S t, element t with | some ts, _ => parts S k ts l | none, some (n, u) => l.length == n && l.all (part S k u) | none, none => false
  | .empty room slot => match listed t with
    | some (n, u) => room == n && l.all (part S k .u8) &&
        (if l.isEmpty then S.D.numbers Defs.deep u && slot == Mean.shape S.D u
         else !S.D.numbers Defs.deep u)
    | none => false
  | .alt n => match variant S n t with | some ts => parts S k ts l | none => false
  | .wrap n => match variant S n t, variant S (1 - n) t, l with | some [u], some [], [p] => part S k u p | _, _, _ => false
  | .own j => (sameL (S.params j) [t] && S.D.isOwn t) && match fields S t with | some ts => parts S k ts l | none => false
  | .mark .. => (!S.bare && (Mean.isMark S.D t).isSome) && match fields S t with | some ts => parts S k ts l | none => false
  | .clo j xs => (!S.bare && same t (.clo (S.params j) (S.ret j))) && (xs.all fun x => same (S.ty k x) (S.ty j x)) && l.all (part S k .u8)
  | .bare _ => false
/-- What a variable begins with. -/
def begins (S : World) (v : Val) (t : Ty) : Bool := value S.D true 60 v t
def givesL : List Ty → List Ty → Bool | [], [] => true | a :: p, b :: q => gives a b && givesL p q | _, _ => false
/-- What is wrong with it. -/
def ev (S : World) (k : Nat) : Do → Option String
  | .join | .either | .head | .out | .point => none
  | .begin_ x v => if begins S v (S.ty k x) then none else some "begin"
  | .def_ x how l => if make S k (S.ty k x) how l then none else some "def"
  | .put p x => match place S k p with | some (u, false, true) => if gives (S.ty k x) u then none else some "put: type" | _ => some "put: place"
  | .fill p x => match place S k p with | some (u, false, true) => if gives (S.ty k x) u then none else some "fill: type" | _ => some "fill: place"
  | .swap old p x => match place S k p with | some (u, false, true) => if gives (S.ty k x) u && gives u (S.ty k old) then none else some "swap: type" | _ => some "swap: place"
  | .look p _ | .aim p => if (place S k p).isSome then none else some "look"
  | .tag p => match place S k p with | some (.enum .., false, _) => none | _ => some "tag"
  | .check a n _ _ => if num S k a && num S k n then none else some "check"
  | .size x n => match S.ty k x with | .slice .. => if num S k n then none else some "size: number" | _ => some "size"
  | .change p n => match place S k p with | some (.list .., false, true) => if num S k n then none else some "change: number" | _ => some "change"
  | .open_ p names _ => if (place S k p).isSome && names.all (fun (x, q) => part S k (S.ty k x) q) then none else some "open"
  | .call r (.fn j) args => if givesL (args.map (S.ty k)) (S.params j) && gives (S.ret j) (S.ty k r) then none else some "call"
  | .call r (.val x) args => match S.ty k x with
    | .fn p q | .clo p q => if givesL (args.map (S.ty k)) p && gives q (S.ty k r) then none else some "call: value"
    | _ => some "call: no function"
  | .drop _ | .end_ _ | .turn _ | .fail _ => none
  | .ret (some x) => if gives (S.ty k x) (S.ret k) then none else some "ret"
  | .ret none => if isNum (S.ret k) then none else some "ret: nothing"
end Ku.Shape
