/-! # The small core of ku: types, values, programs

Integers and `bool`, structs, arrays and slices, references, functions, global variables. A struct is pairs of pairs, an array is its
first element and the rest: so a place is a way of `first` / `second` and every proof about places is about one list.

Every value that is on its way has a name: `f(a + 1, &b)` is three variables and a call. Variables are numbered from the outside in:
`decl t b` declares the variable whose number is how many there are already. -/
namespace KuCore

inductive Ty
  | int (signed : Bool) (bits : Nat)
  | bool
  /-- nothing: what a function without a result gives, and an array of no elements -/
  | unit
  | pair (a b : Ty)
  | arr (n : Nat) (t : Ty)
  /-- `&T`, and `&mut T` if `m` -/
  | ref (m : Bool) (t : Ty)
  /-- `[]T`, and `[]mut T` if `m` -/
  | slice (m : Bool) (t : Ty)
  deriving Repr, DecidableEq, Inhabited

/-- An object, and the way to the part of it: `false` the first of a pair or the first element, `true` the rest. -/
structure Addr where
  obj : Nat
  way : List Bool
  deriving Repr, DecidableEq, Inhabited

inductive Val
  | num (n : Int)
  | unit
  | pair (a b : Val)
  /-- `m`: made by `&mut`. Nothing that the machine does depends on it: it is a note for the proof -/
  | ref (m : Bool) (a : Addr)
  /-- `n` elements from this one on -/
  | slice (m : Bool) (a : Addr) (n : Nat)
  /-- the slice of nothing, which an array of slices starts with -/
  | nil
  /-- no value has been put here -/
  | junk
  deriving Repr, DecidableEq, Inhabited

inductive Op
  | add | sub | mul | div | mod | and | or | xor | shl | shr
  | eq | ne | lt | le | gt | ge
  deriving Repr, DecidableEq, Inhabited

/-- A place, by variables and global variables. -/
inductive Place
  | var (x : Nat)
  | glob (g : Nat)
  | fld (p : Place) (b : Bool)
  /-- element `x` (a variable) of an array of `n` -/
  | idx (p : Place) (n x : Nat)
  /-- what the reference in `p` leads to -/
  | deref (p : Place)
  /-- element `x` of the slice in `p` -/
  | at (p : Place) (x : Nat)
  deriving Repr, Inhabited

/-- What gives a value. -/
inductive Exp
  | lit (t : Ty) (n : Int)
  | unit
  /-- a number from outside: nobody knows which -/
  | ask (t : Ty)
  /-- what a variable without a first value starts with where that is allowed: numbers are not known, slices are empty -/
  | start (t : Ty)
  /-- of two numbers of this type; a comparison gives a `bool` -/
  | op (signed : Bool) (bits : Nat) (o : Op) (x y : Nat)
  | conv (t : Ty) (x : Nat)
  /-- copies, or moves what cannot be copied out of a variable -/
  | get (p : Place)
  /-- `replace(&mut p, x)`: what was there, and `x` is there now -/
  | swap (p : Place) (x : Nat)
  | lend (m : Bool) (p : Place)
  /-- a part of an array of `n`, from `lo` to `hi` -/
  | cutA (m : Bool) (p : Place) (n lo hi : Nat)
  /-- a part of the slice in `p` -/
  | cutS (m : Bool) (p : Place) (lo hi : Nat)
  | len (p : Place)
  | mk (x y : Nat)
  | call (f : Nat) (xs : List Nat)
  deriving Repr, Inhabited

inductive Stmt
  | skip
  | seq (a b : Stmt)
  /-- a new variable, without a value yet, for `b` -/
  | decl (t : Ty) (b : Stmt)
  | set (p : Place) (e : Exp)
  | ite (x : Nat) (a b : Stmt)
  | loop (b : Stmt)
  | brk
  | cont
  | ret (x : Nat)
  /-- `panic` -/
  | stop
  deriving Repr, Inhabited

structure Fn where
  params : List Ty
  ret : Ty
  /-- `from`: the parameters that the result may look at -/
  src : List Nat
  body : Stmt
  deriving Repr, Inhabited

structure Glob where
  ty : Ty
  mutable : Bool
  init : Val
  deriving Repr, Inhabited

structure Prog where
  globs : List Glob
  fns : List Fn
  main : Nat
  deriving Repr, Inhabited

/-! ## Numbers -/

def half (signed : Bool) (bits : Nat) : Int := if signed then 2 ^ (bits - 1) else 0

/-- The low `bits` bits of it. -/
def wrap (signed : Bool) (bits : Nat) (n : Int) : Int := (n + half signed bits) % 2 ^ bits - half signed bits

/-- It is a number of the type. -/
def InRange (signed : Bool) (bits : Nat) (n : Int) : Prop := - half signed bits ≤ n ∧ n < 2 ^ bits - half signed bits

instance : Decidable (InRange s b n) := inferInstanceAs (Decidable (_ ∧ _))

def Op.isCmp : Op → Bool
  | .eq | .ne | .lt | .le | .gt | .ge => true
  | _ => false

/-- LANGUAGE.md 25, before the result is cut to its type. -/
def Op.raw (bits : Nat) (o : Op) (x y : Int) : Int :=
  let bitwise (f : Nat → Nat → Nat) : Int := f (x % 2 ^ bits).toNat (y % 2 ^ bits).toNat
  let b2i (b : Bool) : Int := if b then 1 else 0
  match o with
  | .add => x + y
  | .sub => x - y
  | .mul => x * y
  | .div => if y = 0 then (if 0 ≤ x then -1 else 1) else x.tdiv y
  | .mod => if y = 0 then x else x.tmod y
  | .and => bitwise (· &&& ·)
  | .or => bitwise (· ||| ·)
  | .xor => bitwise (· ^^^ ·)
  | .shl => if (bits : Int) ≤ y then 0 else x * 2 ^ y.toNat
  | .shr => x / 2 ^ (min y.toNat bits)
  | .eq => b2i (x == y)
  | .ne => b2i (x != y)
  | .lt => b2i (x < y)
  | .le => b2i (x ≤ y)
  | .gt => b2i (x > y)
  | .ge => b2i (x ≥ y)

def Op.eval (signed : Bool) (bits : Nat) (o : Op) (x y : Int) : Int :=
  if o.isCmp then o.raw bits x y else wrap signed bits (o.raw bits x y)

/-- How many bits a length has. -/
def sizeBits : Nat := 16

/-! ## Values by ways -/

def Val.get : Val → List Bool → Option Val
  | v, [] => some v
  | .pair a _, false :: w => a.get w
  | .pair _ b, true :: w => b.get w
  | _, _ :: _ => none

def Val.set : Val → List Bool → Val → Option Val
  | _, [], x => some x
  | .pair a b, false :: w, x => (a.set w x).map (.pair · b)
  | .pair a b, true :: w, x => (b.set w x).map (.pair a ·)
  | _, _ :: _, _ => none

/-- Everything in it has a value. -/
def Val.full : Val → Bool
  | .junk => false
  | .pair a b => a.full && b.full
  | _ => true

/-- They have the same shape: one may stand where the other was. -/
def Val.like : Val → Val → Bool
  | .num _, .num _ | .num _, .junk | .junk, .num _ => true
  | .unit, .unit => true
  | .pair a b, .pair c d => a.like c && b.like d
  | .ref .., .ref .. | .ref .., .junk | .junk, .ref .. => true
  | .slice .., .slice .. | .slice .., .nil | .nil, .slice .. | .nil, .nil | .slice .., .junk | .nil, .junk | .junk, .slice .. | .junk, .nil => true
  | .junk, .junk => true
  | _, _ => false

/-- The way to element `i`. -/
def elem (i : Nat) : List Bool := List.replicate i true ++ [false]

def Addr.to (a : Addr) (w : List Bool) : Addr := ⟨a.obj, a.way ++ w⟩

/-- `n` times, one behind the other. -/
def rep (f : Nat → Val × Nat) : Nat → Nat → Val × Nat
  | 0, k => (.unit, k)
  | n + 1, k =>
    let (a, k) := f k
    let (b, k) := rep f n k
    (.pair a b, k)

/-- What a variable starts with; `inp` gives the numbers that nobody knows. -/
def startV (inp : Nat → Int) : Ty → Nat → Val × Nat
  | .int s b, k => (.num (wrap s b (inp k)), k + 1)
  | .bool, k => (.num 0, k)
  | .unit, k => (.unit, k)
  | .pair a b, k =>
    let (x, k) := startV inp a k
    let (y, k) := startV inp b k
    (.pair x y, k)
  | .arr n t, k => rep (startV inp t) n k
  | .ref .., k => (.junk, k)
  | .slice .., k => (.nil, k)

/-- A variable that has no value yet: it has its room. -/
def junkV : Ty → Val
  | .pair a b => .pair (junkV a) (junkV b)
  | .arr n t => (rep (fun k => (junkV t, k)) n 0).1
  | .unit => .unit
  | _ => .junk

end KuCore
