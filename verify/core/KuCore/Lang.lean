/-! # The small core of ku: types, values, programs

Integers and `bool`, structs, enums, arrays, lists and slices, references, functions, global variables, nodes, types with an owner, and closures. A struct is pairs of pairs, an array is
its first element and the rest, an enum its first variant or one of the rest: so a place is a way of `first` / `second` and every proof
about places is about one list.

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
  /-- `[..n]T`: a list, up to `n` elements -/
  | list (n : Nat) (t : Ty)
  /-- an enum: what the first variant holds, or a variant of `b`. Behind the last one is `unit` -/
  | alt (a b : Ty)
  /-- `&T`, and `&mut T` if `m` -/
  | ref (m : Bool) (t : Ty)
  /-- `[]T`, and `[]mut T` if `m` -/
  | slice (m : Bool) (t : Ty)
  /-- `Shared<T>`, where `T` is the node type number `n` of the program: types can lead back to themselves this way -/
  | node (n : Nat)
  /-- a node as it lies there: variant `j` of node type `n`, with this in it. Only the place of a node has it, never a variable -/
  | slot (n j : Nat) (t : Ty)
  /-- `own struct` number `n`, with this in it: each value has one owner, who passes it on or takes it apart -/
  | own (n : Nat) (t : Ty)
  /-- what can be called, with signature number `n` of the program. `&fn(..)` if `k`: a closure, in which there may be references. `fn(..)`
  if not: there are none in it -/
  | fn (k : Bool) (n : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- An object, and the way to the part of it: `false` the first of a pair, the first element or what the first variant
holds, `true` the rest. -/
structure Addr where
  obj : Nat
  way : List Bool
  deriving Repr, DecidableEq, Inhabited

inductive Val
  | num (n : Int)
  | unit
  | pair (a b : Val)
  /-- an enum that holds `a`, or a variant of `b` if `c`. The types say how the room is used: who still looks at another variant finds
  numbers there, or breaks something -/
  | tag (a b : Ty) (c : Bool) (v : Val)
  /-- `m`: made by `&mut`. Nothing that the machine does depends on it: it is a note for the proof -/
  | ref (m : Bool) (a : Addr)
  /-- `n` elements from this one on -/
  | slice (m : Bool) (a : Addr) (n : Nat)
  /-- the slice of nothing, which an array of slices starts with -/
  | nil
  /-- a list ends here, with room for `n` more; `c`: it has a value, which may be no elements -/
  | gap (n : Nat) (t : Ty) (c : Bool)
  /-- a `Shared`: it leads to this object -/
  | node (o : Nat)
  /-- what a node begins with: which variant of which type it is -/
  | kind (n j : Nat)
  /-- what a value of an `own struct` begins with: while it is there, somebody has to clean it up -/
  | mark (n : Nat)
  /-- function `f` of the program, and what it is given first each time: the parts of `v`, which is of type `t` -/
  | fn (f : Nat) (t : Ty) (v : Val)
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
  /-- element `x` of the list in `p`, as many as are there now -/
  | ent (p : Place) (x : Nat)
  /-- what the reference in `p` leads to -/
  | deref (p : Place)
  /-- element `x` of the slice in `p` -/
  | at (p : Place) (x : Nat)
  /-- of the node that the `Shared` in `p` leads to: the fields that all its variants have -/
  | com (p : Place)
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
  /-- a part of the list in `p` -/
  | cutL (m : Bool) (p : Place) (lo hi : Nat)
  /-- of a slice -/
  | len (p : Place)
  /-- of a list: how many elements are there -/
  | count (p : Place)
  /-- `x` is the last element now; gives whether there was room -/
  | push (p : Place) (x : Nat)
  /-- takes the last element out; stops if there is none -/
  | last (p : Place)
  | mk (x y : Nat)
  /-- variant `j` of the enum `t`, which holds `x` -/
  | inj (t : Ty) (j x : Nat)
  | call (f : Nat) (xs : List Nat)
  /-- a node: variant `j` of node type `n`, which holds `x` -/
  | new (n j x : Nat)
  /-- do two `Shared` lead to the same node? -/
  | same (x y : Nat)
  /-- whether this variant is there -/
  | is (p : Place) (j : Nat)
  /-- a value of `own struct` number `n`, which holds `x` -/
  | own (n x : Nat)
  /-- takes it apart, which is how it ends: gives what it held -/
  | apart (n x : Nat)
  /-- function `f`, which gets the parts of what is in `x` first each time: `t` is the type of that -/
  | fn (k : Bool) (n f : Nat) (t : Ty) (x : Nat)
  /-- calls what is in variable `x` -/
  | via (x : Nat) (xs : List Nat)
  deriving Repr, Inhabited

inductive Stmt
  | skip
  | seq (a b : Stmt)
  /-- a new variable, without a value yet, for `b` -/
  | decl (t : Ty) (b : Stmt)
  | set (p : Place) (e : Exp)
  | ite (x : Nat) (a b : Stmt)
  /-- is the enum in `p` variant `j`? Then a new variable has what it holds for `a`: the value, or `&` or `&mut` to where it is -/
  | case (p : Place) (j : Nat) (how : Option Bool) (a b : Stmt)
  /-- the same for the node that the `Shared` in `p` leads to, and the fields of its variant `j` -/
  | look (p : Place) (j : Nat) (how : Option Bool) (a b : Stmt)
  /-- the pair in variable `x` is taken apart: two new variables have its parts for `b` -/
  | split (x : Nat) (b : Stmt)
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

/-- A type made of nodes: the fields that all of them have, and those of each variant. A struct has one variant, without any. -/
structure Node where
  common : Ty
  variants : List Ty
  deriving Repr, Inhabited

/-- What is known of a function that is called by a value: what it is given each time, what it gives back, and where that may look:
`0` is what it has from the one who made it, `i + 1` is parameter `i`. -/
structure Sig where
  params : List Ty
  ret : Ty
  src : List Nat
  deriving Repr, Inhabited

structure Prog where
  globs : List Glob
  fns : List Fn
  main : Nat
  nodes : List Node
  sigs : List Sig := []
  deriving Repr, Inhabited

/-- The parts of a pair of pairs that ends with `unit`. -/
def Ty.parts : Ty → List Ty
  | .pair a b => a :: b.parts
  | _ => []
def Val.parts : Val → List Val
  | .pair a b => a :: b.parts
  | _ => []

/-- Function `f`, given the parts of something of type `t` first, is one of signature `n`. -/
def Prog.fits (P : Prog) (f : Nat) (t : Ty) (n : Nat) : Bool :=
  match P.fns[f]?, P.sigs[n]? with
  | some F, some S => F.params = t.parts ++ S.params ∧ F.ret = S.ret ∧ F.src.all fun p => S.src.contains (if p < t.parts.length then 0 else p - t.parts.length + 1)
  | _, _ => false

/-- What lies in a node of variant `j` of node type `n`. -/
def Prog.content (P : Prog) (n j : Nat) : Option Ty := do
  let N ← P.nodes[n]?
  let t ← N.variants[j]?
  some (.pair N.common t)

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

/-! ## Types by ways -/

def Ty.sub : Ty → List Bool → Option Ty
  | t, [] => some t
  | .pair a _, false :: w => a.sub w
  | .pair _ b, true :: w => b.sub w
  | .arr (_ + 1) t, false :: w => t.sub w
  | .arr (n + 1) t, true :: w => (Ty.arr n t).sub w
  | .list (_ + 1) t, false :: w => t.sub w
  | .list (n + 1) t, true :: w => (Ty.list n t).sub w
  | .alt a _, false :: w => a.sub w
  | .alt _ b, true :: w => b.sub w
  | .slot _ _ t, true :: w | .own _ t, true :: w => t.sub w
  | _, _ :: _ => none

/-- What variant `j` holds. -/
def Ty.variant : Ty → Nat → Option Ty
  | .alt a _, 0 => some a
  | .alt _ b, j + 1 => b.variant j
  | _, _ => none

/-- It is the type of the place of a node. -/
def Ty.isSlot : Ty → Bool
  | .slot .. => true
  | _ => false

/-- There may be a value in it that somebody has to clean up. -/
def Ty.owns : Ty → Bool
  | .own .. => true
  | .pair a b | .alt a b => a.owns || b.owns
  | .arr _ t | .list _ t | .slot _ _ t => t.owns
  | _ => false

/-- Nothing but integers: whatever bits lie there, they are a value of it. A `bool` is none, and another enum is none. Nor is what has
an owner, even if it holds only integers: whoever wrote it counts on them. -/
def Ty.nums : Ty → Bool
  | .int .. | .unit => true
  | .pair a b => a.nums && b.nums
  | .arr _ t => t.nums
  | _ => false

/-- An enum with nothing but integers in all its variants. -/
def Ty.loose : Ty → Bool
  | .alt a b => a.nums && b.loose
  | .unit => true
  | _ => false

/-- On this way nothing can be put in between that matters: it goes into an enum or a list only where all is integers, and to integers. -/
def Ty.solid : Ty → List Bool → Bool
  | _, [] => true
  | .pair a _, false :: w => a.solid w
  | .pair _ b, true :: w => b.solid w
  | .arr (_ + 1) t, false :: w => t.solid w
  | .arr (n + 1) t, true :: w => (Ty.arr n t).solid w
  | .slot _ _ t, true :: w | .own _ t, true :: w => t.solid w
  | .alt a b, d :: w => (Ty.alt a b).loose && ((Ty.alt a b).sub (d :: w)).any Ty.nums
  | .list n t, d :: w => t.nums && ((Ty.list n t).sub (d :: w)).any Ty.nums
  | _, _ => false

/-! ## Values by ways -/

def Val.get : Val → List Bool → Option Val
  | v, [] => some v
  | .pair a _, false :: w => a.get w
  | .pair _ b, true :: w => b.get w
  | .tag _ _ c v, d :: w => if d = c then v.get w else none
  | _, _ :: _ => none

def Val.set : Val → List Bool → Val → Option Val
  | _, [], x => some x
  | .pair a b, false :: w, x => (a.set w x).map (.pair · b)
  | .pair a b, true :: w, x => (b.set w x).map (.pair a ·)
  | .tag a b c v, d :: w, x => if d = c then (v.set w x).map (.tag a b c ·) else none
  | _, _ :: _, _ => none

/-- Everything in it has a value. -/
def Val.full : Val → Bool
  | .junk => false
  | .pair a b => a.full && b.full
  | .tag _ _ _ v | .fn _ _ v => v.full
  | .gap _ _ c => c
  | _ => true

/-- Somebody has to clean up something in it. -/
def Val.owns : Val → Bool
  | .mark _ => true
  | .pair a b => a.owns || b.owns
  | .tag _ _ _ v | .fn _ _ v => v.owns
  | _ => false

/-- What is left where a value was that somebody else has now: its room. -/
def Val.hollow : Val → Val
  | .pair a b => .pair a.hollow b.hollow
  | .unit => .unit
  | .gap n t _ => .gap n t false
  | .kind n j => .kind n j
  | _ => .junk

/-- It has the shape of a value of this type. -/
def Val.shape : Val → Ty → Bool
  | .num _, .int .. | .junk, .int .. | .num _, .bool | .junk, .bool | .unit, .unit | .unit, .arr 0 _ => true
  | .pair a b, .pair s t => a.shape s && b.shape t
  | .pair a b, .arr (n + 1) t => a.shape t && b.shape (.arr n t)
  | .pair a b, .list (n + 1) t => a.shape t && b.shape (.list n t)
  | .gap m u _, .list n t => n = m ∧ t = u
  | .tag c d _ _, .alt a b => a = c ∧ b = d
  | .node _, .node _ | .junk, .node _ | .fn .., .fn .. | .junk, .fn .. => true
  | .pair a b, .slot n j t => a = .kind n j && b.shape t
  | .pair a b, .own n t => (a = .mark n || a = .junk) && b.shape t
  | .junk, .alt .. | .ref .., .ref .. | .junk, .ref .. | .slice .., .slice .. | .nil, .slice .. | .junk, .slice .. => true
  | _, _ => false

/-- They have the same shape: one may stand where the other was. -/
def Val.like : Val → Val → Bool
  | .gap n t _, v | v, .gap n t _ => v.shape (.list n t)
  | .num _, .num _ | .num _, .junk | .junk, .num _ => true
  | .unit, .unit => true
  | .pair a b, .pair c d => a.like c && b.like d
  | .ref .., .ref .. | .ref .., .junk | .junk, .ref .. => true
  | .slice .., .slice .. | .slice .., .nil | .nil, .slice .. | .nil, .nil | .slice .., .junk | .nil, .junk | .junk, .slice .. | .junk, .nil => true
  | .tag a b _ _, .tag c d _ _ => a = c ∧ b = d
  | .tag .., .junk | .junk, .tag .. => true
  | .node _, .node _ | .node _, .junk | .junk, .node _ | .kind .., .kind .. | .mark _, .mark _ | .mark _, .junk | .junk, .mark _ => true
  | .fn .., .fn .. | .fn .., .junk | .junk, .fn .. => true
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
  | .list n t, k => (.gap n t true, k)
  | .alt a b, k =>
    let (x, k) := startV inp a k
    (.tag a b false x, k)
  | .ref .., k => (.junk, k)
  | .slice .., k => (.nil, k)
  | .node _, k | .slot .., k | .own .., k | .fn .., k => (.junk, k)

/-- A variable that has no value yet: it has its room. -/
def junkV : Ty → Val
  | .pair a b => .pair (junkV a) (junkV b)
  | .arr n t => (rep (fun k => (junkV t, k)) n 0).1
  | .list n t => .gap n t false
  | .unit => .unit
  | .slot n j t => .pair (.kind n j) (junkV t)
  | .own _ t => .pair .junk (junkV t)
  | _ => .junk

/-- Variant `j` of `t`, which holds `v`. -/
def Ty.inj : Ty → Nat → Val → Val
  | .alt a b, 0, v => .tag a b false v
  | .alt a b, j + 1, v => .tag a b true (b.inj j v)
  | _, _, _ => .junk

/-! ## Who looks at another variant than the one that is there

The variants of an enum lie in the same room. By a way into another variant an integer is read as some number, if what is there is
integers, too; and one that is written there changes these to some numbers. All else breaks: a `bool` that is neither, a reference
made of numbers, a tag that no variant has.

Behind the end of a list it is the same: there lies anything, since a list that is put there is copied with all its room. -/

/-- What integers the way leads to, when it goes into another variant than the one that is there, and all of them
hold nothing but integers; or behind the end of a list of integers. -/
def Val.lax : Val → List Bool → Option Ty
  | .pair a _, false :: w => a.lax w
  | .pair _ b, true :: w => b.lax w
  | .tag a b c v, d :: w => if d = c then v.lax w else if (Ty.alt a b).loose then ((Ty.alt a b).sub (d :: w)).filter Ty.nums else none
  | .gap n t _, d :: w => if t.nums then ((Ty.list n t).sub (d :: w)).filter Ty.nums else none
  | _, _ => none

/-- A list: how many elements, and the room that is left. -/
def Val.list : Val → Option (Nat × Nat × Ty)
  | .gap n t _ => some (0, n, t)
  | .pair _ b => b.list.map fun (c, n, t) => (c + 1, n, t)
  | _ => none

/-- All that the variant holds is numbers that nobody knows. -/
def Val.blur (inp : Nat → Int) : Val → Val
  | .tag a b false _ => .tag a b false (startV inp a 0).1
  | .tag a b true v => .tag a b true (v.blur inp)
  | v => v

/-- Something was written by a way into another variant. -/
def Val.smudge (inp : Nat → Int) : Val → List Bool → Val
  | .pair a b, false :: w => .pair (a.smudge inp w) b
  | .pair a b, true :: w => .pair a (b.smudge inp w)
  | .tag a b c v, d :: w => if d = c then .tag a b c (v.smudge inp w) else (Val.tag a b c v).blur inp
  | v, _ => v

end KuCore
