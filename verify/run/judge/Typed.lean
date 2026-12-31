import Ku.Syntax
/-! # The typed tree

One to one with what `sema.rs` makes of the syntax once all types are known: `Ty`, `TEK`, `TS`, `Kind`. Here every operation says
which it is: a name is a variable, a global or a function; chains, `print`, `?`, `min` and `push` are the statements that they stand
for; each index has its check in front. `cases.py` compares the two. -/
namespace Ku
open Syntax (BinOp UnOp Lend)
inductive Ty
  | u8 | i8 | u16 | i16 | u32 | i32 | usize | bool | void
  | ptr (t : Ty)
  | lent (t : Ty) (change : Bool)
  | ref (t : Ty)
  | arr (n : Nat) (t : Ty)
  | slice (t : Ty) (change : Bool)
  | list (n : Nat) (t : Ty)
  | fn (params : List Ty) (ret : Ty)
  | clo (params : List Ty) (ret : Ty)
  | struct (n : Nat) (args : List Ty)
  | enum (n : Nat) (args : List Ty)
  /-- a type parameter, in a definition only -/
  | param (n : Nat)
  /-- not known yet: never here -/
  | var (n : Nat)
  deriving Repr, Inhabited, BEq
/-- What a variable is there for. -/
inductive Kind | named | walks | kept | made
  deriving Repr, DecidableEq, Inhabited
mutual
/-- An expression with its type. -/
inductive TE | mk (k : TEK) (ty : Ty)
inductive TEK
  | int (n : Int)
  | local (v : Nat)
  | global (g : Nat)
  | str (n : Nat)
  | deref (a : TE)
  /-- `inPlace`: the base is an array where it is, else a pointer -/
  | index (a i : TE) (inPlace : Bool)
  | field (a : TE) (n : Nat)
  | bin (op : BinOp) (a b : TE)
  | un (op : UnOp) (a : TE)
  | cast (a : TE)
  | call (f : Nat) (args : List TE)
  | addr (a : TE) (change : Bool)
  /-- a variant or a struct from its values -/
  | make (v : Option Nat) (args : List TE)
  | replace (p v : TE)
  | func (f : Nat)
  | callP (f : TE) (args : List TE)
  | closure (n : Nat)
  /-- a function lent where one that may have outer variables is wanted -/
  | plain (a : TE)
  /-- only while the code is made: never here -/
  | at_ | is_
  /-- statements, then the value -/
  | do_ (b : List TS) (e : TE)
  /-- a slice from address and length -/
  | slice (p n : TE)
  /-- the address of a slice, or its length -/
  | half (a : TE) (address : Bool)
  /-- `[]` -/
  | empty
  | panic (a : TE)
  /-- `a`, which is less than `b` (or no more, if `eq`), or the program stops -/
  | check (a b : TE) (eq : Bool)
  | show_ (a : TE) (how : Option Int) (to : List TE)
inductive TS
  | update (l e : TE)
  /-- a new variable, or a new node -/
  | init (l e : TE)
  | set (l e : TE)
  | expr (e : TE)
  | if_ (c : TE) (a b : List TS)
  | while_ (c : TE) (b : List TS)
  /-- `stays`: no `break` leaves it -/
  | loop (b : List TS) (stays : Bool)
  /-- while `c` holds (`first`: asked for the first turn too): body, then what comes after each turn -/
  | steps (c : Option TE) (first : Bool) (b after : List TS)
  | for_ (v : Nat) (lo hi : TE) (b : List TS)
  /-- the variable with the address, the one with the value, over what, how many (0: a slice knows) -/
  | each (p : Nat) (v : Option Nat) (over : TE) (n : Nat) (b : List TS)
  /-- `full`: the keys are all there are -/
  | match_ (e : TE) (arms : List (List Int × List TS)) (other : List TS) (full : Bool)
  | matchE (e : TE) (arms : List (List Int × List (Nat × Nat) × List TS)) (other : List TS) (full : Bool)
  | break_ | continue_
  | return_ (e : Option TE)
  /-- a struct apart -/
  | take (e : TE) (binds : List (Nat × Nat))
  /-- nothing gets here -/
  | never
  /-- a condition that takes owners does not hold -/
  | fail
  | decl (v : Nat)
  | end_ (l : List Nat)
  /-- only while `moves` is at work: never here -/
  | point (n : Nat)
end
instance : Inhabited TE := ⟨.mk (.int 0) .u8⟩
instance : Inhabited TS := ⟨.never⟩
instance : Inhabited TEK := ⟨.empty⟩
abbrev TE.k : TE → TEK | .mk k _ => k
abbrev TE.ty : TE → Ty | .mk _ t => t
structure LVar where
  name : String
  kind : Kind
  ty : Ty
  mutable : Bool
  lent : Lend
  /-- the closure it belongs to, 0: the function -/
  level : Nat
  param : Bool
  caught : Bool
  deriving Inhabited
structure Clo where
  parent : Nat
  params : List Nat
  body : List TS
  sig : List Ty × Ty
  caught : List Nat
  deriving Inhabited
structure Fn where
  id : Nat
  params : Nat
  vars : Array LVar
  body : List TS
  clos : Array Clo
  /-- how long each text is -/
  texts : Array Nat
  deriving Inhabited
structure StructDef where
  name : String
  params : Nat
  fields : List (String × Ty)
  own : Bool
  drop : Option Nat
  next : Option Nat
  node : Bool
  room : Option Nat
  deriving Inhabited
structure EnumDef where
  name : String
  params : Nat
  common : List String
  variants : List (String × List Ty)
  node : Bool
  room : Option Nat
  deriving Inhabited
structure Sig where
  name : String
  params : List Ty
  ret : Ty
  never : Bool
  bare : Bool
  root : Bool
  text : Bool
  from_ : Option (List Nat)
  deriving Inhabited
structure Global where
  name : String
  ty : Ty
  mutable : Bool
  deriving Inhabited
structure Defs where
  structs : Array StructDef
  enums : Array EnumDef
  globals : Array Global
  sigs : Array Sig
  deriving Inhabited
end Ku
