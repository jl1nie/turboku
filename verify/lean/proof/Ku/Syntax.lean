/-! # The syntax of ku

One to one with the tree that the parser makes (`src/ast.rs`): each type here is one there, and each constructor one of its
cases, with the same name (a small letter first; an `_` behind what is a word of Lean). `cases.py` compares the two, and
nothing here takes "all others". Lines are left out: only what the compiler says about mistakes needs them. -/
namespace Ku.Syntax
inductive BinOp
  | add | sub | mul | div | rem | and | or | xor | shl | shr
  | eq | ne | lt | le | gt | ge | lAnd | lOr
  deriving DecidableEq, Repr, Inhabited
inductive UnOp | neg | not | lNot
  deriving DecidableEq, Repr, Inhabited
/-- How a parameter gets its value: its own, or the caller's variable for reading or changing. -/
inductive Lend | no | read | write
  deriving DecidableEq, Repr, Inhabited
/-- A name for a value, or names for its parts: `(i, x)`. -/
inductive Pat
  | name (n : String)
  /-- `mut n` -/
  | mut (n : String)
  | both (l : List Pat)
  deriving Repr, Inhabited
mutual
/-- How a type is written. -/
inductive TK
  | name (n : String)
  /-- `Name<types>` -/
  | gen (n : String) (args : List TK)
  | ptr (t : TK)
  /-- `&T`, `&mut T` -/
  | lent (t : TK) (change : Bool)
  /-- `Shared<T>` -/
  | ref (t : TK)
  | arr (n : EK) (t : TK)
  /-- `[]T`, `[]mut T` -/
  | slice (t : TK) (change : Bool)
  /-- `[..N]T` -/
  | list (n : EK) (t : TK)
  | fn (params : List (TK × Lend)) (ret : Option TK)
/-- Expressions. -/
inductive EK
  | int (n : Int)
  | bool (b : Bool)
  | str (s : List Nat)
  | name (n : String)
  | un (op : UnOp) (a : EK)
  | bin (op : BinOp) (a b : EK)
  | call (f : String) (args : List EK)
  | index (a i : EK)
  /-- `a[lo..hi]` -/
  | slice (a : EK) (lo hi : Option EK)
  | field (a : EK) (n : String)
  /-- `a.*` -/
  | deref (a : EK)
  /-- `print(..)`, or `format(&buf, ..)`: texts, and values with their shape -/
  | print (to : Option EK) (l : List (EK × Option Int))
  /-- `a?`, with a text for an `Error` -/
  | try_ (a : EK) (text : Option (List Nat))
  | addr (a : EK)
  | addrMut (a : EK)
  /-- `ref n`, `ref mut n` in a pattern -/
  | ref (a : EK) (change : Bool)
  /-- `mut n` in a pattern -/
  | mut (a : EK)
  | as (a : EK) (t : TK)
  /-- `new Variant(..)`, `new Struct(..)` -/
  | new (a : EK)
  | sizeOf (t : TK)
  /-- `Enum.Variant(..)` -/
  | variant (e v : String) (args : List EK)
  /-- a call of a value -/
  | callP (f : EK) (args : List EK)
  /-- `|x, y| ..`; whether the body is one expression -/
  | closure (params : List Pat) (body : List SK) (one : Bool)
  /-- `(a..b)`, where a chain starts -/
  | range (a b : EK)
  /-- `let P = x` in a condition -/
  | let_ (p x : EK)
  | unsafe_ (a : EK)
  /-- a statement that is a value -/
  | stmt (s : SK)
  /-- what a global variable begins with, or `[]` -/
  | list (l : List EK)
/-- Statements. -/
inductive SK
  | var (name : String) (mutable : Bool) (ty : Option TK) (init : Option EK)
  /-- `let Name(a, _, b) = value` -/
  | take (mutable : Bool) (name : String) (parts : List EK) (init : EK)
  /-- `let Some(p) = value else { .. }` -/
  | letElse (mutable : Bool) (pat init : EK) (other : List SK)
  | assign (to : EK) (op : Option BinOp) (e : EK)
  | expr (e : EK)
  | if_ (c : EK) (a b : List SK)
  | while_ (c : EK) (b : List SK)
  | loop (b : List SK)
  | for_ (var : String) (lo hi : EK) (body : List SK)
  | each (var : String) (by_ref : Lend) (arr : EK) (body : List SK)
  /-- `for (i, x) in chain` -/
  | chain (pat : Pat) (over : EK) (body : List SK)
  | match_ (e : EK) (arms : List (List EK × List SK)) (other : Option (List SK))
  | break_ (e : Option EK)
  | continue_
  | return_ (e : Option EK)
  | block (b : List SK)
  | unsafe_ (b : List SK)
end
instance : Inhabited TK := ⟨.name ""⟩
instance : Inhabited EK := ⟨.int 0⟩
instance : Inhabited SK := ⟨.continue_⟩
structure Param where
  name : String
  ty : TK
  lend : Lend
  mutable : Bool
  deriving Inhabited
structure Func where
  /-- `unsafe fn` -/
  bare : Bool
  /-- what the program starts with: only the system calls it -/
  root : Bool
  name : String
  params : List Param
  ret : Option TK
  /-- `from a`: which parameters the result leads into; `static`: none -/
  from_ : Option (List String)
  /-- `-> !` -/
  never : Bool
  body : List SK
  /-- `extern fn`: written in assembly -/
  text : Bool
  deriving Inhabited
/-- What stands in a file. -/
inductive Item
  | func (f : Func)
  | global (name : String) (mutable : Bool) (ty : Option TK) (init : Option EK)
  | const (name : String) (ty : Option TK) (val : EK)
  /-- `drop`: who cleans it up; `next`: what a `for` asks; `room`: what gives the memory of nodes, or of a mark -/
  | struct (name : String) (own : Bool) (params : List String) (fields : List (String × TK)) (drop next room : Option String)
  /-- `common`: fields that all variants have -/
  | enum (name : String) (params : List String) (common : List (String × TK)) (variants : List (String × List TK)) (room : Option String)
  deriving Inhabited
/-- An item with its file, and whether that may use what is unsafe. -/
structure Top where
  item : Item
  pub : Bool
  module : Nat
  deriving Inhabited
abbrev Program := List Top
end Ku.Syntax
