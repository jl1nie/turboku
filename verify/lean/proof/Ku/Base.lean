/-! # One machine for all rules: the definition

The compiler turns the tree of a function into events over places in one spot (`src/safe/trace.rs`), and all rules see only
those. This machine runs the same events: `Do` has a case for each one there, and so have `Step`, `Root` and `Part`. Ways out
of the middle (`return`, `break`, `?`, a condition that does not hold) are edges between events, so they need no rule.

A **place** is where a value can be: a root and steps from there. Fields, elements, what is in an enum, a node, a global
variable, what a `&mut` or `[]mut` leads to, and a variable outside of a closure are all places. There is one way to find one
(`St.at_`), one to read (`St.read`) and one to write (`St.write`). A reference is an object and the way into it, as an address
is: nothing is copied for a call, so `&mut` needs no rule of its own either.

What nobody knows (which way an `if` goes, which element an index is, what a number is) comes from `orc`; the theorem is for
all of them. The program breaks (`Why`) if something is reached that is gone, that has another shape, that has no value, or
that is outside. That a value looks changed is told by itself (`St.changed`): it breaks no memory. -/
namespace Ku.Base
/-! ## Programs -/
/-- Which element. -/
inductive Idx
  /-- nobody knows; the check at run time sees to it -/
  | any
  | lit (n : Nat) (sure : Bool)
  /-- the number in this variable; `sure`: the check was left out -/
  | var (x : Nat) (sure : Bool)
  /-- so far from there: another element of what this one is in -/
  | near
  /-- the place behind the last one that counts: `push` fills it, and `pop` has what is there -/
  | last
  deriving DecidableEq, Repr
/-- What is in an enum of numbers only: that may be looked into where another variant may come. -/
inductive Shp
  | num
  /-- a struct or an array: nothing more, or one and the rest -/
  | nil
  | cons (a r : Shp)
  deriving DecidableEq, Repr
inductive Step
  /-- a field -/
  | part (n : Nat)
  | elem (i : Idx)
  /-- where the reference, slice, `Shared` leads -/
  | to
  /-- the n-th value of a variant; `raw`: all of the enum is numbers, and this is what they are taken for -/
  | in_ (tag n : Nat) (raw : Option Shp)
  deriving DecidableEq, Repr
inductive Root
  | var (x : Nat)
  | glob (g : Nat)
  deriving DecidableEq, Repr
structure Place where
  root : Root
  way : List Step := []
  deriving DecidableEq, Repr
/-- A number that is worked out. -/
inductive NumE
  /-- any number at all; what a type allows is said by `cut` -/
  | any
  | lit (n : Int)
  | at_ (p : Place)
  | len (p : Place)
  | bin (op : Nat) (a b : NumE)
  /-- cut to a type: lowest, highest -/
  | cut (lo hi : Int) (a : NumE)
  deriving Repr
/-- What a reference is of. -/
inductive View
  /-- the thing itself: how many are in it is asked when it is used -/
  | one
  /-- a slice of all that are in it now -/
  | all
  /-- a slice of a part of it: nobody knows which -/
  | cut
  /-- a pointer to an element of it, nobody knows which; to itself if there is none -/
  | some_
  /-- the pointer goes on from there: to another element of what this one is in -/
  | other
  /-- a slice from there on -/
  | rest
  deriving DecidableEq, Repr
inductive Part
  | num (e : NumE)
  /-- a copy, or, if `mv`, the thing itself -/
  | take (p : Place) (mv : Bool)
  /-- `w`: to write -/
  | lend (p : Place) (w : Bool) (as : View)
  /-- a text of the source: always there, so long -/
  | text (n : Nat)
  /-- memory for a node -/
  | new
  | fn (k : Nat)
  deriving Repr
/-- How the parts are put together. -/
inductive Make
  | same
  /-- struct, tuple, array -/
  | tup
  /-- a list with nothing in it, and room for so many -/
  | empty (room : Nat) (slot : Shp := .num)
  | alt (tag : Nat)
  /-- an Option that is a pointer is taken for that; without one it is 0 -/
  | bare (tag : Nat)
  | wrap (tag : Nat)
  /-- a struct with a function behind `drop` -/
  | own (k : Nat)
  /-- a mark of the arena that the first part leads to; `t`: which kind, as an arena can have two ends -/
  | mark (k t : Nat)
  /-- a closure, which gets the places of these variables -/
  | clo (k : Nat) (vars : List Nat)
  deriving DecidableEq, Repr
inductive Who
  | fn (k : Nat)
  | val (x : Nat)
  deriving DecidableEq, Repr
inductive Sel
  | part (n : Nat)
  | idx (i : Nat)
  | in_ (tag n : Nat) (raw : Option Shp)
  deriving DecidableEq, Repr
inductive Val
  /-- nothing was put there yet, or it was given away -/
  | none
  /-- any bytes: a number that nobody knows; taken for anything else it is wrong -/
  | junk
  | int (n : Int)
  | tup (l : List Val)
  /-- a list: all its places, and how many of them count; behind those is what was left there -/
  | list (l : List Val) (n : Nat)
  | alt (tag : Nat) (l : List Val)
  /-- the object and the way into it; whether it writes; from which element and how many, if it is a slice; when it was
  made; whether it is a `Shared` -/
  | ref (o : Nat) (at_ : List Sel) (w : Bool) (s : Option (Nat × Nat)) (born : Nat) (node : Bool)
  | code (k : Nat) (vars : List (Nat × Nat))
  /-- all nodes of arena `a` from `since` on -/
  | mark (k a since : Nat)
  | own (k : Nat) (l : List Val)
  deriving Repr, Inhabited
inductive Do
  | join | either | head | out | point
  /-- one with an array in it begins with zeros, the others with nothing -/
  | begin_ (x : Nat) (v : Val)
  | def_ (x : Nat) (how : Make) (l : List Part)
  | put (p : Place) (x : Nat)
  | swap (old : Nat) (p : Place) (x : Nat)
  | fill (p : Place) (x : Nat)
  /-- `deep`: also what lies behind it -/
  | look (p : Place) (deep : Bool)
  | aim (p : Place)
  | tag (p : Place)
  /-- the first number is from 0 on and less than the second one (or no more, if `le`), or the program stops. `sure`: this check
  was left out -/
  | check (a n : NumE) (le sure : Bool)
  /-- so many are in the slice that is in `x` -/
  | size (x : Nat) (n : NumE)
  /-- so many in this list count from now on; `any`: nobody knows -/
  | change (p : Place) (n : NumE)
  | open_ (p : Place) (names : List (Nat × Part)) (apart : Bool)
  | call (r : Nat) (f : Who) (args : List Nat)
  | drop (x : Nat)
  | end_ (l : List Nat)
  | turn (l : List Nat)
  | fail (l : List Nat)
  | ret (x : Option Nat)
  deriving Repr
/-- Which of the ways goes on. -/
inductive Pick
  /-- nobody knows -/
  | any
  /-- the first of two only if these variables are true, or false; `all`: and always then; `c`: and only if this is not 0 -/
  | when (l : List (Nat × Bool)) (all : Bool) (c : NumE := .any)
  /-- by the variant that is there: the tags of each way; the last way is for all others -/
  | tag (l : List (List Nat))
  deriving Repr
structure Ev where
  what : Do
  /-- what is cleaned up behind it, which is decided when it is compiled; `true`: only if it has a value -/
  gone : List (Nat × Bool) := []
  to : List Nat
  by_ : Pick := .any
  /-- what `put` or `swap` writes has an arena in it: the arena that is there begins again. It is known from the type when it is compiled -/
  anew : Bool := false
  deriving Repr
/-- What an `unsafe` function does that is a part of the rules: give memory for a node, or take back what a mark has. -/
inductive Prim
  | no
  /-- `arena.take`: the arena that the first argument leads to gives the memory of the next node; `t`: from which end -/
  | room (t : Nat)
  | back
  /-- nothing is known of it but the type of its result -/
  | outside
  deriving DecidableEq, Repr

/-! ## Memory -/
/-- A piece of memory: a variable of a call, a global variable, a node, a text. -/
structure Obj where
  val : Val
  live : Bool := true
  /-- of a node: its arena -/
  arena : Option Nat := .none
  /-- what was written, and when -/
  log : List (List Sel × Nat) := []
/-- An address: an object and the way into it. -/
structure At where
  o : Nat
  way : List Sel := []
  /-- it was reached by a slice: from that element so many -/
  s : Option (Nat × Nat) := .none
  /-- it was reached by a reference that only reads, which was made then -/
  since : Option Nat := .none
structure St where
  objs : List Obj
  orc : List Nat
  now : Nat := 0
  /-- the arena that gave memory last -/
  last : Nat := 0
  /-- the enum that was asked for its variant last, and where it is: the names for what is in it are for that one -/
  asked : Option (Place × At) := .none
  /-- somebody saw another value by a reference that only reads -/
  changed : Bool := false
  /-- something with an owner was let go of by nobody -/
  lost : Bool := false
  /-- for trying it out only: long arrays are cut off, so a slice may have less in it than the source says -/
  small : Bool := false
inductive Why
  /-- it is not there any more -/
  | gone
  /-- it is something else now -/
  | shape
  /-- there is no value -/
  | empty
  /-- a check was left out that would have stopped it, or a slice is longer than what is there -/
  | outside
  /-- what has one owner would have two: both would clean it up -/
  | twice
  /-- it is cleaned up again: there is nothing any more, though it was said that there is -/
  | again
  deriving Repr, DecidableEq
inductive Got (α : Type)
  | ok (a : α)
  | bad (w : Why)
  /-- the program stops: a check at run time, `panic`, or not enough steps -/
  | stop
def Got.bind (r : Got α) (f : α → Got β) : Got β := match r with | .ok a => f a | .bad w => .bad w | .stop => .stop
instance : Monad Got := { pure := .ok, bind := Got.bind }
def St.coin (st : St) : Nat × St := match st.orc with | [] => (0, st) | n :: r => (n, { st with orc := r })
def nth (l : List Val) (n : Nat) (w : Why) : Got Val := match l[n]? with | some v => .ok v | _ => .bad w
def Shp.junk : Shp → Val
  | .num => .junk
  | .nil => .tup []
  | .cons a r => match r.junk with | .tup l => .tup (a.junk :: l) | _ => .tup [a.junk]
mutual
/-- The same with other numbers. -/
def Val.spoilt : Val → Val
  | .int _ => .junk
  | .tup l => .tup (spoiltL l)
  | v => v
def spoiltL : List Val → List Val
  | [] => []
  | v :: r => v.spoilt :: spoiltL r
end
mutual
/-- What has to be cleaned up in a value, the first one first. What is in a struct with a function behind `drop` is up to that. -/
def Val.owned : Val → List Val
  | .own k l => [.own k l]
  | .mark k a s => [.mark k a s]
  | .tup l | .alt _ l | .list l _ => ownedL l
  | .none | .junk | .int _ | .ref .. | .code .. => []
def ownedL : List Val → List Val
  | [] => []
  | v :: r => v.owned ++ ownedL r
end
/-- One step into a value. -/
def Val.sel : Val → Sel → Got Val
  -- A field that all variants of a node have stands first in each.
  | .tup l, .part n | .own _ l, .part n | .alt _ l, .part n => nth l n .shape
  | .tup l, .idx n | .list l _, .idx n => nth l n .outside
  | .alt t l, .in_ u n raw => if t = u then nth l n .shape else match raw with | some s => .ok s.junk | _ => .bad .shape
  | .none, _ => .bad .empty
  | _, _ => .bad .shape
def Val.isNone : Val → Bool | .none => true | _ => false
/-- What is left of a value whose parts got names. -/
def Val.left : Val → List Val | .own _ l => l | .mark .. => [] | v => [v]
def Val.get (v : Val) : List Sel → Got Val
  | [] => .ok v
  | s :: r => (v.sel s).bind (·.get r)
def Val.set (v : Val) : List Sel → Val → Got Val
  | [], x => .ok x
  | s :: r, x => match v, s with
    | .list l n, .idx i => do .ok (.list (l.set i (← (← v.sel s).set r x)) n)
    | .tup l, .part n | .tup l, .idx n => do .ok (.tup (l.set n (← (← v.sel s).set r x)))
    | .own k l, .part n => do .ok (.own k (l.set n (← (← v.sel s).set r x)))
    | .alt t l, .part n => do .ok (.alt t (l.set n (← (← v.sel s).set r x)))
    | .alt t l, .in_ u n raw => if t = u then do .ok (.alt t (l.set n (← (← v.sel s).set r x))) else if raw.isSome then .ok (.alt t (spoiltL l)) else .bad .shape
    | .none, _ => .bad .empty
    | _, _ => .bad .shape
abbrev Env := List (Nat × Nat)
def Env.obj (ρ : Env) (x : Nat) : Got Nat := match ρ.lookup x with | some o => .ok o | _ => .bad .gone
def St.obj (st : St) (o : Nat) : Got Obj := match st.objs[o]? with | some b => if b.live then .ok b else .bad .gone | _ => .bad .gone
def St.read (st : St) (a : At) : Got Val := do (← st.obj a.o).val.get a.way
/-- Whether one lies in the other. -/
def near (a b : List Sel) : Bool := a.isPrefixOf b || b.isPrefixOf a
/-- It was read by somebody who looks at it: is it still what it was? -/
def St.saw (st : St) (a : At) : St := match a.since, st.objs[a.o]? with
  | some t, some b => if b.arena.isNone && b.log.any (fun w => t < w.2 && near w.1 a.way) then { st with changed := true } else st
  | _, _ => st
/-- This is there no more: an owner in it that nobody cleaned up or took is lost. That breaks nothing, but is told. -/
def St.loses (st : St) (v : Val) : St := if v.owned.isEmpty then st else { st with lost := true }
def St.write (st : St) (a : At) (v : Val) : Got St := do
  let b ← st.obj a.o
  let objs := st.objs.set a.o { b with val := ← b.val.set a.way v, log := (a.way, st.now + 1) :: b.log }
  -- an arena that is put there as a whole may give all its memory again: the numbers of arenas are those of `arena`
  let objs := if a.way.isEmpty then objs.map fun b => if b.arena.any (· / 256 == a.o) then { b with live := false } else b else objs
  .ok { st with objs := objs, now := st.now + 1 }
def count : Val → Got Nat | .tup l => .ok l.length | .list _ n => .ok n | .none => .bad .empty | _ => .bad .shape
/-- Any whole number. -/
def St.any (st : St) : Int × St := let (n, st) := st.coin; (if n % 2 = 0 then n / 2 else -(n / 2 : Int) - 1, st)
def St.num (st : St) : Val → Got (Int × St) | .int n => .ok (n, st) | .junk => .ok st.any | .none => .bad .empty | _ => .bad .shape
def St.var (st : St) (ρ : Env) (x : Nat) : Got Val := do st.read { o := ← ρ.obj x }
/-- **Where a place is.** The only way to anything. `more`: one behind the last of a list counts, to put something there; if
there is no room for it the program stops. -/
def St.at_ (st : St) (ρ : Env) (more : Bool) (a : At) : List Step → Got (At × St)
  | [] => .ok (a, st)
  | .part n :: r => st.at_ ρ more { a with way := a.way ++ [.part n], s := .none } r
  | .in_ t n raw :: r => st.at_ ρ more { a with way := a.way ++ [.in_ t n raw], s := .none } r
  | .elem .near :: r => do
    match a.way.getLast? with
    | some (.idx _) => do
      let n ← count (← st.read { o := a.o, way := a.way.dropLast })
      let ((k : Nat), st) := st.coin
      if n = 0 then .stop else st.at_ ρ more { a with way := a.way.dropLast ++ [.idx (k % n)], s := .none } r
    | _ => st.at_ ρ more a r
  | .elem i :: r => do
    let v ← st.read a
    let (from_, n) ← match a.s with | some s => .ok s | _ => do .ok (0, ← count v)
    let n : Nat := match a.s, v with | .none, .list l _ => if more && r.isEmpty then min (n + 1) l.length else n | _, _ => n
    let next (k : Nat) (st : St) := st.at_ ρ more { a with way := a.way ++ [.idx (from_ + k)], s := .none } r
    let ask (k : Int) (sure : Bool) (st : St) := if 0 ≤ k ∧ k < n then next (Int.toNat k) st else if sure then .bad .outside else .stop
    match i with
    | .last => match v with | .list l n => if n < l.length then next n st else .stop | _ => .bad .shape
    | .any | .near => let ((k : Nat), st) := st.coin; if n = 0 then .stop else next (k % n) st
    | .lit k sure => ask k sure st
    | .var x sure => do let (k, st) ← st.num (← st.var ρ x); ask k sure st
  | .to :: r => do match ← st.read a with
    | .ref o w wr s born node => st.at_ ρ more ⟨o, w, s, if node then .none else if wr then a.since else some (match a.since with | some t => min t born | _ => born)⟩ r
    | .none => .bad .empty
    | _ => .bad .shape
def St.place (st : St) (ρ : Env) (p : Place) (more : Bool := false) : Got (At × St) := do
  st.at_ ρ more { o := ← match p.root with | .var x => ρ.obj x | .glob g => .ok g } p.way
def ops (st : St) (op : Nat) (a b : Int) : Int × St :=
  let is (p : Prop) [Decidable p] : Int × St := (if p then 1 else 0, st)
  match op with
  | 0 => (a + b, st) | 1 => (a - b, st) | 2 => (a * b, st)
  -- nobody says what a division by 0 gives
  | 3 => if b = 0 then st.any else (a.tdiv b, st) | 4 => if b = 0 then (a, st) else (a.tmod b, st)
  | 5 => is (a = b) | 6 => is (a < b) | 7 => is (a ≤ b) | 8 => is (a ≠ 0 ∧ b ≠ 0) | 9 => is (a ≠ 0 ∨ b ≠ 0)
  -- bits: only of numbers from 0 on
  | 10 => if 0 ≤ a ∧ 0 ≤ b then ((a.toNat &&& b.toNat : Nat), st) else if 0 ≤ a then let (c, st) := st.coin; ((a.toNat &&& c : Nat), st)
    else if 0 ≤ b then let (c, st) := st.coin; ((b.toNat &&& c : Nat), st) else st.any
  | 11 => if 0 ≤ a ∧ 0 ≤ b then (a / 2 ^ b.toNat, st) else st.any
  | 12 => if 0 ≤ a ∧ 0 ≤ b ∧ b ≤ 16 then (a * 2 ^ b.toNat, st) else st.any
  | _ => st.any
def NumE.eval (st : St) (ρ : Env) : NumE → Got (Int × St)
  | .any => .ok st.any
  | .lit n => .ok (n, st)
  | .at_ p => do let (a, st) ← st.place ρ p; let (n, st) ← st.num (← st.read a); .ok (n, st.saw a)
  | .len p => do
    let (a, st) ← st.place ρ p
    match ← st.read a with | .ref _ _ _ (some s) _ _ => .ok (s.2, st) | v => do .ok (← count v, st)
  -- the second one is asked for only if the first one does not settle it
  | .bin 8 a b => do let (x, st) ← a.eval st ρ; if x = 0 then .ok (0, st) else let (y, st) ← b.eval st ρ; .ok (if y = 0 then 0 else 1, st)
  | .bin 9 a b => do let (x, st) ← a.eval st ρ; if x ≠ 0 then .ok (1, st) else let (y, st) ← b.eval st ρ; .ok (if y = 0 then 0 else 1, st)
  -- the first one is true wherever this is asked
  | .bin 13 a b => do let (x, st) ← a.eval st ρ; if x = 0 then .stop else b.eval st ρ
  | .bin op a b => do let (x, st) ← a.eval st ρ; let (y, st) ← b.eval st ρ; .ok (ops st op x y)
  | .cut lo hi a => do let (x, st) ← a.eval st ρ; .ok (lo + (x - lo) % (hi - lo + 1), st)
/-- All that a value leads to by references is there. Where a `Shared` leads is not asked. Without enough steps the program is
not at its end. -/
def St.whole (st : St) : Nat → List Val → Got Unit
  | 0, _ => .stop
  | _, [] => .ok ()
  | n+1, v :: r => match v with
    | .none => .bad .empty
    | .junk | .int _ | .code .. | .mark .. | .ref _ _ _ _ _ true => st.whole n r
    | .tup l | .alt _ l | .own _ l => st.whole n (l ++ r)
    | .list l k => st.whole n (l.take k ++ r)
    | .ref o w _ .none _ _ => do st.whole n ((← st.read { o := o, way := w }) :: r)
    | .ref o w _ (some (i, k)) _ _ => do st.whole n ((← (List.range k).mapM fun j => st.read { o := o, way := w ++ [.idx (i + j)] }) ++ r)
/-- A value in a name goes somewhere: one with an owner in it is not in the name any more. `own`: the type of the name has an owner in it, so that
holds also if this value is one without. -/
def St.hand (st : St) (ρ : Env) (x : Nat) (own : Bool := false) : Got (Val × St) := do
  let v ← st.var ρ x
  if v.isNone then .bad .empty else if v.owned.isEmpty && !own then .ok (v, st) else .ok (v, ← st.write { o := ← ρ.obj x } .none)
/-- What nobody may have looked past. -/
def St.sees (st : St) (a : At) (v : Val) : St := match v with
  | .ref o w false _ born false => (st.saw a).saw { o := o, way := w, since := some born }
  | _ => st.saw a
/-- `known`: a place that was found before, and where: that is not done twice. -/
def St.find (st : St) (ρ : Env) (known : Option (Place × At)) (p : Place) : Got (At × St) := match known with
  | some (q, a) => if q.root = p.root ∧ q.way.isPrefixOf p.way then st.at_ ρ false a (p.way.drop q.way.length) else st.place ρ p
  | _ => st.place ρ p
def Part.make (st : St) (ρ : Env) (known : Option (Place × At) := .none) : Part → Got (Val × St)
  -- A number that lies somewhere: where that is may be known. A name gets it as one that nobody asks for again.
  | .num (.cut lo hi (.at_ p)) => do
    let (a, st) ← st.find ρ known p
    let (n, st) ← st.num (← st.read a)
    .ok (.int (lo + (n - lo) % (hi - lo + 1)), st.saw a)
  | .num e => do let (n, st) ← e.eval st ρ; .ok (.int n, st)
  | .take p mv => do
    let (a, st) ← st.find ρ known p
    let v ← st.read a
    match v with
    | .none => .bad .empty
    | v => if mv then do .ok (v, ← st.write a .none) else if v.owned.isEmpty then .ok (v, st.saw a) else .bad .twice
  | .lend p w as => do
    let (a, st) ← st.find ρ known p
    let v ← st.read a
    let born := match a.since with | some t => t | _ => st.now
    -- where a slice leads is a part of what that is of
    let all : Got (Nat × Nat) := match a.s with | some s => .ok s | _ => do .ok (0, ← count v)
    -- What this is an element of, and how many there are.
    let around : Got (Option (List Sel × Nat)) := match a.way.getLast? with
      | some (.idx _) => do .ok (some (a.way.dropLast, ← count (← st.read { o := a.o, way := a.way.dropLast })))
      | _ => .ok none
    match as with
    | .some_ => do
      let (i, n) ← all
      if n = 0 then .stop else
        let (x, st) := st.coin
        .ok (.ref a.o (a.way ++ [.idx (i + x % n)]) w .none born false, st)
    | .other => do
      let (x, st) := st.coin
      match ← around with
      | some (u, n) => if n = 0 then .ok (.ref a.o a.way w .none born false, st) else .ok (.ref a.o (u ++ [.idx (x % n)]) w .none born false, st)
      | none => .ok (.ref a.o a.way w .none born false, st)
    | .rest => do
      let (x, st) := st.coin; let (y, st) := st.coin
      .ok (match ← around with | some (u, n) => .ref a.o u w (some (x % (n + 1), y % (n - x % (n + 1) + 1))) born false | none => .ref a.o a.way w a.s born false, st)
    | .one => .ok (.ref a.o a.way w a.s born false, st)
    | .all => do .ok (.ref a.o a.way w (some (← all)) born false, st)
    | .cut => do
      let (i, n) ← all
      let (x, st) := st.coin; let (y, st) := st.coin
      let x := x % (n + 1)
      .ok (.ref a.o a.way w (some (i + x, y % (n - x + 1))) born false, st)
  | .text n => .ok (.ref st.objs.length [] false (some (0, n)) st.now false, { st with objs := st.objs ++ [{ val := .tup (List.replicate n .junk) }] })
  | .new => .ok (.ref st.objs.length [] true .none st.now true, { st with objs := st.objs ++ [{ val := .none, arena := some st.last }] })
  | .fn k => .ok (.code k [], st)
def makes (st : St) (ρ : Env) : List Part → Got (List Val × St)
  | [] => .ok ([], st)
  | p :: r => do
    let (v, st) ← p.make st ρ .none
    let (l, st) ← makes st ρ r
    .ok (v :: l, st)
structure Fun where
  params : List Nat
  evs : List Ev
  prim : Prim := .no
  /-- what it gives if nothing else is known -/
  zero : Val := .int 0
  /-- the variables whose type has an owner in it -/
  solo : List Nat := []
  /-- what is promised of code that is not in ku: the worst step that the promise allows (Library.lean) -/
  does : Option (List Val → St → Got (Val × St)) := .none
structure Prog where
  funs : List Fun
  globs : List Val
def arena (o t : Nat) : Nat := o * 256 + t
def built (st : St) (ρ : Env) : Make → List Val → Got Val
  | .same, [v] => .ok v
  | .same, _ => .bad .shape
  | .tup, l => .ok (.tup l)
  -- With a part: what is in it is no number, so nothing there is good for anything.
  | .empty room z, l => .ok (.list (List.replicate room (if l.isEmpty then z.junk else .none)) 0)
  | .alt t, l => .ok (.alt t l)
  | .bare t, [.alt u l] => match l with | [v] => if t = u then .ok v else .bad .shape | _ => .ok (.int 0)
  | .wrap t, [v] => match v with | .int 0 => .ok (.alt (1 - t) []) | v => .ok (.alt t [v])
  | .bare _, _ | .wrap _, _ => .bad .shape
  | .own k, l => .ok (.own k l)
  | .mark k t, .ref a _ _ _ _ _ :: _ => .ok (.mark k (arena a t) st.objs.length)
  -- One that has a mark in it is of the arena of that one.
  | .mark k _, .mark _ a s :: _ => .ok (.mark k a s)
  -- One without the arena among its arguments: the only one that there is.
  | .mark k t, _ => .ok (.mark k (arena 0 t) st.objs.length)
  | .clo k xs, _ => .ok (.code k (xs.filterMap fun x => (ρ.lookup x).map (x, ·)))
def St.kill (st : St) (p : Nat → Obj → Bool) : St := { st with objs := st.objs.mapIdx fun i b => if p i b then { b with live := false } else b }
/-- A write where an arena begins again with what is put there, also if it is only one field of something: none of its nodes lives any more.
(`write` does the same by itself for something that is written as a whole.) -/
def St.writeAnew (anew : Bool) (st : St) (a : At) (v : Val) : Got St := do
  let st ← st.write a v
  .ok (if anew then st.kill fun _ b => b.arena.any (· / 256 == a.o) else st)
def Env.ends (ρ : Env) (st : St) (l : List Nat) : St :=
  let l := l.filterMap fun x => ρ.lookup x
  let st := l.foldl (fun st o => match st.objs[o]? with | some b => if b.live then st.loses b.val else st | none => st) st
  st.kill fun i _ => l.contains i
/-- A mark goes: with it all nodes of its arena that were made since. -/
def St.back (st : St) (a since : Nat) : St := st.kill fun i b => b.arena == some a && decide (since ≤ i)
def new (st : St) (ρ : Env) (x : Nat) (v : Val) : St × Env := ({ st with objs := st.objs ++ [{ val := v }] }, (x, st.objs.length) :: ρ)
def set (st : St) (ρ : Env) (x : Nat) (v : Val) : Got (St × Env) := match ρ.lookup x with
  | some o => do let st := st.loses (← st.var ρ x); .ok (← st.write { o := o } v, ρ)
  | _ => .ok (new st ρ x v)
/-- Runs function `k`, or cleans up a value. -/
inductive Todo
  | ev (k i : Nat) (ρ : Env)
  | call (k : Nat) (args : List Val) (vars : Env)
  | clean (l : List Val)
  /-- what is in these variables is cleaned up -/
  | vars (l : List (Nat × Bool)) (ρ : Env)
/-- the variables that begin in this function -/
def Fun.mine (f : Fun) : List Nat := f.params ++ f.evs.flatMap fun e => match e.what with
  | .begin_ x _ | .def_ x .. | .swap x .. | .call x .. => [x]
  | .open_ _ l _ => l.map (·.1)
  | _ => []
def Prog.solo (pr : Prog) (k x : Nat) : Bool := (pr.funs[k]?).elim false (·.solo.contains x)
/-- A variable with an owner that lies outside of the closure `k` gets another value: it still has to have one. -/
def St.kept (pr : Prog) (st : St) (ρ : Env) (k : Nat) (p : Place) : Got Unit := match p with
  | ⟨.var y, []⟩ => if pr.solo k y && !((pr.funs[k]?).elim [] (·.mine)).contains y then do if (← st.var ρ y).isNone then .bad .empty else .ok () else .ok ()
  | _ => .ok ()
/-- It is a name whose type has an owner in it, and a part of it was given away: then it has no value any more. -/
def Prog.spent (pr : Prog) (k : Nat) (p : Place) (names : List (Nat × Part)) (apart : Bool) : Bool := match p with
  | ⟨.var y, []⟩ => pr.solo k y && (apart || names.any fun (_, q) => match q with | .take _ mv => mv | _ => false)
  | _ => false
def St.spend (st : St) (a : At) : Got St := do ((← st.read a).left.foldl St.loses st).write a .none
/-- What is taken apart is what this name stands for now, not what it stood for when it was asked for its variant. -/
def St.right (pr : Prog) (ρ : Env) (k : Nat) (p : Place) (a : At) : Got Unit := match p with
  | ⟨.var y, []⟩ => if pr.solo k y then do if (← ρ.obj y) = a.o ∧ a.way = [] then .ok () else .bad .shape else .ok ()
  | _ => .ok ()
/-- What is left to do by somebody else: how a call or a clean-up comes out. -/
abbrev Rest := Todo → St → Got (Val × St)
/-- **One step of the machine**; `rest` does what comes behind it. `n`: how far a value is looked through. -/
def step (pr : Prog) (rest : Rest) (n : Nat) : Rest
  | .clean [], st => .ok (.int 0, st)
  | .clean (v :: r), st => do
    let st ← match v with
      | .mark _ a s => .ok (st.back a s)
      | .own k _ => do .ok (← rest (.call k [v] []) st).2
      | _ => .ok st
    rest (.clean r) st
  | .vars [] _, st => .ok (.int 0, st)
  | .vars ((x, maybe) :: r) ρ, st => do
    let v ← st.var ρ x
    let st ← match v, maybe with
      | .none, true => .ok st
      | .none, false => .bad .again
      | v, _ => do .ok (← rest (.clean v.owned) (← st.write { o := ← ρ.obj x } .none)).2
    rest (.vars r ρ) st
  | .call k args vars, st => do match pr.funs[k]? with
    | .none => .bad .shape
    | some f => match f.prim, args with
      | .outside, _ => match f.does with | some g => g args st | none => .ok (f.zero, st)
      | .room t, .ref a _ _ _ _ _ :: _ => .ok (.int 0, { st with last := arena a t })
      | .back, .mark _ a s :: _ => .ok (.int 0, st.back a s)
      | .room t, _ => .ok (.int 0, { st with last := arena 0 t })
      | .back, _ => .bad .shape
      | .no, _ =>
        if f.mine.any fun x => vars.any (·.1 == x) then .bad .shape else
        let (st, ρ) := (f.params.zip args).foldl (fun (st, ρ) (x, v) => new st ρ x v) (st, vars)
        -- What was asked for its variant is known in its own function only.
        let (v, new) ← rest (.ev k 0 ρ) { st with asked := .none }
        .ok (v, { new with asked := st.asked })
  | .ev k i ρ, st => do
    let some e := (pr.funs[k]?).bind (·.evs[i]?) | .bad .shape
    let on (st : St) (ρ : Env) : Got (Val × St) := do
      let go (st : St) (i : Nat) : Got (Val × St) := match e.to[i]? with | some t => rest (.ev k t ρ) st | _ => .stop
      match e.by_, e.what with
      | .when l all c, _ =>
        -- one that has no value was not asked for
        let yes := l.all fun (x, y) => match st.var ρ x with | .ok (.int m) => (m != 0) == y | .ok .none | .bad _ | .stop => false | _ => y
        if yes then if all then go st 0 else match c with
          | .any => let (c, st) := st.coin; go st (c % 2)
          | c => do let (n, st) ← c.eval st ρ; go st (if n = 0 then 1 else 0)
        else go st 1
      | .tag l, .tag p => do
        let (a, st) ← st.find ρ st.asked p
        match ← st.read a with
        | .alt t _ => go st ((l.findIdx? (·.contains t)).getD l.length)
        | .none => .bad .empty
        | _ => .bad .shape
      | _, _ => if e.to.length = 0 then .stop else if e.to.length = 1 then go st 0 else let (c, st) := st.coin; go st (c % e.to.length)
    let done (st : St) (ρ : Env) : Got (Val × St) := do on (← rest (.vars e.gone ρ) st).2 ρ
    match e.what with
    | .join | .either | .head | .out | .point => done st ρ
    | .begin_ x v => let (st, ρ) := new st ρ x v; done st ρ
    | .def_ x how l => do
      let (l, st) ← makes st ρ l
      let (st, ρ) ← set st ρ x (← built st ρ how l)
      done st ρ
    | .put p x => do
      -- the value is there, then what was in the place goes, then it is put there
      let (v, st) ← st.hand ρ x (pr.solo k x)
      st.kept pr ρ k p
      let (_, st) ← rest (.vars e.gone ρ) st
      let (a, st) ← st.place ρ p true
      let was := match st.read a with | .ok w => w | _ => .none
      on (← (st.loses was).writeAnew e.anew a v) ρ
    | .fill p x => do
      let (v, st) ← st.hand ρ x (pr.solo k x)
      let (a, st) ← st.place ρ p
      done (← st.write a v) ρ
    | .swap old p x => do
      let (v, st) ← st.hand ρ x (pr.solo k x)
      let (a, st) ← st.place ρ p
      let was ← st.read a
      if was.isNone then .bad .empty
      let (st, ρ) ← set (← st.writeAnew e.anew a v) ρ old was
      done st ρ
    | .look p deep => do
      let (a, st) ← st.place ρ p
      let v ← st.read a
      if deep then st.whole n [v]
      done (if deep then st.sees a v else st.saw a) ρ
    | .aim p => do let (a, st) ← st.place ρ p; let _ ← st.read a; done st ρ
    | .tag p => do let (a, st) ← st.place ρ p; let _ ← st.read a; done { st with asked := some (p, a) } ρ
    | .change p n => do
      let (k, st) ← n.eval st ρ
      let (a, st) ← st.place ρ p
      match ← st.read a with
      | .list l _ =>
        let k : Int := match n with | .any => k % (l.length + 1) | _ => k
        if 0 ≤ k ∧ k ≤ l.length then done (← st.write a (.list l k.toNat)) ρ else .stop
      | .none => .bad .empty
      | _ => .bad .shape
    | .open_ p names apart => do
      let known := match st.asked with | some (q, a) => if q = p then some (q, a) else .none | _ => .none
      let (a, st) ← st.find ρ known p
      St.right pr ρ k p a
      let (st, ρ) ← names.foldlM (fun (st, ρ) (x, q) => do let (v, st) ← q.make st ρ (some (p, a)); set st ρ x v) (st, ρ)
      -- a struct with an owner that is taken apart is not there any more
      let st ← if pr.spent k p names apart then st.spend a else if apart then match (← st.read a) with
        | .own _ l => (l.foldl St.loses st).write a .none
        | .mark .. => st.write a .none
        | _ => .ok st else .ok st
      done st ρ
    | .check a n le sure => do
      let (a, st) ← a.eval st ρ; let (n, st) ← n.eval st ρ
      if 0 ≤ a ∧ a + (if le then 0 else 1) ≤ n then done st ρ else if sure && !st.small then .bad .outside else .stop
    | .size x n => do
      let (n, st) ← n.eval st ρ
      match ← st.var ρ x with
      | .ref o w wr (some (i, k)) born node => if 0 ≤ n ∧ n ≤ k then do done (← st.write { o := ← ρ.obj x } (.ref o w wr (some (i, n.toNat)) born node)) ρ else if st.small then done st ρ else .stop
      | .none => .bad .empty
      | _ => .bad .shape
    | .call r f args => do
      let (l, st) ← args.foldlM (fun (l, st) x => do let (v, st) ← st.hand ρ x (pr.solo k x); .ok (l ++ [v], st)) (([] : List Val), st)
      let (j, vars) ← match f with
        | .fn j => .ok (j, [])
        | .val x => do match ← st.var ρ x with | .code j vars => .ok (j, vars) | .none => .bad .empty | _ => .bad .shape
      let (v, st) ← rest (.call j l vars) st
      let (st, ρ) ← set st ρ r v
      done st ρ
    | .drop x => do done (← rest (.vars [(x, true)] ρ) st).2 ρ
    | .end_ l | .turn l | .fail l => do let (_, st) ← rest (.vars e.gone ρ) st; on (ρ.ends st l) ρ
    | .ret x => do
      let (v, st) ← match x with | some x => st.hand ρ x (pr.solo k x) | _ => .ok (.int 0, st)
      let (_, st) ← rest (.vars e.gone ρ) st
      -- its own variables end; those outside of a closure do not
      .ok (v, ρ.ends st ((pr.funs[k]?).elim [] (·.mine)))
/-- **The machine.** Gives a result and what memory is like then; it stops when the steps are used up. -/
def run (pr : Prog) : Nat → Rest
  | 0 => fun _ _ => .stop
  | n + 1 => step pr (run pr n) n
/-- Runs function `k` with nothing. -/
def Prog.go (pr : Prog) (steps k : Nat) (orc : List Nat) (small : Bool := false) : Got (Val × St) := run pr steps (.call k [] []) { objs := pr.globs.map fun v => { val := v }, orc := orc, small := small }
/-- **What is to be proven**: a program that the rules take does not break, whatever comes in. -/
def Right (pr : Prog) (k : Nat) : Prop := ∀ steps orc w, pr.go steps k orc ≠ .bad w
end Ku.Base
