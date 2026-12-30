/-!
# A small core of ku: types, statements, what they do

This is not the specification of ku. It is a small model of only the dangerous parts of its rules for borrowing.
What it leaves out is in `README.md`.

- An array, a list or a set of nodes is one place; its elements are not told apart.
- A condition on integers may go either way (`choice`); `orc` decides which.
- Broken (`bad`) is any of these:
  1. a name for what is inside an enum is used after that enum was written over;
  2. the place of a local variable that is gone is used;
  3. an expression has the wrong type (what passes the check never does that either).
-/
namespace Ku

/-! ## Types -/
/-- An enum with values, a struct (or array), a slice, a number. The types inside are given by number.
    An enum of numbers alone counts as `num`: taken for another variant it still makes no address. -/
inductive TyDef
  | num
  | struct (parts : List Nat)
  /-- the values of all variants, one behind the other -/
  | enum (parts : List Nat)
  | slice (elem : Nat)
  deriving Repr, DecidableEq

structure Types where
  defs : List TyDef

namespace Types
variable (T : Types)
def n : Nat := T.defs.length
def parts (t : Nat) : List Nat :=
  match T.defs[t]? with
  | some (.struct p) => p
  | some (.enum p) => p
  | _ => []
def isEnum (t : Nat) : Bool :=
  match T.defs[t]? with
  | some (.enum _) => true
  | _ => false
def elem (t : Nat) : Option Nat :=
  match T.defs[t]? with
  | some (.slice u) => some u
  | _ => none
def hasF : Nat → Nat → Nat → Bool
  | 0, t, u => t == u
  | k+1, t, u => t == u || (T.parts t).any fun p => hasF k p u
/-- There is a `u` in a value of type `t` (or it is one). What a slice leads to does not count. -/
def has (t u : Nat) : Bool :=
  t == u || (decide (t < T.n) && decide (u < T.n) && T.hasF T.n t u)
/-- There is an enum with values in it. -/
def turns (t : Nat) : Bool := (List.range T.n).any fun e => T.isEnum e && T.has t e
def deepF : Nat → Nat → Bool
  | 0, _ => false
  | k+1, t => (List.range T.n).any fun s => T.has t s &&
      match T.elem s with
      | some u => T.turns u || deepF k u
      | none => false
/-- Following the slices in it leads to an enum with values. -/
def deep (t : Nat) : Bool := T.deepF T.n t
def nf (t : Nat) : Bool := T.turns t || T.deep t
/-- The tables above agree with following the types. Found out by running it. -/
def good : Bool :=
  (List.range T.n).all fun t =>
    ((T.parts t).all fun u => decide (u < T.n) &&
      (!T.deep u || T.deep t) &&
      (List.range T.n).all fun w => !T.has u w || T.has t w) &&
    ((List.range T.n).all fun s => !T.has t s ||
      match T.elem s with
      | some u => !T.nf u || T.deep t
      | none => true)
def walk (t : Nat) : List Nat → Option Nat
  | [] => some t
  | i :: r => match (T.parts t)[i]? with
    | some u => walk u r
    | none => none
end Types

/-! ## Places and values -/
inductive Base
  | g (n : Nat)
  | l (id : Nat)
  deriving DecidableEq, Repr
structure Loc where
  base : Base
  path : List Nat
  deriving DecidableEq, Repr
/-- `a` is `b`, or a place that has `b` in it. -/
def Loc.Le (a b : Loc) : Prop := a.base = b.base ∧ a.path <+: b.path
instance (a b : Loc) : Decidable (Loc.Le a b) := inferInstanceAs (Decidable (_ ∧ _))
def Loc.sub (a : Loc) (i : Nat) : Loc := ⟨a.base, a.path ++ [i]⟩
/-- An address. `guards` are the enums it goes through, with their versions then: a mark of the model, not in the machine. -/
structure Ptr where
  loc : Loc
  guards : List (Loc × Nat)
  deriving Repr

/-! ## Statements -/
/-- A variable is given by its number, counted from the start of the function. -/
inductive Opd
  | glob (g : Nat)
  | var (p : Nat)
  | fld (o : Opd) (i : Nat)
  deriving Repr, DecidableEq
/-- Marks a place that a check may overlook. It does not change what happens. -/
inductive Why
  | drop
  | table
  deriving Repr, DecidableEq
mutual
inductive Stmt
  | skip
  | seq (a b : Stmt)
  | choice (a b : Stmt)
  | loop (s : Stmt)
  /-- `{ var x: T  s }` -/
  | place (t : Nat) (s : Stmt)
  /-- a name for an address: `let y = x[..]` -/
  | alias (o : Opd) (s : Stmt)
  /-- reads a slice that was stored: `let y = v`. Nothing happens if there is none. -/
  | load (o : Opd) (s : Stmt)
  /-- `if let V(&mut y) = o { s }`. `i` is the number of the value. -/
  | name (o : Opd) (i : Nat) (s : Stmt)
  /-- reads and writes what it leads to -/
  | use (o : Opd)
  /-- writes over all of it: an enum may become another variant -/
  | write (o : Opd)
  /-- stores a slice: `v = x[..]` -/
  | store (dst src : Opd)
  | call (f : Nat) (a : Args)
  /-- calls a `&fn` that came as a parameter -/
  | callv (p : Nat) (a : Args)
  | hid (w : Why) (s : Stmt)
inductive Args
  | nil
  | view (o : Opd) (r : Args)
  /-- lends on a `&fn` that came as a parameter -/
  | fwd (p : Nat) (r : Args)
  /-- a closure; it sees the variables outside by their numbers -/
  | clo (body : Stmt) (r : Args)
end
inductive PTy
  /-- a place that is lent, or a slice; the type of what it leads to -/
  | view (t : Nat)
  /-- `&fn`; the types of its parameters are in `Prog.sigs` -/
  | fn (k : Nat)
  deriving Repr, DecidableEq
structure Fun where
  params : List PTy
  body : Stmt
structure Prog where
  types : Types
  globals : List Nat
  sigs : List (List PTy)
  funs : List Fun
def Prog.gty (pr : Prog) (g : Nat) : Option Nat := pr.globals[g]?
def Prog.sig (pr : Prog) (k : Nat) : List PTy := pr.sigs.getD k []

/-! ## What happens -/
inductive Val
  | place (id : Nat)
  | ptr (p : Ptr)
  | clo (env : List Val) (body : Stmt)
structure State where
  /-- the version of a place; writing over it adds one -/
  gen : Loc → Nat
  cell : Loc → Option Ptr
  live : Nat → Bool
  tyL : Nat → Nat
  /-- for the proof only: the local variables that could be seen when it was made. Nothing uses it. -/
  lex : Nat → List Nat
  next : Nat
  orc : List Bool
inductive Res
  | ok (s : State)
  | bad
  | out
def Res.bind : Res → (State → Res) → Res
  | .ok s, f => f s
  | .bad, _ => .bad
  | .out, _ => .out
def Res.isBad : Res → Bool
  | .bad => true
  | _ => false
def Res.isOk : Res → Bool
  | .ok _ => true
  | _ => false

def places (ρ : List Val) : List Nat :=
  ρ.filterMap fun | .place id => some id | _ => none
def evalO (ρ : List Val) : Opd → Option Ptr
  | .glob g => some ⟨⟨.g g, []⟩, []⟩
  | .var p => match ρ[p]? with
    | some (.place id) => some ⟨⟨.l id, []⟩, []⟩
    | some (.ptr q) => some q
    | _ => none
  | .fld o i => match evalO ρ o with
    | some q => some ⟨q.loc.sub i, q.guards⟩
    | none => none
def evalA (ρ : List Val) : Args → Option (List Val)
  | .nil => some []
  | .view o r => match evalO ρ o, evalA ρ r with
    | some q, some vs => some (.ptr q :: vs)
    | _, _ => none
  | .fwd p r => match ρ[p]?, evalA ρ r with
    | some (.clo e b), some vs => some (.clo e b :: vs)
    | _, _ => none
  | .clo b r => match evalA ρ r with
    | some vs => some (.clo ρ b :: vs)
    | none => none
def State.liveB (st : State) : Base → Bool
  | .g _ => true
  | .l id => st.live id
def State.valid (st : State) (q : Ptr) : Bool :=
  st.liveB q.loc.base && q.guards.all fun g => st.gen g.1 == g.2
def State.write (st : State) (w : Loc) : State :=
  { st with
    gen := fun x => if Loc.Le w x then st.gen x + 1 else st.gen x
    cell := fun x => if Loc.Le w x then none else st.cell x }
def State.put (st : State) (w : Loc) (q : Ptr) : State :=
  { st with cell := fun x => if x = w then some q else st.cell x }
def State.alloc (st : State) (t : Nat) (lx : List Nat) : State :=
  { st with
    live := fun i => if i = st.next then true else st.live i
    tyL := fun i => if i = st.next then t else st.tyL i
    lex := fun i => if i = st.next then lx else st.lex i
    next := st.next + 1 }
def State.kill (st : State) (id : Nat) : State :=
  { st with live := fun i => if i = id then false else st.live i }
def State.coin (st : State) : Bool × State :=
  match st.orc with
  | [] => (false, st)
  | b :: r => (b, { st with orc := r })

/-- Looks at the address first, then does it. -/
def withPtr (ρ : List Val) (st : State) (o : Opd) (f : Ptr → Res) : Res :=
  match evalO ρ o with
  | some q => if st.valid q then f q else .bad
  | none => .bad

/-- Runs for at most `n` steps; `out` when they are not enough. -/
def run (pr : Prog) : Nat → List Val → Stmt → State → Res
  | 0, _, _, _ => .out
  | n+1, ρ, s, st => match s with
    | .skip => .ok st
    | .seq a b => (run pr n ρ a st).bind (run pr n ρ b)
    | .choice a b => if st.coin.1 then run pr n ρ a st.coin.2 else run pr n ρ b st.coin.2
    | .loop a => if st.coin.1 then (run pr n ρ a st.coin.2).bind (run pr n ρ (.loop a)) else .ok st.coin.2
    | .place t a =>
      (run pr n (ρ ++ [.place st.next]) a (st.alloc t (places ρ))).bind fun s => .ok (s.kill st.next)
    | .alias o a => match evalO ρ o with
      | some q => run pr n (ρ ++ [.ptr q]) a st
      | none => .bad
    | .load o a => withPtr ρ st o fun q => match st.cell q.loc with
      | some c => run pr n (ρ ++ [.ptr c]) a st
      | none => .ok st
    | .name o i a => withPtr ρ st o fun q =>
      run pr n (ρ ++ [.ptr ⟨q.loc.sub i, (q.loc, st.gen q.loc) :: q.guards⟩]) a st
    | .use o => withPtr ρ st o fun _ => .ok st
    | .write o => withPtr ρ st o fun q => .ok (st.write q.loc)
    | .store d s => withPtr ρ st d fun q => match evalO ρ s with
      | some c => .ok (st.put q.loc c)
      | none => .bad
    | .call f a => match pr.funs[f]?, evalA ρ a with
      | some fn, some vs => run pr n vs fn.body st
      | _, _ => .bad
    | .callv p a => match ρ[p]?, evalA ρ a with
      | some (.clo e b), some vs => run pr n (e ++ vs) b st
      | _, _ => .bad
    | .hid _ a => run pr n ρ a st

def init (orc : List Bool) : State :=
  { gen := fun _ => 0, cell := fun _ => none, live := fun _ => false
    tyL := fun _ => 0, lex := fun _ => [], next := 0, orc }
end Ku
