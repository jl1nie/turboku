/-!
# Values with one owner: core and check

- A value with an owner has a number. `alive` says whether it is there; `drop` ends it.
- To give a value away copies its bits: the variable still has the number. That is what makes it
  possible to drop a value twice, so the model has it too.
- Broken (`bad`) is to drop or to look at a value that has ended.
- `plan` is the check and the compiler in one: it refuses, or gives the code with the drops in it.
  What each variable holds is known from the text alone, nothing is remembered at run time.
-/
namespace Ku.Own
set_option autoImplicit false

/-- What is known of a variable: its value was given away or never came (`gone`), or it is there
(`held`). Whether a value is one like `None`, with nothing to drop, only its drop looks. -/
inductive Bits | gone | held
  deriving DecidableEq, Repr
abbrev Abs := Nat → Bits
def Abs.set (A : Abs) (x : Nat) (b : Bits) : Abs := fun v => if v = x then b else A v

inductive Stmt
  | skip
  | seq (a b : Stmt)
  /-- `if`, `match` -/
  | choice (a b : Stmt)
  /-- `{ var x ..  s }` -/
  | block (x : Nat) (s : Stmt)
  /-- `I`: what holds at the start of every turn. `E`: what holds behind the loop. -/
  | loop (I E : Abs) (s : Stmt)
  | brk
  | cont
  | ret
  /-- `x = make()` -/
  | new (x : Nat)
  /-- `x = None` -/
  | clear (x : Nat)
  /-- `x = y`, and `let x = y` -/
  | move (x y : Nat)
  /-- `eat(x)`: the one that is called drops it -/
  | eat (x : Nat)
  /-- `see(&x)` -/
  | look (x : Nat)
  /-- `fill(&x)`, by `&mut`: what is called puts a new value there -/
  | fill (x : Nat)
  /-- `y = replace(x, y)` -/
  | swap (x y : Nat)
  /-- `see(&x, { s; .. })`: x is lent, then s happens, then the call looks at it -/
  | lent (x : Nat) (s : Stmt)

/-- What runs. -/
inductive Code
  | skip
  | seq (a b : Code)
  | choice (a b : Code)
  | loop (s : Code)
  | brk
  | cont
  | ret
  | make (x : Nat)
  | none (x : Nat)
  | copy (x y : Nat)
  | swap (x y : Nat)
  | drop (x : Nat)
  | look (x : Nat)

/-! ## What happens -/
structure State where
  cell : Nat → Option Nat
  alive : Nat → Bool
  /-- numbers from here on are not used yet -/
  next : Nat
def State.put (σ : State) (x : Nat) (v : Option Nat) : State := { σ with cell := fun u => if u = x then v else σ.cell u }
def State.fresh (σ : State) (x : Nat) : State :=
  { cell := fun u => if u = x then some σ.next else σ.cell u, alive := fun i => if i = σ.next then true else σ.alive i, next := σ.next + 1 }
def State.kill (σ : State) (i : Nat) : State := { σ with alive := fun j => if j = i then false else σ.alive j }
inductive Out | done | brk | cont | ret | bad
  deriving DecidableEq
inductive Run : Code → State → Out → State → Prop
  | skip {σ} : Run .skip σ .done σ
  | seq {a b σ τ ρ o} : Run a σ .done τ → Run b τ o ρ → Run (.seq a b) σ o ρ
  | stop {a b σ τ o} : Run a σ o τ → o ≠ .done → Run (.seq a b) σ o τ
  | left {a b σ τ o} : Run a σ o τ → Run (.choice a b) σ o τ
  | right {a b σ τ o} : Run b σ o τ → Run (.choice a b) σ o τ
  | turn {s σ τ ρ o o'} : Run s σ o τ → o = .done ∨ o = .cont → Run (.loop s) τ o' ρ → Run (.loop s) σ o' ρ
  | left_by_brk {s σ τ} : Run s σ .brk τ → Run (.loop s) σ .done τ
  | left_by_ret {s σ τ} : Run s σ .ret τ → Run (.loop s) σ .ret τ
  | broken {s σ τ} : Run s σ .bad τ → Run (.loop s) σ .bad τ
  | brk {σ} : Run .brk σ .brk σ
  | cont {σ} : Run .cont σ .cont σ
  | ret {σ} : Run .ret σ .ret σ
  | make {x σ} : Run (.make x) σ .done (σ.fresh x)
  | none {x σ} : Run (.none x) σ .done (σ.put x .none)
  | copy {x y σ} : Run (.copy x y) σ .done (σ.put x (σ.cell y))
  | swap {x y σ} : Run (.swap x y) σ .done ((σ.put x (σ.cell y)).put y (σ.cell x))
  | drop_none {x σ} : σ.cell x = Option.none → Run (.drop x) σ .done σ
  | drop {x i σ} : σ.cell x = some i → σ.alive i = true → Run (.drop x) σ .done (σ.kill i)
  | drop_bad {x i σ} : σ.cell x = some i → σ.alive i = false → Run (.drop x) σ .bad σ
  | look {x σ} : (∀ i, σ.cell x = some i → σ.alive i = true) → Run (.look x) σ .done σ
  | look_bad {x i σ} : σ.cell x = some i → σ.alive i = false → Run (.look x) σ .bad σ

/-! ## The check -/
structure Ctx where
  /-- the variables of the loop at hand, the last one first -/
  inner : List Nat
  /-- those from outside of it -/
  outer : List Nat
  /-- what the loop at hand says; `none` outside of any -/
  turn : Option (Abs × Abs)
def Ctx.live (c : Ctx) : List Nat := c.inner ++ c.outer

/-- What to do with one variable so that `b` holds where `a` does. Nothing makes a value come back. -/
def conv (x : Nat) : Bits → Bits → Option Code
  | .held, .gone => some (.drop x)
  | a, b => if a = b then some .skip else none
def convs (A B : Abs) : List Nat → Option Code
  | [] => some .skip
  | x :: l => do some (.seq (← conv x (A x) (B x)) (← convs A B l))
/-- All of these end, the last one first. -/
def ends (A : Abs) : List Nat → Code
  | [] => .skip
  | x :: l => .seq (if A x = .held then .drop x else .skip) (ends A l)
def join : Bits → Bits → Bits
  | .gone, _ => .gone
  | _, .gone => .gone
  | .held, .held => .held
def free (A : Abs) (x : Nat) : Code := if A x = .held then .drop x else .skip

/-- The code, and what holds behind it; `none` when nothing gets there. -/
def plan : Stmt → Ctx → Abs → Option (Code × Option Abs)
  | .skip, _, A => some (.skip, some A)
  | .seq a b, c, A => do
    let (k, r) ← plan a c A
    match r with
    | none => some (k, none)
    | some B => do
      let (k', r') ← plan b c B
      some (.seq k k', r')
  | .choice a b, c, A => do
    let (k, r) ← plan a c A
    let (k', r') ← plan b c A
    match r, r' with
    | some B, some B' => do
      let M : Abs := fun v => join (B v) (B' v)
      some (.choice (.seq k (← convs B M c.live.reverse)) (.seq k' (← convs B' M c.live.reverse)), some M)
    | some B, none => some (.choice k k', some B)
    | none, r' => some (.choice k k', r')
  | .block x s, c, A =>
    if x ∈ c.live then none else do
      let (k, r) ← plan s { c with inner := x :: c.inner } (A.set x .gone)
      match r with
      | none => some (k, none)
      | some B => some (.seq k (free B x), some (B.set x .gone))
  | .loop I E s, c, A => do
    let start ← convs A I c.live
    let (k, r) ← plan s { inner := [], outer := c.live, turn := some (I, E) } I
    match r with
    | none => some (.seq start (.loop k), some E)
    | some B => some (.seq start (.loop (.seq k (← convs B I c.live))), some E)
  | .brk, c, A => do
    let (_, E) ← c.turn
    some (.seq (ends A c.inner) (.seq (← convs A E c.outer) .brk), none)
  | .cont, c, A => do
    let (I, _) ← c.turn
    some (.seq (ends A c.inner) (.seq (← convs A I c.outer) .cont), none)
  | .ret, c, A => some (.seq (ends A c.live) .ret, none)
  | .new x, c, A => if x ∈ c.live then some (.seq (free A x) (.make x), some (A.set x .held)) else none
  | .clear x, c, A => if x ∈ c.live then some (.seq (free A x) (.none x), some (A.set x .held)) else none
  | .move x y, c, A =>
    if x ∈ c.live ∧ y ∈ c.live ∧ x ≠ y ∧ A y ≠ .gone then some (.seq (free A x) (.copy x y), some ((A.set x (A y)).set y .gone)) else none
  | .eat x, c, A => if x ∈ c.live ∧ A x ≠ .gone then some (free A x, some (A.set x .gone)) else none
  | .look x, c, A => if x ∈ c.live ∧ A x ≠ .gone then some (.look x, some A) else none
  | .fill x, c, A => if x ∈ c.live ∧ A x ≠ .gone then some (.seq (free A x) (.make x), some (A.set x .held)) else none
  | .swap x y, c, A =>
    if x ∈ c.live ∧ y ∈ c.live ∧ x ≠ y ∧ A x ≠ .gone ∧ A y ≠ .gone then some (.swap x y, some ((A.set x (A y)).set y (A x))) else none
  | .lent x s, c, A =>
    if x ∈ c.live ∧ A x ≠ .gone then do
      let (k, r) ← plan s c A
      match r with
      | none => some (k, none)
      -- Not before `s`: a block behind it may have given x away.
      | some B => if B x ≠ .gone then some (.seq k (.look x), some B) else none
    else none

/-- A function: `ps` are what it took by value. -/
def check (ps : List Nat) (s : Stmt) : Option Code :=
  if ps.Nodup then
    (plan (.seq s .ret) { inner := ps, outer := [], turn := none } (fun _ => .held)).map (·.1)
  else none
end Ku.Own
