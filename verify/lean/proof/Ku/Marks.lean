/-!
# Marks: memory that goes back while a `Shared` is still there

`let m = arena.mark(&mut a)`: when `m` ends, what was made since then is given back, and its place is used
again. `Refs` has marks that are blocks. Here a mark is a value in a variable: it can be given back early
(`back(m)`), let stay (`stay(m)`), put anew (`m = mark()`), and it ends with its block, at a `break` and
where only one of two ways has given it away.

- A variable with a `Shared` remembers the marks that were held when it got it.
- When a mark ends, all variables that remember it are gone; to use one of them is refused.
- `old`: only the marks of the first 8 places of a function are remembered. That lets something through.
  Now a function with more places is refused.
-/
namespace Ku.Marks
set_option autoImplicit false

/-- What is known: which marks are held, and for each `Shared` with which marks it goes (`none`: it is gone). -/
structure Abs where
  held : Nat → Bool
  dep : Nat → Option (Nat → Bool)

inductive Stmt
  | skip
  | seq (a b : Stmt)
  | choice (a b : Stmt)
  /-- `{ var m ..  s }` -/
  | scope (m : Nat) (s : Stmt)
  /-- `I`: what holds in front of every turn, `E`: behind the loop -/
  | loop (I E : Abs) (s : Stmt)
  /-- `break` or, with `false`, `continue`. A `return` is a `break` out of a loop around the whole function. -/
  | leave (b : Bool)
  /-- `m = mark()` -/
  | mark (m : Nat)
  /-- `back(m)`: whoever gets it lets it end -/
  | back (m : Nat)
  /-- `stay(m)` -/
  | stay (m : Nat)
  /-- `x = new Node(y)` -/
  | new (x y : Nat)
  | copy (x y : Nat)
  /-- `x = y.next`, if there is one -/
  | next (x y : Nat)
  | use (x : Nat)

/-- What runs. -/
inductive Code
  | skip
  | seq (a b : Code)
  | choice (a b : Code)
  | loop (s : Code)
  | leave (b : Bool)
  | take (m : Nat)
  /-- the new mark is made first, then the old one ends -/
  | anew (m : Nat)
  | kill (m : Nat)
  | new (x y : Nat)
  | copy (x y : Nat)
  | next (x y : Nat)
  | use (x : Nat)

structure State where
  /-- the next free place of the arena -/
  top : Nat
  /-- how many nodes there were; each has a number -/
  many : Nat
  place : Nat → Nat
  live : Nat → Bool
  child : Nat → Option Nat
  var : Nat → Nat
  was : Nat → Nat
def State.back (σ : State) (w : Nat) : State := { σ with top := w, live := fun i => σ.live i && decide (σ.place i < w) }
def State.make (σ : State) (x y : Nat) : State :=
  { σ with top := σ.top + 1, many := σ.many + 1, place := fun i => if i = σ.many then σ.top else σ.place i, live := fun i => if i = σ.many then true else σ.live i,
           child := fun i => if i = σ.many then some (σ.var y) else σ.child i, var := fun v => if v = x then σ.many else σ.var v }
def State.put (σ : State) (x i : Nat) : State := { σ with var := fun v => if v = x then i else σ.var v }
def State.set (σ : State) (m w : Nat) : State := { σ with was := fun n => if n = m then w else σ.was n }
inductive Out | done | leave (b : Bool) | bad
  deriving DecidableEq
inductive Run : Code → State → Out → State → Prop
  | skip {σ} : Run .skip σ .done σ
  | seq {a b σ τ ρ o} : Run a σ .done τ → Run b τ o ρ → Run (.seq a b) σ o ρ
  | stop {a b σ τ o} : Run a σ o τ → o ≠ .done → Run (.seq a b) σ o τ
  | left {a b σ τ o} : Run a σ o τ → Run (.choice a b) σ o τ
  | right {a b σ τ o} : Run b σ o τ → Run (.choice a b) σ o τ
  | turn {s σ τ ρ o} : Run s σ .done τ → Run (.loop s) τ o ρ → Run (.loop s) σ o ρ
  | again {s σ τ ρ o} : Run s σ (.leave false) τ → Run (.loop s) τ o ρ → Run (.loop s) σ o ρ
  | left_by_brk {s σ τ} : Run s σ (.leave true) τ → Run (.loop s) σ .done τ
  | broken {s σ τ} : Run s σ .bad τ → Run (.loop s) σ .bad τ
  | leave {b σ} : Run (.leave b) σ (.leave b) σ
  | take {m σ} : Run (.take m) σ .done (σ.set m σ.top)
  | anew {m σ} : Run (.anew m) σ .done ((σ.back (σ.was m)).set m σ.top)
  | kill {m σ} : Run (.kill m) σ .done (σ.back (σ.was m))
  | new {x y σ} : Run (.new x y) σ .done (σ.make x y)
  | copy {x y σ} : Run (.copy x y) σ .done (σ.put x (σ.var y))
  | next {x y i σ} : σ.live (σ.var y) = true → σ.child (σ.var y) = some i → Run (.next x y) σ .done (σ.put x i)
  | next_none {x y σ} : σ.live (σ.var y) = true → σ.child (σ.var y) = none → Run (.next x y) σ .done (σ.put x (σ.var y))
  | next_bad {x y σ} : σ.live (σ.var y) = false → Run (.next x y) σ .bad σ
  | use {x σ} : σ.live (σ.var x) = true → Run (.use x) σ .done σ
  | use_bad {x σ} : σ.live (σ.var x) = false → Run (.use x) σ .bad σ

/-! ## The check -/
def Abs.kill (A : Abs) (m : Nat) : Abs :=
  { held := fun n => if n = m then false else A.held n
    dep := fun x => match A.dep x with
      | some S => if S m then none else some S
      | none => none }
/-- m is no mark any more, and nothing went with it. -/
def Abs.free (A : Abs) (m : Nat) : Abs :=
  { held := fun n => if n = m then false else A.held n, dep := fun x => (A.dep x).map fun S n => if n = m then false else S n }
def Abs.take (A : Abs) (m : Nat) : Abs := { A with held := fun n => if n = m then true else A.held n }
def Abs.put (A : Abs) (x : Nat) (d : Option (Nat → Bool)) : Abs := { A with dep := fun v => if v = x then d else A.dep v }
/-- Those of `l` that are not held in `B` end. -/
def kills (B : Nat → Bool) : List Nat → Abs → Code × Abs
  | [], A => (.skip, A)
  | m :: l, A => if A.held m && !B m then ((.seq (.kill m) (kills B l (A.kill m)).1), (kills B l (A.kill m)).2) else kills B l A
def sub1 (ms : List Nat) : Option (Nat → Bool) → Option (Nat → Bool) → Bool
  | _, none => true
  | none, some _ => false
  | some S, some S' => ms.all fun m => !S m || S' m
/-- `B` says no more than `A`. -/
def sub (ns ms : List Nat) (A B : Abs) : Bool := (ms.all fun m => A.held m == B.held m) && ns.all fun x => sub1 ms (A.dep x) (B.dep x)
def conv (ns ms : List Nat) (A B : Abs) : Option Code := if sub ns ms (kills B.held ms A).2 B then some (kills B.held ms A).1 else none
def join1 : Option (Nat → Bool) → Option (Nat → Bool) → Option (Nat → Bool)
  | some S, some S' => some fun m => S m || S' m
  | _, _ => none
/-- Where two ways meet: held is what both still have, and what the others end there is gone. -/
def meet (ms : List Nat) (A B : Abs) : Abs :=
  let A' := (kills B.held ms A).2; let B' := (kills A.held ms B).2
  { held := fun m => A.held m && B.held m, dep := fun x => join1 (A'.dep x) (B'.dep x) }

structure Ctx where
  /-- marks declared inside of the loop at hand, and outside of it -/
  inner : List Nat
  outer : List Nat
  /-- what has to hold behind the loop (`true`) and in front of its next turn -/
  turn : Option (Bool → Abs)
def Ctx.live (c : Ctx) : List Nat := c.inner ++ c.outer
section
variable (ns : List Nat) (seen : Nat → Bool)
/-- The code with the ends of the marks in it, and what holds behind it. -/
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
      let q ← conv ns c.live B (meet c.live B B')
      let q' ← conv ns c.live B' (meet c.live B B')
      some (.choice (.seq k q) (.seq k' q'), some (meet c.live B B'))
    | some B, none => some (.choice k k', some B)
    | none, r' => some (.choice k k', r')
  | .scope m s, c, A => if m ∈ c.live then none else do
      let (k, r) ← plan s { c with inner := m :: c.inner } (A.free m)
      match r with
      | none => some (k, none)
      | some B => some (.seq k (if B.held m then .kill m else .skip), some (if B.held m then B.kill m else B))
  | .loop I E s, c, A => do
    let q ← conv ns c.live A I
    let (k, r) ← plan s { inner := [], outer := c.live, turn := some fun b => if b then E else I } I
    match r with
    | none => some (.seq q (.loop k), some E)
    | some B => do
      let q' ← conv ns c.live B I
      some (.seq q (.loop (.seq k q')), some E)
  | .leave b, c, A => do
    let E ← c.turn
    let q ← conv ns c.outer (kills (fun _ => false) c.inner A).2 (E b)
    some (.seq (kills (fun _ => false) c.inner A).1 (.seq q (.leave b)), none)
  | .mark m, c, A => if m ∈ c.live then
      if A.held m then some (.anew m, some ((A.kill m).take m)) else some (.take m, some ((A.free m).take m)) else none
  | .back m, c, A => if m ∈ c.live ∧ A.held m = true then some (.kill m, some (A.kill m)) else none
  | .stay m, c, A => if m ∈ c.live ∧ A.held m = true then some (.skip, some (A.free m)) else none
  | .new x y, _, A => if y ∈ ns ∧ (A.dep y).isSome then some (.new x y, some (A.put x (some fun m => A.held m && seen m))) else none
  | .copy x y, _, A => if y ∈ ns ∧ (A.dep y).isSome then some (.copy x y, some (A.put x (A.dep y))) else none
  | .next x y, _, A => if y ∈ ns ∧ (A.dep y).isSome then some (.next x y, some (A.put x (some fun m => A.held m && seen m))) else none
  | .use x, _, A => if x ∈ ns ∧ (A.dep x).isSome then some (.use x, some A) else none
end

/-! ## It is right -/
structure Inv (ns ms : List Nat) (A : Abs) (σ : State) : Prop where
  below : ∀ i, σ.live i = true → σ.place i < σ.top ∧ i < σ.many
  child : ∀ i j, σ.live i = true → σ.child i = some j → σ.live j = true ∧ σ.place j < σ.place i
  vars : ∀ x ∈ ns, ∀ S, A.dep x = some S → σ.live (σ.var x) = true ∧ ∀ m ∈ ms, A.held m = true → S m = false → σ.place (σ.var x) < σ.was m

variable {ns : List Nat}
theorem Inv.less {ms ms' A σ} (h : Inv ns ms A σ) (s : ∀ m ∈ ms', m ∈ ms) : Inv ns ms' A σ :=
  ⟨h.below, h.child, fun x n S d => ⟨(h.vars x n S d).1, fun m l => (h.vars x n S d).2 m (s m l)⟩⟩

theorem back_inv {ms A σ m w} (h : Inv ns ms A σ) (l : m ∈ ms) (t : A.held m = true) (e : w = σ.was m) : Inv ns ms (A.kill m) (σ.back w) := by
  subst e
  refine ⟨fun i li => ?_, fun i j li c => ?_, fun x n S d => ?_⟩
  · simp only [State.back, Bool.and_eq_true, decide_eq_true_eq] at li ⊢; exact ⟨li.2, (h.below i li.1).2⟩
  · simp only [State.back, Bool.and_eq_true, decide_eq_true_eq] at li c ⊢
    obtain ⟨a, b⟩ := h.child i j li.1 c; exact ⟨⟨a, by omega⟩, b⟩
  · simp only [Abs.kill] at d; split at d
    · rename_i S' e
      split at d
      · cases d
      · rename_i f
        cases d
        obtain ⟨a, b⟩ := h.vars x n S e
        have f : S m = false := by simpa using f
        refine ⟨by simp only [State.back, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨a, b m l t f⟩, fun m' l' t' f' => ?_⟩
        simp only [Abs.kill] at t'; split at t'
        · cases t'
        · exact b m' l' t' f'
    · cases d

theorem kills_ok {ms B} : ∀ {l A σ o τ}, Inv ns ms A σ → (∀ m ∈ l, m ∈ ms) → Run (kills B l A).1 σ o τ → o = .done ∧ Inv ns ms (kills B l A).2 τ
  | [], A, σ, o, τ, h, _, r => by simp only [kills] at r ⊢; cases r; exact ⟨rfl, h⟩
  | m :: l, A, σ, o, τ, h, s, r => by
    simp only [kills] at r ⊢; split at r
    · rename_i c
      simp only [c, ite_true]
      have c : A.held m = true := by simp at c; exact c.1
      cases r with
      | seq a b => cases a; exact kills_ok (back_inv h (s m (by simp)) c rfl) (fun n k => s n (by simp [k])) b
      | stop a n => cases a; exact absurd rfl n
    · rename_i c
      simp only [c]; exact kills_ok h (fun n k => s n (by simp [k])) r

theorem sub_inv {ms A B σ} (h : Inv ns ms A σ) (s : sub ns ms A B = true) : Inv ns ms B σ := by
  simp only [sub, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at s
  refine ⟨h.below, h.child, fun x n S d => ?_⟩
  have q := s.2 x n; rw [d] at q
  cases e : A.dep x with
  | none => rw [e] at q; simp [sub1] at q
  | some S' =>
    rw [e] at q
    obtain ⟨a, b⟩ := h.vars x n S' e
    refine ⟨a, fun m l t f => b m l (by rw [s.1 m l]; exact t) ?_⟩
    have := (List.all_eq_true.1 q) m l
    simpa [f] using this

theorem conv_ok {ms A B k σ o τ} (e : conv ns ms A B = some k) (h : Inv ns ms A σ) (r : Run k σ o τ) : o = .done ∧ Inv ns ms B τ := by
  simp only [conv] at e; split at e
  · rename_i s
    cases e; obtain ⟨a, b⟩ := kills_ok h (fun _ m => m) r; exact ⟨a, sub_inv b s⟩
  · cases e

theorem free_inv {ms A σ m} (h : Inv ns ms A σ) : Inv ns (m :: ms) (A.free m) σ := by
  refine ⟨h.below, h.child, fun x n S d => ?_⟩
  simp only [Abs.free, Option.map_eq_some_iff] at d
  obtain ⟨S', e, rfl⟩ := d
  obtain ⟨a, b⟩ := h.vars x n S' e
  refine ⟨a, fun m' l t f => ?_⟩
  simp only [Abs.free] at t
  by_cases q : m' = m
  · simp [q] at t
  · simp only [q, ite_false] at t f
    simp only [List.mem_cons, q, false_or] at l
    exact b m' l t f
theorem take_inv {ms A σ m w} (h : Inv ns ms A σ) (t : ∀ i, σ.live i = true → σ.place i < w) : Inv ns ms (A.take m) (σ.set m w) := by
  refine ⟨h.below, h.child, fun x n S d => ?_⟩
  obtain ⟨a, b⟩ := h.vars x n S d
  refine ⟨a, fun m' l t' f => ?_⟩
  simp only [State.set, Abs.take] at t' ⊢
  by_cases q : m' = m
  · simp only [q, ite_true]; exact t _ a
  · simp only [q, ite_false] at t' ⊢; exact b m' l t' f
theorem put_inv {ms A σ x i} (h : Inv ns ms A σ) (d : Option (Nat → Bool))
    (g : ∀ S, d = some S → σ.live i = true ∧ ∀ m ∈ ms, A.held m = true → S m = false → σ.place i < σ.was m) : Inv ns ms (A.put x d) (σ.put x i) := by
  refine ⟨h.below, h.child, fun v n S e => ?_⟩
  simp only [Abs.put, State.put] at e ⊢
  by_cases q : v = x
  · simp only [q, ite_true] at e ⊢; exact g S e
  · simp only [q, ite_false] at e ⊢; exact h.vars v n S e
theorem make_inv {ms A σ x y} (h : Inv ns ms A σ) (l : σ.live (σ.var y) = true) : Inv ns ms (A.put x (some A.held)) (σ.make x y) := by
  have old : ∀ i, σ.live i = true → i ≠ σ.many := fun i a => Nat.ne_of_lt (h.below i a).2
  refine ⟨fun i li => ?_, fun i j li c => ?_, fun v n S e => ?_⟩
  · simp only [State.make] at li ⊢
    by_cases q : i = σ.many
    · simp [q]
    · simp only [q, ite_false] at li ⊢; have := h.below i li; omega
  · simp only [State.make] at li c ⊢
    by_cases q : i = σ.many
    · simp only [q, ite_true, Option.some.injEq] at c ⊢; subst c
      simp only [old _ l, ite_false]; exact ⟨l, (h.below _ l).1⟩
    · simp only [q, ite_false] at li c ⊢
      obtain ⟨a, b⟩ := h.child i j li c
      simp only [old _ a, ite_false]; exact ⟨a, b⟩
  · simp only [Abs.put, State.make] at e ⊢
    by_cases q : v = x
    · simp only [q, ite_true, Option.some.injEq] at e ⊢; subst e
      exact ⟨trivial, fun m _ t f => by rw [t] at f; cases f⟩
    · simp only [q, ite_false] at e ⊢
      obtain ⟨a, b⟩ := h.vars v n S e
      simp only [old _ a, ite_false]; exact ⟨a, b⟩

/-- Behind `o`: nothing broke, and what was said holds. -/
def Good (ns : List Nat) (c : Ctx) (r : Option Abs) : Out → State → Prop
  | .bad, _ => False
  | .done, τ => ∃ B, r = some B ∧ Inv ns c.live B τ
  | .leave b, τ => ∃ E, c.turn = some E ∧ Inv ns c.outer (E b) τ

theorem loop_ok {c : Ctx} {I E : Abs} {k : Code} (body : ∀ {σ o τ}, Inv ns c.live I σ → Run k σ o τ → Good ns { inner := [], outer := c.live, turn := some fun b => if b then E else I } (some I) o τ) :
    ∀ {j σ o τ}, j = .loop k → Inv ns c.live I σ → Run j σ o τ → Good ns c (some E) o τ := by
  intro j σ o τ e h r
  induction r with
  | turn a _ _ ih =>
    cases e; obtain ⟨B, e, i⟩ := body h a
    cases e; exact ih rfl i
  | again a _ _ ih =>
    cases e; obtain ⟨E', e, i⟩ := body h a
    cases e; exact ih rfl i
  | left_by_brk a _ =>
    cases e; obtain ⟨E', e, i⟩ := body h a
    cases e; exact ⟨_, rfl, i⟩
  | broken a _ => cases e; exact (body h a).elim
  | _ => cases e

theorem plan_ok {seen : Nat → Bool} (all : ∀ m, seen m = true) : ∀ {s : Stmt} {c : Ctx} {A : Abs} {k r σ o τ}, plan ns seen s c A = some (k, r) → Inv ns c.live A σ → Run k σ o τ → Good ns c r o τ
  | .skip, c, A, k, r, σ, o, τ, e, h, u => by simp [plan] at e; obtain ⟨rfl, rfl⟩ := e; cases u; exact ⟨_, rfl, h⟩
  | .seq a b, c, A, k, r, σ, o, τ, e, h, u => by
    simp only [plan, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨⟨k₁, r₁⟩, e₁, e⟩ := e
    cases r₁ with
    | none =>
      simp only [Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
      exact plan_ok all e₁ h u
    | some B =>
      simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨⟨k₂, r₂⟩, e₂, rfl, rfl⟩ := e
      cases u with
      | seq u₁ u₂ => obtain ⟨_, q, i⟩ := plan_ok all e₁ h u₁; cases q; exact plan_ok all e₂ i u₂
      | stop u₁ n =>
        have := plan_ok all e₁ h u₁
        cases o with
        | done => exact absurd rfl n
        | leave => exact this
        | bad => exact this
  | .choice a b, c, A, k, r, σ, o, τ, e, h, u => by
    simp only [plan, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨⟨k₁, r₁⟩, e₁, ⟨k₂, r₂⟩, e₂, e⟩ := e
    have way : ∀ {k r B M q σ o τ}, (∀ {σ o τ}, Inv ns c.live A σ → Run k σ o τ → Good ns c r o τ) → r = some B → conv ns c.live B M = some q →
        Inv ns c.live A σ → Run (.seq k q) σ o τ → Good ns c (some M) o τ := by
      intro k r B M q σ o τ f re g h u
      subst re
      cases u with
      | seq a b => obtain ⟨_, x, i⟩ := f h a; cases x; obtain ⟨rfl, i⟩ := conv_ok g i b; exact ⟨_, rfl, i⟩
      | stop a n =>
        have := f h a
        cases o with
        | done => exact absurd rfl n
        | leave => exact this
        | bad => exact this
    cases r₁ with
    | none =>
      simp only [Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
      cases u with
      | left u =>
        have := plan_ok all e₁ h u
        cases o with
        | done => obtain ⟨_, x, _⟩ := this; cases x
        | leave => exact this
        | bad => exact this
      | right u => exact plan_ok all e₂ h u
    | some B => cases r₂ with
      | none =>
        simp only [Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
        cases u with
        | left u => exact plan_ok all e₁ h u
        | right u =>
          have := plan_ok all e₂ h u
          cases o with
          | done => obtain ⟨_, x, _⟩ := this; cases x
          | leave => exact this
          | bad => exact this
      | some B' =>
        simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨q, g, q', g', rfl, rfl⟩ := e
        cases u with
        | left u => exact way (fun i r => plan_ok all e₁ i r) rfl g h u
        | right u => exact way (fun i r => plan_ok all e₂ i r) rfl g' h u
  | .scope m s, c, A, k, r, σ, o, τ, e, h, u => by
    simp only [plan] at e; split at e
    · cases e
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
      obtain ⟨⟨k₁, r₁⟩, e₁, e⟩ := e
      have h' : Inv ns ({ c with inner := m :: c.inner } : Ctx).live (A.free m) σ := free_inv h
      have f := fun {o τ} (u : Run k₁ σ o τ) => plan_ok all e₁ h' u
      cases r₁ with
      | none =>
        simp only [Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
        have := f u
        cases o with
        | done => obtain ⟨_, x, _⟩ := this; cases x
        | leave => exact this
        | bad => exact this
      | some B =>
        simp only [Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
        cases u with
        | seq a b =>
          obtain ⟨_, x, i⟩ := f a; cases x
          split at b
          · rename_i t
            cases b
            simp only [t, ite_true]
            exact ⟨_, rfl, (back_inv i (by simp [Ctx.live]) t rfl).less fun _ l => by simp only [Ctx.live, List.cons_append, List.mem_cons] at l ⊢; exact .inr l⟩
          · rename_i t
            cases b
            simp only [t]
            exact ⟨_, rfl, i.less fun _ l => by simp only [Ctx.live, List.cons_append, List.mem_cons] at l ⊢; exact .inr l⟩
        | stop a n =>
          have := f a
          cases o with
          | done => exact absurd rfl n
          | leave => exact this
          | bad => exact this
  | .loop I E s, c, A, k, r, σ, o, τ, e, h, u => by
    simp only [plan, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨q, g, ⟨k₁, r₁⟩, e₁, e⟩ := e
    have f := fun {σ o τ} (i : Inv ns c.live I σ) (u : Run k₁ σ o τ) => plan_ok all (c := { inner := [], outer := c.live, turn := some fun b => if b then E else I }) e₁ i u
    have go : ∀ {k' σ o τ}, (∀ {σ o τ}, Inv ns c.live I σ → Run k' σ o τ → Good ns { inner := [], outer := c.live, turn := some fun b => if b then E else I } (some I) o τ) →
        Inv ns c.live A σ → Run (.seq q (.loop k')) σ o τ → Good ns c (some E) o τ := by
      intro k' σ o τ b h u
      cases u with
      | seq a l => obtain ⟨_, i⟩ := conv_ok g h a; exact loop_ok b rfl i l
      | stop a n => obtain ⟨x, _⟩ := conv_ok g h a; exact absurd x n
    cases r₁ with
    | none =>
      simp only [Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
      refine go (fun {_ o _} i u => ?_) h u
      have := f i u
      cases o with
      | done => obtain ⟨_, x, _⟩ := this; cases x
      | leave => exact this
      | bad => exact this
    | some B =>
      simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨q', g', rfl, rfl⟩ := e
      refine go (fun {_ o _} i u => ?_) h u
      cases u with
      | seq a b => obtain ⟨_, x, i⟩ := f i a; cases x; obtain ⟨rfl, i⟩ := conv_ok (ms := c.live) g' i b; exact ⟨_, rfl, i⟩
      | stop a n =>
        have := f i a
        cases o with
        | done => exact absurd rfl n
        | leave => exact this
        | bad => exact this
  | .leave b, c, A, k, r, σ, o, τ, e, h, u => by
    simp only [plan, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨E, t, q, g, rfl, rfl⟩ := e
    cases u with
    | seq a b =>
      obtain ⟨_, i⟩ := kills_ok h (fun m l => by simp [Ctx.live, l]) a
      cases b with
      | seq a b => obtain ⟨_, i⟩ := conv_ok g (i.less fun m l => by simp [Ctx.live, l]) a; cases b; exact ⟨E, t, i⟩
      | stop a n => obtain ⟨x, _⟩ := conv_ok g (i.less fun m l => by simp [Ctx.live, l]) a; exact absurd x n
    | stop a n => obtain ⟨x, _⟩ := kills_ok h (fun m l => by simp [Ctx.live, l]) a; exact absurd x n
  | .mark m, c, A, k, r, σ, o, τ, e, h, u => by
    simp only [plan] at e; split at e
    · rename_i l
      split at e
      · rename_i t
        simp only [Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
        cases u
        exact ⟨_, rfl, take_inv (back_inv h l t rfl) fun i li => by
          simp only [State.back, Bool.and_eq_true] at li; exact (h.below i li.1).1⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
        cases u
        exact ⟨_, rfl, take_inv ((free_inv h).less fun _ x => by simp [x]) fun i li => (h.below i li).1⟩
    · cases e
  | .back m, c, A, k, r, σ, o, τ, e, h, u => by
    simp only [plan] at e; split at e
    · rename_i l
      simp only [Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
      cases u; exact ⟨_, rfl, back_inv h l.1 l.2 rfl⟩
    · cases e
  | .stay m, c, A, k, r, σ, o, τ, e, h, u => by
    simp only [plan] at e; split at e
    · simp only [Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
      cases u; exact ⟨_, rfl, (free_inv h).less fun _ x => by simp [x]⟩
    · cases e
  | .new x y, c, A, k, r, σ, o, τ, e, h, u => by
    simp only [plan] at e; split at e
    · rename_i l
      simp only [Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
      obtain ⟨S, d⟩ := Option.isSome_iff_exists.1 l.2
      cases u; simp only [all, Bool.and_true]; exact ⟨_, rfl, make_inv h (h.vars y l.1 S d).1⟩
    · cases e
  | .copy x y, c, A, k, r, σ, o, τ, e, h, u => by
    simp only [plan] at e; split at e
    · rename_i l
      simp only [Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
      cases u; exact ⟨_, rfl, put_inv h _ fun S d => h.vars y l.1 S d⟩
    · cases e
  | .next x y, c, A, k, r, σ, o, τ, e, h, u => by
    simp only [plan] at e; split at e
    · rename_i l
      simp only [Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
      obtain ⟨S, d⟩ := Option.isSome_iff_exists.1 l.2
      have v := (h.vars y l.1 S d).1
      simp only [all, Bool.and_true]
      cases u with
      | next a b => exact ⟨_, rfl, put_inv h _ fun S' e => ⟨(h.child _ _ a b).1, fun m _ t f => by cases e; exact absurd (t.symm.trans f) (by decide)⟩⟩
      | next_none a b => exact ⟨_, rfl, put_inv h _ fun S' e => ⟨a, fun m _ t f => by cases e; exact absurd (t.symm.trans f) (by decide)⟩⟩
      | next_bad a => rw [a] at v; cases v
    · cases e
  | .use x, c, A, k, r, σ, o, τ, e, h, u => by
    simp only [plan] at e; split at e
    · rename_i l
      simp only [Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
      obtain ⟨S, d⟩ := Option.isSome_iff_exists.1 l.2
      have v := (h.vars x l.1 S d).1
      cases u with
      | use a => exact ⟨_, rfl, h⟩
      | use_bad a => rw [a] at v; cases v
    · cases e

/-- The marks that are put somewhere in it. -/
def Stmt.marks : Stmt → List Nat
  | .seq a b | .choice a b => a.marks ++ b.marks
  | .scope _ s | .loop _ _ s => s.marks
  | .mark m => [m]
  | _ => []
def Stmt.names (s : Stmt) : List Nat := s.marks.eraseDups
/-- There is a bit for each of the first 8 marks. A further one was not remembered. -/
def Stmt.seen (s : Stmt) (m : Nat) : Bool := (s.names.take 8).contains m || !s.names.contains m
/-- Every variable begins with a node that was there before. -/
def first : Abs := { held := fun _ => false, dep := fun _ => some fun _ => false }
def start : State := { top := 1, many := 1, place := fun _ => 0, live := fun i => decide (i = 0), child := fun _ => none, var := fun _ => 0, was := fun _ => 0 }
def none_ : Ctx := { inner := [], outer := [], turn := none }
/-- As it was: a further mark is taken and nothing is said. -/
def old (ns : List Nat) (s : Stmt) : Option Code := (plan ns s.seen s none_ first).map (·.1)
/-- As it is: with more than 8 the function is refused. -/
def check (ns : List Nat) (s : Stmt) : Option Code := if s.names.length ≤ 8 then old ns s else none

/-- No `Shared` is used after its memory was given back, on any way and for as many turns as there are. -/
theorem marks_safe {ns s k o τ} (e : check ns s = some k) (r : Run k start o τ) : o ≠ .bad := by
  simp only [check] at e; split at e
  · rename_i l
    have all : ∀ m, s.seen m = true := fun m => by simp only [Stmt.seen, List.take_of_length_le l]; cases s.names.contains m <;> rfl
    rw [old, Option.map_eq_some_iff] at e; obtain ⟨⟨k', r'⟩, e, rfl⟩ := e
    have i : Inv ns none_.live first start := ⟨by simp [start], by simp [start], fun _ _ _ _ => ⟨rfl, by simp [Ctx.live, none_]⟩⟩
    have := plan_ok all e i r
    intro b; subst b; exact this
  · cases e
#print axioms marks_safe
end Ku.Marks
