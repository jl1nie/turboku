import KuCore.Lang
/-! # What a program of the core does

`broken` is what must never happen: something is read or written that is gone, that lies outside, or that has another shape than it is
taken for; or a value is used that was never put there. `stop` is a check of a range that fails, or `panic`: that is no damage.
`fuel` says that it is not done yet. The machine does not look at types. -/
namespace KuCore

structure Mem where
  /-- what is there; `none`: gone, or never was -/
  cell : Nat → Option Val
  next : Nat
  /-- how many numbers came from outside -/
  tick : Nat

inductive Res (α : Type)
  | ok (a : α) (σ : Mem)
  | stop
  | broken
  | fuel

def M (α : Type) := Mem → Res α

instance : Monad M where
  pure a := fun σ => .ok a σ
  bind m f := fun σ => match m σ with
    | .ok a σ => f a σ
    | .stop => .stop
    | .broken => .broken
    | .fuel => .fuel

def broken : M α := fun _ => .broken
def halt : M α := fun _ => .stop

/-- What is there, which has to be a value as a whole. -/
def load (a : Addr) : M Val := fun σ =>
  match σ.cell a.obj with
  | none => .broken
  | some v => match v.get a.way with
    | none => .broken
    | some x => if x.full then .ok x σ else .broken

def store (a : Addr) (x : Val) : M Unit := fun σ =>
  match σ.cell a.obj with
  | none => .broken
  | some v => match v.get a.way, v.set a.way x with
    | some old, some w => if old.like x then .ok () { σ with cell := fun o => if o = a.obj then some w else σ.cell o } else .broken
    | _, _ => .broken

/-- New objects, one for each value: the first is `next`. -/
def alloc (vs : List Val) : M Nat := fun σ =>
  .ok σ.next { σ with cell := fun o => if σ.next ≤ o then vs[o - σ.next]? else σ.cell o, next := σ.next + vs.length }

/-- These are gone. Their numbers are never used again. -/
def free (o n : Nat) : M Unit := fun σ =>
  .ok () { σ with cell := fun p => if o ≤ p ∧ p < o + n then none else σ.cell p }

abbrev Env := List Nat

def var (E : Env) (x : Nat) : M Val :=
  match E[x]? with
  | some o => load ⟨o, []⟩
  | none => broken

def num (E : Env) (x : Nat) : M Int := do
  match ← var E x with
  | .num n => pure n
  | _ => broken

def addr (E : Env) : Place → M Addr
  | .var x => match E[x]? with
    | some o => pure ⟨o, []⟩
    | none => broken
  | .glob g => pure ⟨g, []⟩
  | .fld p b => do pure ((← addr E p).to [b])
  | .idx p n x => do
    let a ← addr E p
    let i ← num E x
    if 0 ≤ i ∧ i < n then pure (a.to (elem i.toNat)) else halt
  | .deref p => do
    match ← load (← addr E p) with
    | .ref _ a => pure a
    | _ => broken
  | .at p x => do
    let v ← load (← addr E p)
    let i ← num E x
    match v with
    | .slice _ a n => if 0 ≤ i ∧ i < n then pure (a.to (elem i.toNat)) else halt
    | .nil => halt
    | _ => broken

/-- The elements from `lo` to `hi` of those `n` that begin at `a`. -/
def cut (m : Bool) (a : Addr) (n : Nat) (lo hi : Int) : M Val :=
  if 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ n then pure (.slice m (a.to (List.replicate lo.toNat true)) (hi - lo).toNat) else halt

def vars (E : Env) : List Nat → M (List Val)
  | [] => pure []
  | x :: xs => do
    let v ← var E x
    let vs ← vars E xs
    pure (v :: vs)

def eval (inp : Nat → Int) (call : Nat → List Val → M Val) (E : Env) : Exp → M Val
  | .lit _ n => pure (.num n)
  | .unit => pure .unit
  | .ask t => fun σ => match t with
    | .int s b => .ok (.num (wrap s b (inp σ.tick))) { σ with tick := σ.tick + 1 }
    | _ => .broken
  | .start t => fun σ => .ok (startV inp t σ.tick).1 { σ with tick := (startV inp t σ.tick).2 }
  | .op s b o x y => do
    let m ← num E x
    let n ← num E y
    pure (.num (o.eval s b m n))
  | .conv t x => do
    let n ← num E x
    match t with
    | .int s b => pure (.num (wrap s b n))
    | _ => broken
  | .get p => do load (← addr E p)
  | .swap p x => do
    let v ← var E x
    let a ← addr E p
    let old ← load a
    store a v
    pure old
  | .lend m p => do pure (.ref m (← addr E p))
  | .cutA m p n lo hi => do
    let a ← addr E p
    let l ← num E lo
    let h ← num E hi
    cut m a n l h
  | .cutS m p lo hi => do
    let v ← load (← addr E p)
    let l ← num E lo
    let h ← num E hi
    match v with
    | .slice _ a n => cut m a n l h
    | .nil => if l = 0 ∧ h = 0 then pure .nil else halt
    | _ => broken
  | .len p => do
    match ← load (← addr E p) with
    | .slice _ _ n => pure (.num n)
    | .nil => pure (.num 0)
    | _ => broken
  | .mk x y => do
    let a ← var E x
    let b ← var E y
    pure (.pair a b)
  | .call f xs => do
    let vs ← vars E xs
    call f vs

inductive Flow | next | brk | cont | ret (v : Val)

/-- A call, when `ex` runs the body: the parameters are new objects, which are gone when it is over. -/
def callBy (P : Prog) (ex : Env → Stmt → M Flow) (f : Nat) (vs : List Val) : M Val :=
  match P.fns[f]? with
  | none => broken
  | some F => do
    let o ← alloc vs
    let r ← ex (List.range' o vs.length) F.body
    free o vs.length
    match r with
    | .ret v => pure v
    | .next => pure .unit
    | _ => broken

/-- `E` has the object of each variable. Every step down costs one of the `Nat`: whatever a program does, it does it with some number. -/
def exec (inp : Nat → Int) (P : Prog) : Nat → Env → Stmt → M Flow
  | 0, _, _ => fun _ => .fuel
  | n + 1, E, s =>
    match s with
    | .skip => pure .next
    | .seq a b => do
      match ← exec inp P n E a with
      | .next => exec inp P n E b
      | r => pure r
    | .decl t b => do
      let o ← alloc [junkV t]
      let r ← exec inp P n (E ++ [o]) b
      free o 1
      pure r
    | .set p e => do
      let v ← eval inp (callBy P (exec inp P n)) E e
      let a ← addr E p
      store a v
      pure .next
    | .ite x a b => do
      let c ← num E x
      exec inp P n E (if c ≠ 0 then a else b)
    | .loop b => do
      match ← exec inp P n E b with
      | .next | .cont => exec inp P n E (.loop b)
      | .brk => pure .next
      | .ret v => pure (.ret v)
    | .brk => pure .brk
    | .cont => pure .cont
    | .ret x => do pure (.ret (← var E x))
    | .stop => halt

/-- The global variables are the first objects. -/
def Prog.mem (P : Prog) : Mem := { cell := fun o => (P.globs[o]?).map (·.init), next := P.globs.length, tick := 0 }

/-- The program with this much fuel, and these numbers from outside. -/
def Prog.run (P : Prog) (inp : Nat → Int) (n : Nat) : Res Flow :=
  match P.fns[P.main]? with
  | none => .broken
  | some F => exec inp P n [] F.body P.mem

/-- It never touches what is gone, what lies outside, or what has another shape: whatever comes in, however long it runs. -/
def Prog.Safe (P : Prog) : Prop := ∀ inp n, P.run inp n ≠ .broken

end KuCore
