import KuCore.Lang
/-! # What a program of the core does

`broken` is what must never happen: something is read or written that is gone, that lies outside, or that has another shape than it is
taken for; or a value is used that was never put there. Of another variant of an enum than the one that is there, and behind the end of
a list, only integers over integers can be read and written (`Val.lax`). `stop` is a check of a range that fails, or `panic`: that is no damage.
`fuel` says that it is not done yet. The machine does not look at types.

Nodes: from the start there are places for them, each for one variant of one node type. `new` puts a node into any such place, which one is
chosen from outside: one that was never used, or one where there is a node already. So it is as if every node had been given back all
the time, and marks need not be said. That places do not overlap, and keep their kind, is what the function that gives the memory has to
see to: this is not proved here. If there is no place, the program stops. -/
namespace KuCore

structure Mem where
  /-- what is there; `none`: gone, or never was -/
  cell : Nat → Option Val
  next : Nat
  /-- how many numbers came from outside -/
  tick : Nat
  /-- how often something was written -/
  time : Nat
  /-- what numbers lie there then, for who looks at another variant -/
  fog : Nat → Addr → Nat → Int
  /-- which of the objects are places for nodes, and for what variant of what type -/
  slot : Nat → Option (Nat × Nat)
  /-- where a node goes that is made then -/
  pick : Nat → Nat × Nat → Nat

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
    | some x => if x.full then .ok x σ else .broken
    | none => match v.lax a.way with
      | some t => .ok (startV (σ.fog σ.time a) t 0).1 σ
      | none => .broken

def store (a : Addr) (x : Val) : M Unit := fun σ =>
  match σ.cell a.obj with
  | none => .broken
  | some v => match v.get a.way, v.set a.way x with
    | some old, some w => if old.like x then .ok () { σ with cell := fun o => if o = a.obj then some w else σ.cell o, time := σ.time + 1 } else .broken
    | _, _ => match v.lax a.way with
      | some t => if (startV (σ.fog σ.time a) t 0).1.like x then
          .ok () { σ with cell := fun o => if o = a.obj then some (v.smudge (σ.fog σ.time a) a.way) else σ.cell o, time := σ.time + 1 } else .broken
      | none => .broken

/-- A node, somewhere: also where there was one before, if that was the same variant of the same type. -/
def make (n j : Nat) (v : Val) : M Val := fun σ =>
  if σ.slot (σ.pick σ.time (n, j)) = some (n, j) then
    .ok (.node (σ.pick σ.time (n, j))) { σ with cell := fun p => if p = σ.pick σ.time (n, j) then some (.pair (.kind n j) v) else σ.cell p, time := σ.time + 1 }
  else .stop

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

/-- Where the common fields of a node are. -/
def comAt (v : Val) : M Addr :=
  match v with
  | .node o => pure ⟨o, [true, false]⟩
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
  | .ent p x => do
    let a ← addr E p
    let v ← load a
    let i ← num E x
    match v.list with
    | some (c, _, _) => if 0 ≤ i ∧ i < c then pure (a.to (elem i.toNat)) else halt
    | none => broken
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
  | .com p => do comAt (← load (← addr E p))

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
  | .cutL m p lo hi => do
    let a ← addr E p
    let v ← load a
    let l ← num E lo
    let h ← num E hi
    match v.list with
    | some (c, _, _) => cut m a c l h
    | none => broken
  | .count p => do
    match (← load (← addr E p)).list with
    | some (c, _, _) => pure (.num c)
    | none => broken
  | .push p x => do
    let v ← var E x
    let a ← addr E p
    match (← load a).list with
    | some (c, n + 1, t) => do
      store (a.to (List.replicate c true)) (.pair v (.gap n t true))
      pure (.num 1)
    | some (_, 0, _) => pure (.num 0)
    | none => broken
  | .last p => do
    let a ← addr E p
    let v ← load a
    match v.list with
    | some (c + 1, n, t) => match v.get (elem c) with
      | some x => do
        store (a.to (List.replicate c true)) (.gap (n + 1) t true)
        pure x
      | none => broken
    | some (0, _, _) => halt
    | none => broken
  | .len p => do
    match ← load (← addr E p) with
    | .slice _ _ n => pure (.num n)
    | .nil => pure (.num 0)
    | _ => broken
  | .mk x y => do
    let a ← var E x
    let b ← var E y
    pure (.pair a b)
  | .inj t j x => do pure (t.inj j (← var E x))
  | .call f xs => do
    let vs ← vars E xs
    call f vs
  | .new n j x => do make n j (← var E x)
  | .same x y => do
    match ← var E x, ← var E y with
    | .node o, .node p => pure (.num (if o = p then 1 else 0))
    | _, _ => broken

inductive Flow | next | brk | cont | ret (v : Val)

/-- What the new variable of a `case` has: `x` is what the variant holds, `a` where that is. -/
def named (how : Option Bool) (a : Addr) (x : Val) : Val :=
  match how with
  | some m => .ref m a
  | none => x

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
    | .case p j how a b => do
      let q ← addr E p
      match ← load q with
      | .tag c d e v => match (Val.tag c d e v).get (elem j) with
        | some x => do
          let o ← alloc [named how (q.to (elem j)) x]
          let r ← exec inp P n (E ++ [o]) a
          free o 1
          pure r
        | none => exec inp P n E b
      | _ => broken
    | .look p j how a b => do
      match ← load (← addr E p) with
      | .node q => match ← load ⟨q, []⟩ with
        | .pair (.kind _ i) (.pair _ x) =>
          if i = j then do
            let o ← alloc [named how ⟨q, [true, true]⟩ x]
            let r ← exec inp P n (E ++ [o]) a
            free o 1
            pure r
          else exec inp P n E b
        | _ => broken
      | _ => broken
    | .loop b => do
      match ← exec inp P n E b with
      | .next | .cont => exec inp P n E (.loop b)
      | .brk => pure .next
      | .ret v => pure (.ret v)
    | .brk => pure .brk
    | .cont => pure .cont
    | .ret x => do pure (.ret (← var E x))
    | .stop => halt

/-- The global variables are the first objects, then come the places for nodes: nothing lies there yet. -/
def Prog.mem (P : Prog) (fog : Nat → Addr → Nat → Int) (slots : List (Nat × Nat)) (pick : Nat → Nat × Nat → Nat) : Mem where
  cell o := (P.globs[o]?).map (·.init)
  next := P.globs.length + slots.length
  tick := 0
  time := 0
  fog := fog
  slot o := if o < P.globs.length then none else slots[o - P.globs.length]?
  pick := pick

/-- The program with this much fuel, these numbers from outside and in the fog, and these places for nodes. -/
def Prog.run (P : Prog) (inp : Nat → Int) (fog : Nat → Addr → Nat → Int) (slots : List (Nat × Nat)) (pick : Nat → Nat × Nat → Nat) (n : Nat) : Res Flow :=
  match P.fns[P.main]? with
  | none => .broken
  | some F => exec inp P n [] F.body (P.mem fog slots pick)

/-- It never touches what is gone, what lies outside, or what has another shape: whatever comes in, however long it runs. -/
def Prog.Safe (P : Prog) : Prop := ∀ inp fog slots pick n, P.run inp fog slots pick n ≠ .broken

end KuCore
