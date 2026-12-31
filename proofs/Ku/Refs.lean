/-!
# A `Shared` after memory was given back: core and check

- The type of a node says which memory it lies in (`arena`). The two ends of one arena count as two memories.
- When a mark (`mark a { .. }`) ends, the nodes that were made in `a` meanwhile are gone, whichever function made them.
- Broken is to use a node that is gone by a `Shared`.
- The check looks at one function at a time. For each variable it keeps of which memory it is and how many marks were held when it came.

A mark may end by giving the memory back, or by `stay`; both are possible every time.
-/
namespace Ku.Refs
structure Types where
  arena : Nat → Nat
  /-- for each type, the types that the `Shared`s in its fields lead to -/
  flds : List (List Nat)
  /-- memories that have marks -/
  marked : Nat → Bool
namespace Types
variable (T : Types)
def n : Nat := T.flds.length
def fld (t : Nat) : List Nat := T.flds.getD t []
def trF : Nat → Nat → Nat → Bool
  | 0, t, u => t == u
  | k+1, t, u => t == u || (T.fld t).any fun p => trF k p u
/-- Following fields from `t` leads to `u` (or it is `u`). -/
def tr (t u : Nat) : Bool := T.trF T.n t u
/-- `t` leads to a node in memory `a`. -/
def reach (t a : Nat) : Bool := (List.range T.n).any fun u => T.tr t u && T.arena u == a
/-- It leads to no memory with marks. -/
def free (t : Nat) : Bool := (List.range T.n).all fun u => !T.tr t u || !T.marked (T.arena u)
def good : Bool := (List.range T.n).all fun t => (T.fld t).all fun p => decide (p < T.n) &&
  (List.range T.n).all fun w => !T.tr p w || T.tr t w
end Types
/-- Of which memory (`none`: all that the type leads to) and how many marks were held when it came. -/
abbrev Lv := List (Option Nat × Nat)
/-- For each variable `some l`: when it came. `none`: it may be gone. -/
abbrev Abs := List (Option Lv)
inductive Stmt
  | skip
  | seq (a b : Stmt)
  | choice (a b : Stmt)
  /-- a loop; `I` is what holds at the start of every turn -/
  | loop (I : Abs) (s : Stmt)
  /-- `x = new T(ys)`, where `T` is the type of `x` -/
  | new (x : Nat) (ys : List (Option Nat))
  | copy (x y : Nat)
  /-- `x = y.i` -/
  | read (x y i : Nat)
  /-- reads or writes a number in the node -/
  | use (x : Nat)
  /-- `x.i = y` -/
  | set (x i y : Nat)
  | call (x f : Nat) (ys : List Nat)
  /-- `{ let m = arena.mark(&a)  s }` -/
  | mark (a : Nat) (s : Stmt)
structure Fun where
  params : List Nat
  locals : List Nat
  body : Stmt
  /-- the variable that it gives back -/
  ret : Nat
structure Prog where
  types : Types
  funs : List Fun

/-! ## What happens -/
structure State where
  ty : Nat → Nat
  fld : Nat → List (Option Nat)
  live : Nat → Bool
  next : Nat
  orc : List Bool
abbrev Vars := List (Option Nat)
inductive Res
  | ok (s : State) (ρ : Vars)
  | bad
  | out
def Res.bind : Res → (State → Vars → Res) → Res
  | .ok s ρ, f => f s ρ
  | .bad, _ => .bad
  | .out, _ => .out
def Res.isBad : Res → Bool
  | .bad => true
  | _ => false
def State.coin (st : State) : Bool × State :=
  match st.orc with
  | [] => (false, st)
  | b :: r => (b, { st with orc := r })
def get {α : Type} (ρ : List (Option α)) (x : Nat) : Option α := (ρ[x]?).join
def State.make (st : State) (t : Nat) (f : List (Option Nat)) : State :=
  { st with
    ty := fun i => if i = st.next then t else st.ty i
    fld := fun i => if i = st.next then f else st.fld i
    live := fun i => if i = st.next then true else st.live i
    next := st.next + 1 }
def State.put (st : State) (r i : Nat) (v : Option Nat) : State :=
  { st with fld := fun j => if j = r then (st.fld r).set i v else st.fld j }
/-- The nodes that were made in memory `a` from number `n` on are gone. -/
def State.back (T : Types) (st : State) (a n : Nat) : State :=
  { st with live := fun i => if n ≤ i ∧ T.arena (st.ty i) = a then false else st.live i }
def run (pr : Prog) : Nat → List Nat → Stmt → State → Vars → Res
  | 0, _, _, _, _ => .out
  | n+1, Γ, s, st, ρ => match s with
    | .skip => .ok st ρ
    | .seq a b => (run pr n Γ a st ρ).bind (run pr n Γ b)
    | .choice a b => if st.coin.1 then run pr n Γ a st.coin.2 ρ else run pr n Γ b st.coin.2 ρ
    | .loop I a => if st.coin.1 then (run pr n Γ a st.coin.2 ρ).bind (run pr n Γ (.loop I a)) else .ok st.coin.2 ρ
    | .new x ys => .ok (st.make (Γ.getD x 0) (ys.map fun y => y.bind (get ρ))) (ρ.set x (some st.next))
    | .copy x y => .ok st (ρ.set x (get ρ y))
    | .read x y i => match get ρ y with
      | some r => if st.live r then .ok st (ρ.set x (((st.fld r)[i]?).join)) else .bad
      | none => .ok st (ρ.set x none)
    | .use x => match get ρ x with
      | some r => if st.live r then .ok st ρ else .bad
      | none => .ok st ρ
    | .set x i y => match get ρ x with
      | some r => if st.live r then .ok (st.put r i (get ρ y)) ρ else .bad
      | none => .ok st ρ
    | .call x f ys => match pr.funs[f]? with
      | some fn => (run pr n (fn.params ++ fn.locals) fn.body st (ys.map (get ρ) ++ fn.locals.map fun _ => none)).bind
          fun s ρ' => .ok s (ρ.set x (get ρ' fn.ret))
      | none => .bad
    | .mark a s => (run pr n Γ s st ρ).bind fun s ρ' => if s.coin.1 then .ok s.coin.2 ρ' else .ok (s.coin.2.back pr.types a st.next) ρ'
def init (orc : List Bool) : State := ⟨fun _ => 0, fun _ => [], fun _ => false, 0, orc⟩

/-! ## The check -/
def le1 : Option Lv → Option Lv → Bool
  | _, none => true
  | some a, some b => a.all fun e => b.any fun f => (f.1 == none || f.1 == e.1) && decide (e.2 ≤ f.2)
  | none, some _ => false
def le (A B : Abs) : Bool := A.length == B.length && (List.range A.length).all fun i => le1 (get A i) (get B i)
def join1 : Option Lv → Option Lv → Option Lv
  | some a, some b => some (a ++ b)
  | _, _ => none
def join (A B : Abs) : Abs := List.zipWith join1 A B
/-- What a rule can choose. -/
structure Rule where
  /-- whether a `Shared` of type `t` has to do with memory `a` -/
  sees : Nat → Nat → Bool
  /-- a node of type `t` made while `d` marks are held, with `ys` in it; `ys` are the numbers of what went into its fields -/
  made : Nat → Nat → Lv → Lv
section
variable (pr : Prog) (R : Rule)
def now (d : Nat) : Lv := [(none, d)]
/-- When mark number `k` of `a` ends, this may be gone. -/
def gone (t a k : Nat) (e : Option Nat × Nat) : Bool := decide (k < e.2) && match e.1 with
  | none => R.sees t a
  | some b => b == a
def ending (Γ : List Nat) (a k : Nat) (A : Abs) : Abs :=
  A.mapIdx fun x v => match v with
    | some l => if l.any (gone R (Γ.getD x 0) a k) then none else some (l.map fun e => (e.1, min e.2 k))
    | none => none
def put (A : Abs) (ys : List (Option Nat)) : Lv := ys.flatMap fun y => match y with
  | some y => (get A y).getD []
  | none => []
def okVar (Γ : List Nat) (A : Abs) (t x : Nat) : Bool := Γ[x]? == some t && (get A x).isSome
def okVars (Γ : List Nat) (A : Abs) : List Nat → List Nat → Bool
  | [], [] => true
  | t :: ts, x :: xs => okVar Γ A t x && okVars Γ A ts xs
  | _, _ => false
def okFlds (Γ : List Nat) (A : Abs) : List Nat → List (Option Nat) → Bool
  | [], [] => true
  | t :: ts, some x :: xs => okVar Γ A t x && okFlds Γ A ts xs
  | _ :: ts, none :: xs => okFlds Γ A ts xs
  | _, _ => false
/-- `d` is how many marks are held now. -/
def chk (Γ : List Nat) (d : Nat) (A : Abs) : Stmt → Option Abs
  | .skip => some A
  | .seq a b => match chk Γ d A a with
    | some B => chk Γ d B b
    | none => none
  | .choice a b => match chk Γ d A a, chk Γ d A b with
    | some B, some C => some (join B C)
    | _, _ => none
  | .loop I a => match chk Γ d I a with
    | some B => if le A I && le B I then some I else none
    | none => none
  | .new x ys => match Γ[x]? with
    | some t => if decide (t < pr.types.n) && okFlds Γ A (pr.types.fld t) ys then some (A.set x (some (R.made t d (put A ys)))) else none
    | none => none
  | .copy x y => if Γ[x]? == Γ[y]? && (Γ[x]?).isSome then some (A.set x (get A y)) else none
  | .read x y i => match Γ[y]?, get A y with
    | some t, some _ => if (pr.types.fld t)[i]? == Γ[x]? && (Γ[x]?).isSome then some (A.set x (some (now d))) else none
    | _, _ => none
  | .use x => if (get A x).isSome then some A else none
  -- into a node that was there before goes only what leads to no memory with marks
  | .set x i y => match Γ[x]?, Γ[y]? with
    | some t, some u => if (get A x).isSome && okVar Γ A u y && (pr.types.fld t)[i]? == some u && pr.types.free u then some A else none
    | _, _ => none
  | .call x f ys => match pr.funs[f]? with
    | some fn => if okVars Γ A fn.params ys && (Γ[x]?).isSome && Γ[x]? == (fn.params ++ fn.locals)[fn.ret]? then some (A.set x (some (now d))) else none
    | none => none
  | .mark a s => if pr.types.marked a then match chk Γ (d+1) A s with
    | some B => some (ending R Γ a d B)
    | none => none else none
def chkFun (f : Fun) : Bool :=
  match chk pr R (f.params ++ f.locals) 0 ((f.params ++ f.locals).map fun _ => some []) f.body with
  | some A => (get A f.ret).isSome
  | none => false
def check (main : Fun) : Bool := pr.types.good && main.params.isEmpty && chkFun pr R main && pr.funs.all (chkFun pr R)
end
/-- Too weak: only a node whose own type lies in the memory of the mark goes with it. -/
def trial (pr : Prog) (main : Fun) : Bool := check pr ⟨fun t a => pr.types.arena t == a, fun t d _ => [(some (pr.types.arena t), d)]⟩ main
/-- Too strict: whatever **leads** to the memory of the mark goes with it. -/
def coarse (pr : Prog) (main : Fun) : Bool := check pr ⟨pr.types.reach, fun _ d _ => now d⟩ main
/-- The rule: a node made just now has to do only with its own memory and with that of the `Shared`s that went into it. All else is as in `coarse`. -/
def rule (T : Types) : Rule := ⟨T.reach, fun t d l => (some (T.arena t), d) :: l⟩
def fixed (pr : Prog) (main : Fun) : Bool := check pr (rule pr.types) main

/-! ## Examples -/
/-- type 0: A { next: Option<Shared<A>> } in arena 0; type 1: B { a: Shared<A> } in arena 1; type 2: a node in memory 2, which has no marks -/
-- type 3 is a node in arena 1 that can be made with its field of type 0 empty
def T : Types := ⟨fun t => if t = 3 then 1 else t, [[0], [0], [2], [0]], fun a => a < 2⟩
def P (fs : List Fun) : Prog := ⟨T, fs⟩
def seqs : List Stmt → Stmt
  | [] => .skip
  | [a] => a
  | a :: r => .seq a (seqs r)
def breaks (pr : Prog) (m : Fun) (orc : List Bool) : Bool := (run pr 60 (m.params ++ m.locals) m.body (init orc) (m.locals.map fun _ => none)).isBad
/-- variable 0: A, variable 1: B, variable 2: A -/
def m0 (l : List Stmt) : Fun := ⟨[], [0, 1, 0], seqs l, 0⟩
def r0 : Fun := m0 [.mark 0 (.new 0 [none]), .use 0]
def r1 : Fun := ⟨[], [0, 1, 0], seqs [.mark 0 (seqs [.new 0 [none], .new 1 [some 0]]), .read 2 1 0, .use 2], 2⟩
def r2f : Fun := ⟨[], [0, 1], .mark 0 (seqs [.new 0 [none], .new 1 [some 0]]), 1⟩
def r2 : Fun := ⟨[], [0, 1, 0], seqs [.call 1 0 [], .read 2 1 0, .use 2], 2⟩
def r16 : Fun := ⟨[], [0, 1, 0], seqs [.new 2 [none], .mark 0 (seqs [.new 0 [none], .set 2 0 0]), .read 2 2 0, .use 2], 2⟩
def g1 : Fun := ⟨[], [0, 1, 0], seqs [.new 2 [none], .mark 0 (seqs [.new 0 [some 2], .use 0]), .use 2, .mark 1 (seqs [.new 1 [some 2], .read 0 1 0, .use 0]), .use 2], 2⟩
def g2 : Fun := ⟨[], [2, 2], seqs [.new 0 [none], .mark 0 (seqs [.new 1 [none], .set 0 0 1]), .read 1 0 0, .use 1], 1⟩
/-- While a mark of 0 is held, makes a node that could lead to 0, but is empty, and gives it back (as ku-lower does) -/
def g3f : Fun := ⟨[], [3], .mark 0 (.new 0 [none]), 0⟩
def g3 : Fun := ⟨[], [3, 0], seqs [.call 0 0 [], .use 0, .read 1 0 0, .use 1], 0⟩
/-! The weak rule takes what breaks, the strict one refuses what is right, the rule does neither. -/
#guard [(P [], r1), (P [r2f], r2)].all fun (p, m) => trial p m && breaks p m [] && !fixed p m
#guard [(P [], r0), (P [], r16)].all fun (p, m) => breaks p m [] && !fixed p m
#guard [(P [], g1), (P [], g2), (P [g3f], g3)].all fun (p, m) => fixed p m && !breaks p m []
#guard !coarse (P [g3f]) g3
end Ku.Refs
