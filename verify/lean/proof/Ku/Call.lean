/-!
# Across calls: what a function does, and where its result leads

One thing at a time was known inside of a function (`Life`, `Marks`, `Move`). Here is what happens at a call.

- `G` numbers a global variable or an arena. A ref (a slice, a reference, a `Shared`) is into one of them and has a
  number, higher for each new one. It dies when the global changes, when a mark made before it ends, and one that may
  write also when the global is read. Broken is to use one that is dead.
- A function is called by its name, as a value (`fn`, from a variable or a table), or as the closure that the caller
  was handed (`&fn`), which can only be handed on. A closure has one value from outside, `ρ 0`.
- `who`, `does`, `site`, `gives`, `after` are the rules, one function each. `W` is what they say of each function;
  any `W` that they agree with is good, so also the least one, found by going round until nothing changes.
-/
namespace Ku.Call
set_option autoImplicit false

/-! ## What happens -/
inductive Val
  | unit
  | ref (n : Nat)
  /-- a mark of arena `g`: all from number `h` on goes with it -/
  | mark (g h : Nat)
  | fn (k : Nat)
  | pair (a b : Val)
def Val.refs : Val → List Nat
  | .ref n => [n]
  | .pair a b => a.refs ++ b.refs
  | _ => []
def Val.marks : Val → List (Nat × Nat)
  | .mark g h => [(g, h)]
  | .pair a b => a.marks ++ b.marks
  | _ => []
def Val.codes : Val → List Nat
  | .fn k => [k]
  | .pair a b => a.codes ++ b.codes
  | _ => []
inductive Who
  | fn (k : Nat)
  | val (x : Nat)
  /-- the closure that this function was handed -/
  | mine
/-- The closure that is handed over: none, one written here that uses variable `v`, or the own one. -/
inductive Slot
  | none
  | here (k v : Nat)
  | mine
inductive Stmt
  | skip
  | seq (a b : Stmt)
  | choice (a b : Stmt)
  | loop (s : Stmt)
  /-- `x = &g`, `new`; `w`: it may write -/
  | get (x g : Nat) (w : Bool)
  | pair (x y z : Nat)
  /-- a part of it -/
  | part (x y : Nat)
  | code (x k : Nat)
  /-- `x = table[i]` -/
  | table (x : Nat)
  | change (g : Nat)
  | read (g : Nat)
  | mark (x g : Nat)
  /-- all marks in it end -/
  | back (x : Nat)
  | use (x : Nat)
  | call (r : Nat) (f : Who) (x y : Nat) (c : Slot)
/-- Variable 0: what a closure uses from outside; 1, 2: the parameters; 3: what the closure it was handed uses. -/
structure Fun where
  body : Stmt
  out : Nat
structure Prog where
  funs : List Fun
  /-- the functions in tables, as they are written at the start -/
  table : List Nat
structure State where
  live : Nat → Bool
  glob : Nat → Nat
  wr : Nat → Bool
  next : Nat
  orc : List Bool
structure Env where
  v : Nat → Val
  slot : Option Nat
def Env.set (ρ : Env) (x : Nat) (v : Val) : Env := { ρ with v := fun y => if y = x then v else ρ.v y }
def State.coin (st : State) : Bool × State := match st.orc with
  | [] => (false, st)
  | b :: r => (b, { st with orc := r })
def State.kill (st : State) (p : Nat → Bool) : State := { st with live := fun n => st.live n && !p n }
def State.new (st : State) (g : Nat) (w : Bool) : State :=
  { st with live := fun n => if n = st.next then true else st.live n, glob := fun n => if n = st.next then g else st.glob n,
            wr := fun n => if n = st.next then w else st.wr n, next := st.next + 1 }
inductive Res
  | ok (s : State) (ρ : Env)
  | bad
  /-- not enough steps, or a value of a wrong type is called -/
  | out
def Res.then (r : Res) (f : State → Env → Res) : Res := match r with
  | .ok s ρ => f s ρ
  | r => r
/-- The variable behind each of the four that the callee gets. -/
def args (f : Who) (x y : Nat) (c : Slot) : Nat → Option Nat
  | 0 => match f with | .mine => some 3 | _ => none
  | 1 => some x
  | 2 => some y
  | 3 => match c with | .none => none | .here _ v => some v | .mine => some 3
  | _ => none
def vals (ρ : Env) (a : Nat → Option Nat) (i : Nat) : Val := match a i with
  | some v => ρ.v v
  | none => .unit
def callee (ρ : Env) : Who → Option Nat
  | .fn k => some k
  | .val x => match ρ.v x with | .fn k => some k | _ => none
  | .mine => ρ.slot
def handed (ρ : Env) : Slot → Option Nat
  | .none => none
  | .here k _ => some k
  | .mine => ρ.slot
def ended (v : Val) (st : State) (n : Nat) : Bool := v.marks.any fun m => m.1 == st.glob n && decide (m.2 ≤ n)
def pick (l : List Nat) (st : State) : Nat := l.getD (st.orc.takeWhile (· == true)).length 0
def run (pr : Prog) : Nat → Stmt → State → Env → Res
  | 0, _, _, _ => .out
  | n+1, s, st, ρ => match s with
    | .skip => .ok st ρ
    | .seq a b => (run pr n a st ρ).then (run pr n b)
    | .choice a b => if st.coin.1 then run pr n a st.coin.2 ρ else run pr n b st.coin.2 ρ
    | .loop a => if st.coin.1 then (run pr n a st.coin.2 ρ).then (run pr n (.loop a)) else .ok st.coin.2 ρ
    | .get x g w => .ok (st.new g w) (ρ.set x (.ref st.next))
    | .pair x y z => .ok st (ρ.set x (.pair (ρ.v y) (ρ.v z)))
    | .part x y => match ρ.v y with
      | .pair a b => .ok st.coin.2 (ρ.set x (if st.coin.1 then a else b))
      | v => .ok st (ρ.set x v)
    | .code x k => .ok st (ρ.set x (.fn k))
    | .table x => if pick pr.table st ∈ pr.table then .ok st (ρ.set x (.fn (pick pr.table st))) else .out
    | .change g => .ok (st.kill fun n => st.glob n == g) ρ
    | .read g => .ok (st.kill fun n => st.glob n == g && st.wr n) ρ
    | .mark x g => .ok st (ρ.set x (.mark g st.next))
    | .back x => .ok (st.kill (ended (ρ.v x) st)) ρ
    | .use x => if (ρ.v x).refs.all st.live then .ok st ρ else .bad
    | .call r f x y c => match callee ρ f with
      | none => .out
      | some k => match pr.funs[k]? with
        | none => .out
        | some fn => match run pr n fn.body st ⟨vals ρ (args f x y c), handed ρ c⟩ with
          | .ok st' ρ' => .ok st' (ρ.set r (ρ'.v fn.out))
          | r => r

/-! ## The rules -/
/-- What a ref in a variable is: it came with that argument, or it was got here, of this global. `S`: the variables whose
marks may be older than it. -/
inductive Src
  | got (i : Nat)
  | new (g : Nat) (w : Bool) (S : List Nat)
  deriving DecidableEq
inductive Mk
  | got (i : Nat)
  | own (g : Nat)
  deriving DecidableEq
/-- `d x = none`: it may be dead, so it is not used any more. -/
structure Abs where
  d : Nat → Option (List Src)
  m : Nat → List Mk
/-- **does**: what a function does that others see, with all that it calls but for the closure it was handed. -/
structure Does where
  change : List Nat
  read : List Nat
  /-- it may end a mark that it got -/
  back : Bool
structure Info where
  does : Does
  /-- **gives**: what refs and marks may be in its result -/
  refs : List Src
  marks : List Mk
  /-- the closures that it may be handed -/
  gets : List Nat
/-- The rules can be left out one by one, to see what each is for. -/
structure Rule where
  /-- who: functions in tables count as values -/
  table : Bool
  /-- who: in a function, a call of the closure it was handed does what those do -/
  mine : Bool
  /-- site: what the closure does that is handed over counts at the call -/
  handed : Bool
  /-- after: what a call kills may not be handed to it either -/
  args : Bool
  /-- gives: what a function got newly is from the time of all marks that are held -/
  held : Bool
  /-- a mark that comes back from a call may be the one that was handed over -/
  same : Bool
def Rule.all : Rule := ⟨true, true, true, true, true, true⟩
section
variable (pr : Prog) (R : Rule) (N : Nat) (W : Nat → Info) (values : List Nat)
/-- **who** may be called. -/
def who (k : Nat) : Who → List Nat
  | .fn j => [j]
  | .val _ => values
  | .mine => if R.mine then (W k).gets else []
def hands (k : Nat) : Slot → List Nat
  | .none => []
  | .here c _ => [c]
  | .mine => (W k).gets
/-- **site**: what one call does: the callee and the closure that it is handed. -/
def site (l : List Nat) : Does :=
  ⟨l.flatMap fun j => (W j).does.change, l.flatMap fun j => (W j).does.read, l.any fun j => (W j).does.back⟩
def Mk.hits (g : Nat) : Mk → Bool
  | .got _ => true
  | .own h => h == g
/-- Whether such a call kills a ref like this; `as` are the variables that it gets. -/
def dies (E : Does) (as : List Nat) (A : Abs) : Src → Bool
  | .got _ => false
  | .new g w S => E.change.contains g || (w && E.read.contains g) || (E.back && as.any fun a => S.contains a && (A.m a).any (Mk.hits g))
/-- **after**: what may be dead then is not used any more. -/
def after (E : Does) (as : List Nat) (A : Abs) : Abs :=
  { A with d := fun x => match A.d x with
      | some l => if l.any (dies E as A) then none else some l
      | none => none }
/-- `x` gets another value, with marks from `from_`. -/
def Src.ren (x : Nat) (from_ : List Nat) : Src → Src
  | .got i => .got i
  | .new g w S => .new g w (S.filter (· != x) ++ if S.any from_.contains then [x] else [])
def put (A : Abs) (x : Nat) (from_ : List Nat) (d : Option (List Src)) (m : List Mk) : Abs :=
  ⟨fun v => if v = x then d else (A.d v).map (·.map (Src.ren x from_)), fun v => if v = x then m else A.m v⟩
def taken (A : Abs) (x : Nat) (from_ : List Nat) (y : Nat) : Option (List Src) := (A.d y).map (·.map (Src.ren x from_))
def add : Option (List Src) → Option (List Src) → Option (List Src)
  | some a, some b => some (a ++ b)
  | _, _ => none
/-- Got now: all marks that there are may be older. -/
def now (g : Nat) (w : Bool) : Src := .new g w (if R.held then List.range N else [])
def names (a : Nat → Option Nat) : List Nat := (List.range 4).filterMap a
/-- **gives**: where the result of this call leads. -/
def result (A : Abs) (r : Nat) (from_ : List Nat) (a : Nat → Option Nat) (js : List Nat) : Option (List Src) :=
  (js.flatMap fun j => (W j).refs).foldr (fun s d => add (match s with
    | .got i => match a i with
      | some v => taken A r from_ v
      | none => some []
    | .new g w _ => some [now R N g w]) d) (some [])
def back_ (A : Abs) (a : Nat → Option Nat) (js : List Nat) : List Mk := js.flatMap fun j => (W j).marks.flatMap fun
  | .got i => match a i with
    | some v => A.m v
    | none => []
  | .own g => [.own g]
def come (a : Nat → Option Nat) (js : List Nat) : List Nat := js.flatMap fun j => (W j).marks.filterMap fun
  | .got i => a i
  | .own _ => none
def Mk.isGot : Mk → Bool
  | .got _ => true
  | .own _ => false
/-- What is done here is said of the function. -/
def said (D E : Does) (old : Bool) : Bool := E.change.all D.change.contains && E.read.all D.read.contains && (!(E.back && old) || D.back)
def saidBy (D E : Does) (old : Bool) : Who → Bool
  | .mine => true
  | _ => said D E old
def saidOf (D : Does) (old : Bool) : Slot → Bool
  | .here j _ => !R.handed || said D (W j).does old
  | _ => true
def le1 : Src → Src → Bool
  | .got i, .got j => i == j
  | .new g w S, .new g' w' S' => g == g' && w == w' && S.all S'.contains
  | _, _ => false
def leD : Option (List Src) → Option (List Src) → Bool
  | _, none => true
  | some a, some b => a.all fun s => b.any (le1 s)
  | none, some _ => false
def le (A B : Abs) : Bool := (List.range N).all fun x => leD (A.d x) (B.d x) && (A.m x).all (B.m x).contains
def meet (A B : Abs) : Abs := ⟨fun x => add (A.d x) (B.d x), fun x => A.m x ++ B.m x⟩
/-- `I`: what holds in front of each turn, for each loop in the order of the text. -/
def chk (k : Nat) : Stmt → List Abs → Abs → Option (Abs × List Abs)
  | .skip, I, A => some (A, I)
  | .seq a b, I, A => (chk k a I A).bind fun (B, I) => chk k b I B
  | .choice a b, I, A => (chk k a I A).bind fun (B, I) => (chk k b I A).map fun (C, I) => (meet B C, I)
  | .loop a, I, A => match I with
    | [] => none
    | J :: I => if le N A J then (chk k a I J).bind fun (B, I) => if le N B J then some (J, I) else none else none
  | .get x g w, I, A => if x < N ∧ x ≠ 3 then some (put A x [] (some [now R N g w]) [], I) else none
  | .pair x y z, I, A => if x < N ∧ x ≠ 3 then some (put A x [y, z] (add (taken A x [y, z] y) (taken A x [y, z] z)) (A.m y ++ A.m z), I) else none
  | .part x y, I, A => if x < N ∧ x ≠ 3 then some (put A x [y] (taken A x [y] y) (A.m y), I) else none
  | .code x j, I, A => if x < N ∧ x ≠ 3 ∧ j ∈ values then some (put A x [] (some []) [], I) else none
  | .table x, I, A => if x < N ∧ x ≠ 3 ∧ (R.table = true → pr.table.all values.contains = true) then some (put A x [] (some []) [], I) else none
  | .change g, I, A => if (W k).does.change.contains g then some (after ⟨[g], [], false⟩ [] A, I) else none
  | .read g, I, A => if (W k).does.read.contains g then some (after ⟨[], [g], false⟩ [] A, I) else none
  | .mark x g, I, A => if x < N ∧ x ≠ 3 then some (put A x [] (some []) [.own g], I) else none
  | .back x, I, A => if (!(A.m x).any Mk.isGot || (W k).does.back) then some (after ⟨[], [], true⟩ [x] A, I) else none
  | .use x, I, A => if (A.d x).isSome then some (A, I) else none
  | .call r f x y c, I, A =>
    let a := args f x y c; let as := names a
    let js := who R W values k f; let cs := hands W k c
    let E := site W (js ++ if R.handed then cs else [])
    let B := after E as A
    let old := as.any fun v => (A.m v).any Mk.isGot
    if r < N ∧ r ≠ 3 ∧ (as.all fun v => ((if R.args then B else A).d v).isSome) = true
      -- what it does, this function does; but not what the closure does that this one was handed itself
      ∧ saidBy (W k).does (site W js) old f = true ∧ saidOf R W (W k).does old c = true
      ∧ (js.all fun j => cs.all (W j).gets.contains) = true
    then some (put B r (if R.same then come W a js else []) (result R N W B r (if R.same then come W a js else []) a js) (back_ W A a js), I) else none
def start : Abs := ⟨fun i => some (if i < 4 then [.got i] else []), fun i => if i < 4 then [.got i] else []⟩
def fits (i : Info) (A : Abs) (x : Nat) : Bool := (match A.d x with
    | none => false
    | some l => l.all fun
      | .got j => i.refs.contains (.got j)
      | .new g w _ => i.refs.contains (.new g w [])) && (A.m x).all i.marks.contains
/-- A function is as `W` says. -/
def chkFun (k : Nat) (fn : Fun) (I : List Abs) : Bool := match chk pr R N W values k fn.body I start with
  | some (A, _) => fits (W k) A fn.out
  | none => false
end

/-! ## It is right -/
/-- What may be killed by a call that does `E` and gets the values `P`. -/
def May (E : Does) (P : Nat → Val) (st : State) (n : Nat) : Prop :=
  st.glob n ∈ E.change ∨ (st.wr n = true ∧ st.glob n ∈ E.read) ∨ (E.back = true ∧ ∃ i, ∃ h, (st.glob n, h) ∈ (P i).marks ∧ h ≤ n)
/-- All that stays as it was, but for what may be killed. -/
structure Fr (E : Does) (P : Nat → Val) (st st' : State) : Prop where
  next : st.next ≤ st'.next
  glob : ∀ n, n < st.next → st'.glob n = st.glob n
  wr : ∀ n, n < st.next → st'.wr n = st.wr n
  live : ∀ n, n < st.next → st.live n = true → ¬ May E P st n → st'.live n = true
variable {E : Does} {P : Nat → Val} {N : Nat} {values : List Nat} {W : Nat → Info}
theorem May.on {E P st st' n} (f : Fr E P st st') (l : n < st.next) : May E P st' n ↔ May E P st n := by simp only [May, f.glob n l, f.wr n l]
theorem Fr.refl {st} : Fr E P st st := ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ l _ => l⟩
theorem Fr.trans {a b c} (f : Fr E P a b) (g : Fr E P b c) : Fr E P a c :=
  ⟨Nat.le_trans f.next g.next, fun n l => (g.glob n (Nat.lt_of_lt_of_le l f.next)).trans (f.glob n l), fun n l => (g.wr n (Nat.lt_of_lt_of_le l f.next)).trans (f.wr n l),
   fun n l v m => g.live n (Nat.lt_of_lt_of_le l f.next) (f.live n l v m) (fun q => m ((May.on f l).1 q))⟩
/-- This source stands for this ref. `b`: the first number of this call; `ρ`: what is in the variables now. -/
def Is (P : Nat → Val) (b : Nat) (st : State) (ρ : Nat → Val) : Src → Nat → Prop
  | .got i, n => n ∈ (P i).refs
  | .new g w S, n => b ≤ n ∧ st.glob n = g ∧ st.wr n = w ∧ ∀ v h, (g, h) ∈ (ρ v).marks → h ≤ n → v ∈ S
def IsMk (P : Nat → Val) (b : Nat) : Mk → Nat × Nat → Prop
  | .got i, m => m ∈ (P i).marks
  | .own g, m => m.1 = g ∧ b ≤ m.2
/-- The refs of a value are there, and known. -/
def Has (P : Nat → Val) (b : Nat) (st : State) (ρ : Nat → Val) (d : Option (List Src)) (v : Val) : Prop :=
  ∀ l, d = some l → ∀ n ∈ v.refs, st.live n = true ∧ n < st.next ∧ ∃ s ∈ l, Is P b st ρ s n
structure Inv (P : Nat → Val) (b : Nat) (N : Nat) (values : List Nat) (A : Abs) (st : State) (ρ : Env) : Prop where
  base : b ≤ st.next
  d : ∀ x, Has P b st ρ.v (A.d x) (ρ.v x)
  m : ∀ x, ∀ k ∈ (ρ.v x).marks, ∃ s ∈ A.m x, IsMk P b s k
  codes : ∀ x, ∀ k ∈ (ρ.v x).codes, k ∈ values
  high : ∀ x, N ≤ x → ρ.v x = .unit
  slot : ρ.v 3 = P 3

variable {A : Abs} {st st' : State} {ρ : Env} {b : Nat}
theorem Inv.same {st₂ : State} (h : Inv P b N values A st ρ) (e₁ : st₂.live = st.live) (e₂ : st₂.glob = st.glob) (e₃ : st₂.wr = st.wr) (e₄ : st₂.next = st.next) :
    Inv P b N values A st₂ ρ := by
  refine ⟨by rw [e₄]; exact h.base, fun x l e n m => ?_, h.m, h.codes, h.high, h.slot⟩
  obtain ⟨a, c, s, ms, i⟩ := h.d x l e n m
  refine ⟨by rw [e₁]; exact a, by rw [e₄]; exact c, s, ms, ?_⟩
  cases s with
  | got => exact i
  | new => simpa [Is, e₂, e₃] using i
theorem Fr.same {st₀ st₂ : State} (h : Fr E P st₀ st) (e₁ : st₂.live = st.live) (e₂ : st₂.glob = st.glob) (e₃ : st₂.wr = st.wr) (e₄ : st₂.next = st.next) : Fr E P st₀ st₂ :=
  ⟨by rw [e₄]; exact h.next, by rw [e₂]; exact h.glob, by rw [e₃]; exact h.wr, by rw [e₁]; exact h.live⟩

/-- What marks the new value of `x` has: those of `from_`, or ones that are younger than all refs that are there. -/
def Young (A : Abs) (ρ : Env) (from_ : List Nat) (v : Val) : Prop :=
  ∀ g h, (g, h) ∈ v.marks → (∃ y ∈ from_, (g, h) ∈ (ρ.v y).marks) ∨ ∀ y l, A.d y = some l → ∀ n ∈ (ρ.v y).refs, n < h
theorem ren_ok {x from_ v s n} (y : ∀ g h, (g, h) ∈ v.marks → (∃ y ∈ from_, (g, h) ∈ (ρ.v y).marks) ∨ n < h) (i : Is P b st ρ.v s n) :
    Is P b st (ρ.set x v).v (s.ren x from_) n := by
  cases s with
  | got => exact i
  | new g w S =>
    obtain ⟨a, c, d, e⟩ := i
    refine ⟨a, c, d, fun u h m l => ?_⟩
    simp only [Env.set] at m
    by_cases q : u = x
    · simp only [q, ite_true] at m
      rcases y g h m with ⟨z, mz, k⟩ | k
      · have : S.any from_.contains = true := List.any_eq_true.2 ⟨z, e z h k l, by simpa using mz⟩
        simp [this, q]
      · omega
    · simp only [q, ite_false] at m
      have := e u h m l
      simp [this, q]
theorem taken_ok {x from_ v y} (h : Inv P b N values A st ρ) (q : Young A ρ from_ v) : Has P b st (ρ.set x v).v (taken A x from_ y) (ρ.v y) := by
  intro l e n m
  simp only [taken, Option.map_eq_some_iff] at e
  obtain ⟨l', e, rfl⟩ := e
  obtain ⟨a, c, s, ms, i⟩ := h.d y l' e n m
  exact ⟨a, c, _, List.mem_map_of_mem ms, ren_ok (fun g h m' => (q g h m').imp_right fun k => k y l' e n m) i⟩
theorem put_ok {x from_ v d m} (h : Inv P b N values A st ρ) (lt : x < N) (ne : x ≠ 3) (q : Young A ρ from_ v)
    (hd : Has P b st (ρ.set x v).v d v) (hm : ∀ k ∈ v.marks, ∃ s ∈ m, IsMk P b s k) (hc : ∀ k ∈ v.codes, k ∈ values) :
    Inv P b N values (put A x from_ d m) st (ρ.set x v) := by
  refine ⟨h.base, fun y => ?_, fun y => ?_, fun y => ?_, fun y l => ?_, ?_⟩
  · by_cases e : y = x
    · simpa [put, Env.set, e] using hd
    · have := taken_ok (y := y) (x := x) h q
      simpa [put, e, Env.set, taken] using this
  · by_cases e : y = x
    · simpa [put, Env.set, e] using hm
    · simpa [put, Env.set, e] using h.m y
  · by_cases e : y = x
    · simpa [Env.set, e] using hc
    · simpa [Env.set, e] using h.codes y
  · have : y ≠ x := by omega
    simpa [Env.set, this] using h.high y l
  · simpa [Env.set, Ne.symm ne] using h.slot
theorem mk_hits {s : Mk} {g h : Nat} (i : IsMk P b s (g, h)) : s.hits g = true := by
  cases s with
  | got => rfl
  | own g' => simp only [IsMk] at i; simp [Mk.hits, i.1]
/-- What the rule leaves usable is not killed. -/
theorem not_dies {E' : Does} {P' : Nat → Val} {as : List Nat} {g w S n} (h : Inv P b N values A st ρ)
    (c₁ : ∀ g ∈ E'.change, g ∈ E.change) (c₂ : ∀ g ∈ E'.read, g ∈ E.read) (c₃ : E'.back = true → E.back = true)
    (cov : ∀ i, ∀ m ∈ (P' i).marks, ∃ a ∈ as, m ∈ (ρ.v a).marks)
    (i : Is P b st ρ.v (.new g w S) n) (nd : dies E as A (.new g w S) = false) : ¬ May E' P' st n := by
  obtain ⟨_, e₁, e₂, e₃⟩ := i
  simp only [dies, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at nd
  rintro (k | ⟨k, k'⟩ | ⟨k, j, u, mu, lu⟩)
  · rw [e₁] at k; have := c₁ _ k; simp at nd; exact nd.1.1 this
  · rw [e₁] at k'; rw [e₂] at k; have := c₂ _ k'; simp [k] at nd; exact nd.1.2 this
  · rw [e₁] at mu
    obtain ⟨a, ma, k'⟩ := cov j _ mu
    obtain ⟨s, ms, is⟩ := h.m a _ k'
    have : (as.any fun a => S.contains a && (A.m a).any (Mk.hits g)) = true :=
      List.any_eq_true.2 ⟨a, ma, by simp only [Bool.and_eq_true, List.contains_iff_mem]; exact ⟨e₃ a u k' lu, List.any_eq_true.2 ⟨s, ms, mk_hits is⟩⟩⟩
    rcases nd.2 with nd | nd
    · rw [c₃ k] at nd; cases nd
    · rw [this] at nd; cases nd
theorem after_ok {E' : Does} {P' : Nat → Val} {as : List Nat} (h : Inv P b N values A st ρ)
    (c₁ : ∀ g ∈ E'.change, g ∈ E.change) (c₂ : ∀ g ∈ E'.read, g ∈ E.read) (c₃ : E'.back = true → E.back = true)
    (cov : ∀ i, ∀ m ∈ (P' i).marks, ∃ a ∈ as, m ∈ (ρ.v a).marks)
    (f : Fr E' P' st st') (old : ∀ i, ∀ n ∈ (P i).refs, st'.live n = true) : Inv P b N values (after E as A) st' ρ := by
  refine ⟨Nat.le_trans h.base f.next, fun x l e n m => ?_, h.m, h.codes, h.high, h.slot⟩
  simp only [after] at e; split at e
  · rename_i l' e'
    split at e
    · cases e
    · rename_i nd; cases e
      obtain ⟨a, c, s, ms, i⟩ := h.d x l e' n m
      have nd : dies E as A s = false := by
        cases k : dies E as A s with
        | false => rfl
        | true => exact absurd (List.any_eq_true.2 ⟨s, ms, k⟩) nd
      refine ⟨?_, Nat.lt_of_lt_of_le c f.next, s, ms, ?_⟩
      · cases s with
        | got j => exact old j n i
        | new => exact f.live n c a (not_dies h c₁ c₂ c₃ cov i nd)
      · cases s with
        | got j => exact i
        | new => exact ⟨i.1, (f.glob n c).trans i.2.1, (f.wr n c).trans i.2.2.1, i.2.2.2⟩
  · cases e
/-- What a step does to what was there before the call at hand, is what this call may do. -/
theorem up {E₀ E' : Does} {P' : Nat → Val} {st₀ : State} (f : Fr E₀ P st₀ st) (g : Fr E' P' st st')
    (c₁ : ∀ g ∈ E'.change, g ∈ E₀.change) (c₂ : ∀ g ∈ E'.read, g ∈ E₀.read)
    (c₃ : E'.back = true → ∀ i, ∀ m ∈ (P' i).marks, ∃ s, IsMk P st₀.next s m ∧ (s.isGot = true → E₀.back = true)) :
    (∀ n, n < st₀.next → May E' P' st n → May E₀ P st₀ n) ∧ Fr E₀ P st₀ st' := by
  have key : ∀ n, n < st₀.next → May E' P' st n → May E₀ P st₀ n := by
    intro n l m
    refine (May.on f l).1 ?_
    rcases m with k | ⟨k, k'⟩ | ⟨k, j, u, mu, lu⟩
    · exact .inl (c₁ _ k)
    · exact .inr (.inl ⟨k, c₂ _ k'⟩)
    · obtain ⟨s, is, eb⟩ := c₃ k j _ mu
      cases s with
      | got i => exact .inr (.inr ⟨eb rfl, i, u, is, lu⟩)
      | own g => simp only [IsMk] at is; omega
  refine ⟨key, Nat.le_trans f.next g.next, fun n l => (g.glob n (Nat.lt_of_lt_of_le l f.next)).trans (f.glob n l), fun n l => (g.wr n (Nat.lt_of_lt_of_le l f.next)).trans (f.wr n l), fun n l v m => ?_⟩
  exact g.live n (Nat.lt_of_lt_of_le l f.next) (f.live n l v m) fun q => m (key n l q)
theorem kill_fr {p : Nat → Bool} (h : ∀ n, n < st.next → p n = true → May E P st n) : Fr E P st (st.kill p) :=
  ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun n l v m => by
    simp only [State.kill, v, Bool.true_and, Bool.not_eq_true']
    cases q : p n with
    | false => rfl
    | true => exact absurd (h n l q) m⟩
theorem new_fr {g w} : Fr E P st (st.new g w) :=
  ⟨Nat.le_succ _, fun n l => by simp [State.new, Nat.ne_of_lt l], fun n l => by simp [State.new, Nat.ne_of_lt l], fun n l v _ => by simp [State.new, Nat.ne_of_lt l, v]⟩
theorem new_ok {g w} (h : Inv P b N values A st ρ) : Inv P b N values A (st.new g w) ρ := by
  refine ⟨Nat.le_succ_of_le h.base, fun x l e n m => ?_, h.m, h.codes, h.high, h.slot⟩
  obtain ⟨a, c, s, ms, i⟩ := h.d x l e n m
  have ne := Nat.ne_of_lt c
  refine ⟨by simp [State.new, ne, a], Nat.lt_succ_of_lt c, s, ms, ?_⟩
  cases s with
  | got => exact i
  | new => simpa [Is, State.new, ne] using i
theorem add_ok {d e v w} {q : Nat → Val} (h : Has P b st q d v) (h' : Has P b st q e w) : Has P b st q (add d e) (.pair v w) := by
  intro l k n m
  cases d <;> cases e <;> simp [add] at k
  subst k
  rcases List.mem_append.1 m with m | m
  · obtain ⟨a, c, s, ms, i⟩ := h _ rfl n m; exact ⟨a, c, s, List.mem_append_left _ ms, i⟩
  · obtain ⟨a, c, s, ms, i⟩ := h' _ rfl n m; exact ⟨a, c, s, List.mem_append_right _ ms, i⟩
theorem le1_ok {s s' : Src} {n} {q : Nat → Val} (l : le1 s s' = true) (i : Is P b st q s n) : Is P b st q s' n := by
  cases s <;> cases s' <;> simp [le1] at l
  · subst l; exact i
  · obtain ⟨⟨rfl, rfl⟩, l⟩ := l
    exact ⟨i.1, i.2.1, i.2.2.1, fun v h m k => l v (i.2.2.2 v h m k)⟩
theorem le_ok {A B : Abs} (h : Inv P b N values A st ρ) (l : le N A B = true) : Inv P b N values B st ρ := by
  have l := fun x (q : x < N) => (List.all_eq_true.1 l) x (List.mem_range.2 q)
  refine ⟨h.base, fun x k e n m => ?_, fun x k m => ?_, h.codes, h.high, h.slot⟩
  · by_cases q : x < N
    · have l := l x q
      simp only [Bool.and_eq_true] at l
      rw [e] at l
      cases ea : A.d x with
      | none => rw [ea] at l; simp [leD] at l
      | some k' =>
        rw [ea] at l
        obtain ⟨a, c, s, ms, i⟩ := h.d x k' ea n m
        obtain ⟨s', ms', ls⟩ := List.any_eq_true.1 (List.all_eq_true.1 l.1 s ms)
        exact ⟨a, c, s', ms', le1_ok ls i⟩
    · rw [h.high x (Nat.not_lt.1 q)] at m; cases m
  · by_cases q : x < N
    · have l := l x q
      simp only [Bool.and_eq_true, List.all_eq_true] at l
      obtain ⟨s, ms, i⟩ := h.m x k m
      exact ⟨s, by simpa using l.2 s ms, i⟩
    · rw [h.high x (Nat.not_lt.1 q)] at m; cases m
theorem meet_l {A B : Abs} (h : Inv P b N values A st ρ) : Inv P b N values (meet A B) st ρ := by
  refine ⟨h.base, fun x l e n m => ?_, fun x k m => ?_, h.codes, h.high, h.slot⟩
  · simp only [meet] at e
    cases ea : A.d x <;> cases eb : B.d x <;> simp [ea, eb, add] at e
    subst e
    obtain ⟨a, c, s, ms, i⟩ := h.d x _ ea n m; exact ⟨a, c, s, List.mem_append_left _ ms, i⟩
  · obtain ⟨s, ms, i⟩ := h.m x k m; exact ⟨s, List.mem_append_left _ ms, i⟩
theorem meet_r {A B : Abs} (h : Inv P b N values B st ρ) : Inv P b N values (meet A B) st ρ := by
  refine ⟨h.base, fun x l e n m => ?_, fun x k m => ?_, h.codes, h.high, h.slot⟩
  · simp only [meet] at e
    cases ea : A.d x <;> cases eb : B.d x <;> simp [ea, eb, add] at e
    subst e
    obtain ⟨a, c, s, ms, i⟩ := h.d x _ eb n m; exact ⟨a, c, s, List.mem_append_right _ ms, i⟩
  · obtain ⟨s, ms, i⟩ := h.m x k m; exact ⟨s, List.mem_append_right _ ms, i⟩
theorem fold_ok {α} (f : α → Option (List Src)) : ∀ {js : List α} {l}, js.foldr (fun s d => add (f s) d) (some []) = some l → ∀ s ∈ js, ∃ k, f s = some k ∧ ∀ x ∈ k, x ∈ l
  | [], _, _, s, m => by cases m
  | j :: js, l, e, s, m => by
    simp only [List.foldr_cons] at e
    cases a : f j with
    | none => rw [a] at e; simp [add] at e
    | some k =>
      rw [a] at e
      cases c : js.foldr (fun s d => add (f s) d) (some []) with
      | none => rw [c] at e; simp [add] at e
      | some k' =>
        rw [c] at e; simp only [add, Option.some.injEq] at e; subst e
        rcases List.mem_cons.1 m with rfl | m
        · exact ⟨k, a, fun x mx => List.mem_append_left _ mx⟩
        · obtain ⟨u, b, d⟩ := fold_ok f c s m; exact ⟨u, b, fun x mx => List.mem_append_right _ (d x mx)⟩

/-- What the call of `k` with this closure does. -/
def full (W : Nat → Info) (k : Nat) (slot : Option Nat) : Does := site W ([k] ++ slot.toList)
theorem site_change {l : List Nat} {g} : g ∈ (site W l).change ↔ ∃ j ∈ l, g ∈ (W j).does.change := by simp [site, List.mem_flatMap]
theorem site_read {l : List Nat} {g} : g ∈ (site W l).read ↔ ∃ j ∈ l, g ∈ (W j).does.read := by simp [site, List.mem_flatMap]
theorem site_back {l : List Nat} : (site W l).back = true ↔ ∃ j ∈ l, (W j).does.back = true := by simp [site, List.any_eq_true]
theorem said_ok {D E : Does} {old} (h : said D E old = true) : (∀ g ∈ E.change, g ∈ D.change) ∧ (∀ g ∈ E.read, g ∈ D.read) ∧ (E.back = true → old = true → D.back = true) := by
  simp only [said, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  exact ⟨h.1.1, h.1.2, fun a b => by have := h.2; simpa [a, b] using this⟩
theorem names_mem {a : Nat → Option Nat} {i v} (l : i < 4) (e : a i = some v) : v ∈ names a := List.mem_filterMap.2 ⟨i, List.mem_range.2 l, e⟩
theorem args_lt {f x y c i v} (e : args f x y c i = some v) : i < 4 := by
  unfold args at e
  match i with
  | 0 | 1 | 2 | 3 => omega
  | n+4 => simp at e

def Good (pr : Prog) (N : Nat) (W : Nat → Info) (values : List Nat) (k : Nat) (P : Nat → Val) (slot : Option Nat) (st₀ : State) (B : Abs) : Res → Prop
  | .ok s r => Inv P st₀.next N values B s r ∧ Fr (full W k slot) P st₀ s ∧ r.slot = slot
  | .bad => False
  | .out => True
theorem step_ok {pr : Prog} {k slot st₀ B B' r f} (h : Good pr N W values k P slot st₀ B r)
    (g : ∀ s ρ, Inv P st₀.next N values B s ρ → Fr (full W k slot) P st₀ s → ρ.slot = slot → Good pr N W values k P slot st₀ B' (f s ρ)) :
    Good pr N W values k P slot st₀ B' (r.then f) := by
  cases r with
  | ok s ρ => exact g s ρ h.1 h.2.1 h.2.2
  | bad => exact h
  | out => trivial

theorem run_ok {pr : Prog} (big : 4 ≤ N) (all : ∀ k fn, pr.funs[k]? = some fn → ∃ I, chkFun pr .all N W values k fn I = true) :
    ∀ {n s k P slot I A B I' st₀ st ρ}, chk pr .all N W values k s I A = some (B, I') → Inv P st₀.next N values A st ρ → Fr (full W k slot) P st₀ st →
      (∀ i, ∀ m ∈ (P i).refs, st₀.live m = true ∧ m < st₀.next ∧ ¬ May (full W k slot) P st₀ m) → ρ.slot = slot → (∀ c, slot = some c → c ∈ (W k).gets) →
      Good pr N W values k P slot st₀ B (run pr n s st ρ)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | n+1, s, k, P, slot, I, A, B, I', st₀, st, ρ, h, i, fr, safe, sl, gs => by
    have old : ∀ {s'}, Fr (full W k slot) P st₀ s' → ∀ i, ∀ m ∈ (P i).refs, s'.live m = true := fun f i m mm => f.live m (safe i m mm).2.1 (safe i m mm).1 (safe i m mm).2.2
    have inD : ∀ {g}, g ∈ (W k).does.change → g ∈ (full W k slot).change := fun m => site_change.2 ⟨k, by simp, m⟩
    have inR : ∀ {g}, g ∈ (W k).does.read → g ∈ (full W k slot).read := fun m => site_read.2 ⟨k, by simp, m⟩
    have inB : (W k).does.back = true → (full W k slot).back = true := fun m => site_back.2 ⟨k, by simp, m⟩
    cases s with
    | skip => cases h; exact ⟨i, fr, sl⟩
    | seq a b =>
      simp only [chk, Option.bind_eq_some_iff] at h
      obtain ⟨⟨B₁, I₁⟩, h₁, h₂⟩ := h
      exact step_ok (run_ok big all h₁ i fr safe sl gs) fun s r i fr sl => run_ok big all h₂ i fr safe sl gs
    | choice a b =>
      simp only [chk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨⟨B₁, I₁⟩, h₁, ⟨B₂, I₂⟩, h₂, e⟩ := h
      cases e
      have co : st.coin.2.live = st.live ∧ st.coin.2.glob = st.glob ∧ st.coin.2.wr = st.wr ∧ st.coin.2.next = st.next := by
        unfold State.coin; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
      have i' := i.same co.1 co.2.1 co.2.2.1 co.2.2.2
      have fr' := fr.same co.1 co.2.1 co.2.2.1 co.2.2.2
      simp only [run]; split
      · have := run_ok (n := n) big all h₁ i' fr' safe sl gs
        cases e : run pr n a st.coin.2 ρ with
        | ok => rw [e] at this; exact ⟨meet_l this.1, this.2⟩
        | bad => rw [e] at this; exact this
        | out => trivial
      · have := run_ok (n := n) big all h₂ i' fr' safe sl gs
        cases e : run pr n b st.coin.2 ρ with
        | ok => rw [e] at this; exact ⟨meet_r this.1, this.2⟩
        | bad => rw [e] at this; exact this
        | out => trivial
    | loop a =>
      have co : st.coin.2.live = st.live ∧ st.coin.2.glob = st.glob ∧ st.coin.2.wr = st.wr ∧ st.coin.2.next = st.next := by
        unfold State.coin; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
      have fr' := fr.same co.1 co.2.1 co.2.2.1 co.2.2.2
      cases I with
      | nil => simp [chk] at h
      | cons J I =>
        simp only [chk] at h; split at h
        · rename_i l
          simp only [Option.bind_eq_some_iff] at h
          obtain ⟨⟨B₁, I₁⟩, h₁, h⟩ := h
          simp only at h; split at h
          · rename_i l'
            cases h
            have i' := (le_ok i l).same co.1 co.2.1 co.2.2.1 co.2.2.2
            simp only [run]; split
            · refine step_ok (run_ok big all h₁ i' fr' safe sl gs) fun s r i fr sl => ?_
              have re : le N B B = true := by
                simp only [le, List.all_eq_true, Bool.and_eq_true]; intro x _
                refine ⟨?_, fun s m => by simpa using m⟩
                cases B.d x with
                | none => rfl
                | some l =>
                  simp only [leD, List.all_eq_true]; intro s m
                  refine List.any_eq_true.2 ⟨s, m, ?_⟩
                  cases s <;> simp [le1]
              exact run_ok (I := B :: I) (I' := I') (B := B) big all (by simp only [chk, re, ite_true, h₁, Option.bind_some, l']) (le_ok i l') fr safe sl gs
            · exact ⟨i', fr', sl⟩
          · cases h
        · cases h
    | get x g w =>
      simp only [chk] at h; split at h
      · rename_i c; cases h
        refine ⟨put_ok (new_ok i) c.1 c.2 (fun g h m => by cases m) (fun l e m mm => ?_) (fun k m => by cases m) (fun k m => by cases m), fr.trans new_fr, sl⟩
        cases e
        simp only [Val.refs, List.mem_singleton] at mm; subst mm
        refine ⟨by simp [State.new], Nat.lt_succ_self _, _, List.mem_singleton.2 rfl, i.base, by simp [State.new], by simp [State.new], fun v h m _ => ?_⟩
        simp only [Rule.all, ite_true, List.mem_range]
        by_cases q : v < N
        · exact q
        · exfalso
          simp only [Env.set] at m
          rw [ite_eq_right (by omega), i.high v (Nat.not_lt.1 q)] at m; cases m
      · cases h
    | pair x y z =>
      simp only [chk] at h; split at h
      · rename_i c; cases h
        have yo : Young A ρ [y, z] (.pair (ρ.v y) (ρ.v z)) := fun g h m => .inl <| by
          rcases List.mem_append.1 m with m | m
          · exact ⟨y, by simp, m⟩
          · exact ⟨z, by simp, m⟩
        refine ⟨put_ok i c.1 c.2 yo (add_ok (taken_ok i yo) (taken_ok i yo)) (fun k m => ?_) (fun k m => ?_), fr, sl⟩
        · rcases List.mem_append.1 m with m | m
          · obtain ⟨s, ms, q⟩ := i.m y k m; exact ⟨s, List.mem_append_left _ ms, q⟩
          · obtain ⟨s, ms, q⟩ := i.m z k m; exact ⟨s, List.mem_append_right _ ms, q⟩
        · rcases List.mem_append.1 m with m | m
          · exact i.codes y k m
          · exact i.codes z k m
      · cases h
    | part x y =>
      simp only [chk] at h; split at h
      · rename_i c; cases h
        have co : st.coin.2.live = st.live ∧ st.coin.2.glob = st.glob ∧ st.coin.2.wr = st.wr ∧ st.coin.2.next = st.next := by
          unfold State.coin; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
        have main : ∀ {s : State} {v : Val}, Inv P st₀.next N values A s ρ → (∀ m ∈ v.refs, m ∈ (ρ.v y).refs) → (∀ m ∈ v.marks, m ∈ (ρ.v y).marks) → (∀ m ∈ v.codes, m ∈ (ρ.v y).codes) →
            Inv P st₀.next N values (put A x [y] (taken A x [y] y) (A.m y)) s (ρ.set x v) := fun {s v} i a b d =>
          have yo : Young A ρ [y] v := fun g h m => .inl ⟨y, by simp, b _ m⟩
          put_ok i c.1 c.2 yo (fun l e n m => taken_ok i yo l e n (a n m)) (fun k m => i.m y k (b k m)) (fun k m => i.codes y k (d k m))
        simp only [run]; split
        · rename_i a b e
          refine ⟨main (i.same co.1 co.2.1 co.2.2.1 co.2.2.2) ?_ ?_ ?_, fr.same co.1 co.2.1 co.2.2.1 co.2.2.2, sl⟩ <;> intro m mm <;> rw [e] <;> split at mm <;> simp [Val.refs, Val.marks, Val.codes, mm]
        · exact ⟨main i (fun _ m => m) (fun _ m => m) (fun _ m => m), fr, sl⟩
      · cases h
    | code x j =>
      simp only [chk] at h; split at h
      · rename_i c; cases h
        exact ⟨put_ok i c.1 c.2.1 (fun g h m => by cases m) (fun l e m mm => by cases mm) (fun k m => by cases m) (fun k m => by simp [Val.codes] at m; subst m; exact c.2.2), fr, sl⟩
      · cases h
    | table x =>
      simp only [chk] at h; split at h
      · rename_i c; cases h
        have c' := List.all_eq_true.1 (c.2.2 rfl)
        simp only [run]; split
        · rename_i mt
          exact ⟨put_ok i c.1 c.2.1 (fun g h m => by cases m) (fun l e m mm => by cases mm) (fun k m => by cases m) (fun k m => by simp [Val.codes] at m; subst m; simpa using c' _ mt), fr, sl⟩
        · trivial
      · cases h
    | change g =>
      simp only [chk] at h; split at h
      · rename_i c; cases h
        have f : Fr ⟨[g], [], false⟩ (fun _ => .unit) st (st.kill fun n => st.glob n == g) := kill_fr fun n _ e => .inl (by simpa using e)
        have u := (up fr f (fun g' m => by simp at m; subst m; exact inD (by simpa using c)) (fun g m => by cases m) (fun e => by cases e)).2
        exact ⟨after_ok i (fun _ m => m) (fun _ m => m) (fun m => m) (fun _ _ m => by cases m) f (old u), u, sl⟩
      · cases h
    | read g =>
      simp only [chk] at h; split at h
      · rename_i c; cases h
        have f : Fr ⟨[], [g], false⟩ (fun _ => .unit) st (st.kill fun n => st.glob n == g && st.wr n) := kill_fr fun n _ e => .inr (.inl (by simp at e; simp [e]))
        have u := (up fr f (fun g m => by cases m) (fun g' m => by simp at m; subst m; exact inR (by simpa using c)) (fun e => by cases e)).2
        exact ⟨after_ok i (fun _ m => m) (fun _ m => m) (fun m => m) (fun _ _ m => by cases m) f (old u), u, sl⟩
      · cases h
    | mark x g =>
      simp only [chk] at h; split at h
      · rename_i c; cases h
        refine ⟨put_ok i c.1 c.2 (fun g h m => .inr fun y l e n mn => ?_) (fun l e m mm => by cases mm) (fun k m => ⟨_, List.mem_singleton.2 rfl, ?_⟩) (fun k m => by cases m), fr, sl⟩
        · simp [Val.marks] at m; rw [m.2]; exact (i.d y l e n mn).2.1
        · simp [Val.marks] at m; subst m; exact ⟨rfl, i.base⟩
      · cases h
    | back x =>
      simp only [chk] at h; split at h
      · rename_i c; cases h
        have f : Fr ⟨[], [], true⟩ (fun _ => ρ.v x) st (st.kill (ended (ρ.v x) st)) := kill_fr fun n _ e => by
          obtain ⟨⟨g, h⟩, m, e⟩ := List.any_eq_true.1 e
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at e
          exact .inr (.inr ⟨rfl, 0, h, by rw [← e.1]; exact m, e.2⟩)
        have u := (up fr f (fun g m => by cases m) (fun g m => by cases m) (fun _ _ m mm => by
          obtain ⟨s, ms, is⟩ := i.m x m mm
          refine ⟨s, is, fun e => inB ?_⟩
          have : (A.m x).any Mk.isGot = true := List.any_eq_true.2 ⟨s, ms, e⟩
          simpa [this] using c)).2
        exact ⟨after_ok i (fun _ m => m) (fun _ m => m) (fun m => m) (fun _ m mm => ⟨x, by simp, mm⟩) f (old u), u, sl⟩
      · cases h
    | use x =>
      simp only [chk] at h; split at h
      · rename_i c; cases h
        obtain ⟨l, e⟩ := Option.isSome_iff_exists.1 c
        have : (ρ.v x).refs.all st.live = true := List.all_eq_true.2 fun m mm => (i.d x l e m mm).1
        simp only [run, this, ite_true]; exact ⟨i, fr, sl⟩
      · cases h
    | call r f x y c =>
      have r₁ : Rule.all.args = true := rfl
      have r₂ : Rule.all.handed = true := rfl
      have r₃ : Rule.all.same = true := rfl
      simp only [chk, r₁, r₂, r₃, ite_true, Bool.not_true, Bool.false_or] at h; split at h
      · rename_i co
        obtain ⟨lt, ne, us, sf, sc, sg⟩ := co
        cases h
        simp only [run]; split
        · trivial
        · rename_i j ej
          split
          · trivial
          · rename_i fn hf
            -- who is called, and what it was handed
            have hj : j ∈ who .all W values k f := by
              cases f with
              | fn j' => simp [callee] at ej; simp [who, ej]
              | val x' =>
                simp only [callee] at ej; split at ej
                · rename_i e; simp at ej; subst ej; exact i.codes x' _ (by rw [e]; simp [Val.codes])
                · cases ej
              | mine => simp only [callee, sl] at ej; simpa [who, Rule.all] using gs j ej
            have hc : ∀ d, handed ρ c = some d → d ∈ hands W k c := by
              intro d e
              cases c with
              | none => cases e
              | here d' _ => simp [handed] at e; simp [hands, e]
              | mine => simp only [handed, sl] at e; exact gs d e
            have hb : ∀ j' ∈ [j] ++ (handed ρ c).toList, j' ∈ who .all W values k f ++ hands W k c := by
              intro j' m
              rcases List.mem_append.1 m with m | m
              · simp at m; subst m; exact List.mem_append_left _ hj
              · exact List.mem_append_right _ (hc j' (by simpa using m))
            have oldm : ∀ i' m, m ∈ (vals ρ (args f x y c) i').marks → ∃ v ∈ names (args f x y c), m ∈ (ρ.v v).marks := by
              intro i' m mm
              simp only [vals] at mm; split at mm
              · rename_i v e; exact ⟨v, names_mem (args_lt e) e, mm⟩
              · cases mm
            have cl : ∀ j' ∈ [j] ++ (handed ρ c).toList, j' ∈ slot.toList ∨ ((∀ g ∈ (W j').does.change, g ∈ (W k).does.change) ∧ (∀ g ∈ (W j').does.read, g ∈ (W k).does.read) ∧
                ((W j').does.back = true → (names (args f x y c)).any (fun v => (A.m v).any Mk.isGot) = true → (W k).does.back = true)) := by
              intro j' m
              rcases List.mem_append.1 m with m | m
              · simp at m; subst m
                have one : said (W k).does (site W (who .all W values k f)) ((names (args f x y c)).any fun v => (A.m v).any Mk.isGot) = true →
                    j' ∈ slot.toList ∨ ((∀ g ∈ (W j').does.change, g ∈ (W k).does.change) ∧ (∀ g ∈ (W j').does.read, g ∈ (W k).does.read) ∧
                      ((W j').does.back = true → (names (args f x y c)).any (fun v => (A.m v).any Mk.isGot) = true → (W k).does.back = true)) := fun q =>
                  have q := said_ok q
                  .inr ⟨fun g m => q.1 g (site_change.2 ⟨j', hj, m⟩), fun g m => q.2.1 g (site_read.2 ⟨j', hj, m⟩), fun a b => q.2.2 (site_back.2 ⟨j', hj, a⟩) b⟩
                cases f with
                | mine => simp only [callee, sl] at ej; exact .inl (by simp [ej])
                | fn => exact one sf
                | val => exact one sf
              · have m : handed ρ c = some j' := by simpa using m
                cases c with
                | none => cases m
                | here d v => simp [handed] at m; subst m; simp only [saidOf, r₂, Bool.not_true, Bool.false_or] at sc; exact .inr (said_ok sc)
                | mine => simp only [handed, sl] at m; exact .inl (by simp [m])
            have e₁ : ∀ g ∈ (full W j (handed ρ c)).change, g ∈ (full W k slot).change := fun g m => by
              obtain ⟨j', mj, m⟩ := site_change.1 m
              rcases cl j' mj with q | q
              · exact site_change.2 ⟨j', List.mem_append_right _ q, m⟩
              · exact inD (q.1 g m)
            have e₂ : ∀ g ∈ (full W j (handed ρ c)).read, g ∈ (full W k slot).read := fun g m => by
              obtain ⟨j', mj, m⟩ := site_read.1 m
              rcases cl j' mj with q | q
              · exact site_read.2 ⟨j', List.mem_append_right _ q, m⟩
              · exact inR (q.2.1 g m)
            have e₃ : (full W j (handed ρ c)).back = true → ∀ i', ∀ m ∈ (vals ρ (args f x y c) i').marks, ∃ s, IsMk P st₀.next s m ∧ (s.isGot = true → (full W k slot).back = true) := fun b i' m mm => by
              obtain ⟨v, mv, mm⟩ := oldm i' m mm
              obtain ⟨s, ms, is⟩ := i.m v m mm
              refine ⟨s, is, fun e => ?_⟩
              obtain ⟨j', mj, b⟩ := site_back.1 b
              rcases cl j' mj with q | q
              · exact site_back.2 ⟨j', List.mem_append_right _ q, b⟩
              · exact inB (q.2.2 b (List.any_eq_true.2 ⟨v, mv, List.any_eq_true.2 ⟨s, ms, e⟩⟩))
            have s₁ : ∀ g ∈ (full W j (handed ρ c)).change, g ∈ (site W (who .all W values k f ++ hands W k c)).change := fun g m => by
              obtain ⟨j', mj, m⟩ := site_change.1 m; exact site_change.2 ⟨j', hb j' mj, m⟩
            have s₂ : ∀ g ∈ (full W j (handed ρ c)).read, g ∈ (site W (who .all W values k f ++ hands W k c)).read := fun g m => by
              obtain ⟨j', mj, m⟩ := site_read.1 m; exact site_read.2 ⟨j', hb j' mj, m⟩
            have s₃ : (full W j (handed ρ c)).back = true → (site W (who .all W values k f ++ hands W k c)).back = true := fun m => by
              obtain ⟨j', mj, m⟩ := site_back.1 m; exact site_back.2 ⟨j', hb j' mj, m⟩
            -- the callee
            obtain ⟨I₂, ch⟩ := all j fn hf
            simp only [chkFun] at ch; split at ch
            · rename_i B₂ I₃ h₂
              have g := run_ok (n := n) (P := vals ρ (args f x y c)) (slot := handed ρ c) (st₀ := st) (st := st) (ρ := ⟨vals ρ (args f x y c), handed ρ c⟩) big all h₂
                (by
                  have hi : ∀ i', 4 ≤ i' → vals ρ (args f x y c) i' = .unit := by
                    intro i' l; simp only [vals]; split
                    · rename_i v e; have := args_lt e; omega
                    · rfl
                  refine ⟨Nat.le_refl _, fun i' l e m mm => ?_, fun i' m mm => ?_, fun i' m mm => ?_, fun i' l => hi i' (by omega), rfl⟩
                  · by_cases q : i' < 4
                    · simp only [start, q, ite_true, Option.some.injEq] at e; subst e
                      refine ⟨?_, ?_, _, List.mem_singleton.2 rfl, mm⟩ <;> simp only [vals] at mm <;> split at mm
                      · rename_i v e
                        have u := List.all_eq_true.1 us v (names_mem (args_lt e) e)
                        obtain ⟨l, el⟩ := Option.isSome_iff_exists.1 u
                        simp only [after] at el; split at el
                        · rename_i l' el'; exact (i.d v l' el' m mm).1
                        · cases el
                      · cases mm
                      · rename_i v e
                        have u := List.all_eq_true.1 us v (names_mem (args_lt e) e)
                        obtain ⟨l, el⟩ := Option.isSome_iff_exists.1 u
                        simp only [after] at el; split at el
                        · rename_i l' el'; exact (i.d v l' el' m mm).2.1
                        · cases el
                      · cases mm
                    · have mm := mm; simp only [hi i' (by omega)] at mm; cases mm
                  · by_cases q : i' < 4
                    · simp only [start, q, ite_true]; exact ⟨_, List.mem_singleton.2 rfl, mm⟩
                    · have mm := mm; simp only [hi i' (by omega)] at mm; cases mm
                  · simp only [vals] at mm; split at mm
                    · rename_i v e; exact i.codes v m mm
                    · cases mm)
                .refl
                (fun i' m mm => by
                  simp only [vals] at mm; split at mm
                  · rename_i v e
                    have u := List.all_eq_true.1 us v (names_mem (args_lt e) e)
                    obtain ⟨l, el⟩ := Option.isSome_iff_exists.1 u
                    simp only [after] at el; split at el
                    · rename_i l' el'
                      split at el
                      · cases el
                      · rename_i nd
                        obtain ⟨a₁, a₂, s, ms, is⟩ := i.d v l' el' m mm
                        refine ⟨a₁, a₂, ?_⟩
                        cases s with
                        | got i₀ =>
                          have sa := safe i₀ m is
                          exact fun q => sa.2.2 ((up fr (.refl (E := full W j (handed ρ c)) (P := vals ρ (args f x y c))) e₁ e₂ e₃).1 m sa.2.1 q)
                        | new g w S =>
                          refine not_dies i s₁ s₂ s₃ (fun i' m mm => oldm i' m mm) is ?_
                          cases q : dies _ _ A (.new g w S) with
                          | false => rfl
                          | true => exact absurd (List.any_eq_true.2 ⟨_, ms, q⟩) nd
                    · cases el
                  · cases mm)
                rfl
                (fun d e => by simpa using List.all_eq_true.1 (List.all_eq_true.1 sg j hj) d (hc d e))
              generalize run pr n fn.body st _ = res at g
              cases res with
              | bad => exact g
              | out => trivial
              | ok s' ρ' =>
                obtain ⟨g₁, g₂, _⟩ := g
                have u := (up fr g₂ e₁ e₂ e₃).2
                have ia := after_ok i s₁ s₂ s₃ (fun i' m mm => oldm i' m mm) g₂ (old u)
                simp only [fits, Bool.and_eq_true] at ch
                obtain ⟨fr₁, fm⟩ := ch
                -- marks of the result
                have rm : ∀ m ∈ (ρ'.v fn.out).marks, (∃ i' v, args f x y c i' = some v ∧ Mk.got i' ∈ (W j).marks ∧ m ∈ (ρ.v v).marks) ∨ (∃ g, Mk.own g ∈ (W j).marks ∧ m.1 = g ∧ st.next ≤ m.2) := by
                  intro m mm
                  obtain ⟨s, ms, is⟩ := g₁.m _ m mm
                  have ms := List.all_eq_true.1 fm s ms
                  cases s with
                  | got i' =>
                    simp only [IsMk, vals] at is; split at is
                    · rename_i v e; exact .inl ⟨i', v, e, by simpa using ms, is⟩
                    · cases is
                  | own g => exact .inr ⟨g, by simpa using ms, is⟩
                have yo : Young (after (site W (who .all W values k f ++ hands W k c)) (names (args f x y c)) A) ρ (come W (args f x y c) (who .all W values k f)) (ρ'.v fn.out) := by
                  intro g h m
                  rcases rm _ m with ⟨i', v, e, mk, mv⟩ | ⟨g', _, _, l⟩
                  · exact .inl ⟨v, List.mem_flatMap.2 ⟨j, hj, List.mem_filterMap.2 ⟨_, mk, e⟩⟩, mv⟩
                  · refine .inr fun y l' e m' mm => ?_
                    simp only [after] at e; split at e
                    · rename_i l₀ e₀; exact Nat.lt_of_lt_of_le (i.d y l₀ e₀ m' mm).2.1 l
                    · cases e
                refine ⟨put_ok ia lt ne yo (fun l e m mm => ?_) (fun m mm => ?_) (fun m mm => g₁.codes _ m mm), u, sl⟩
                · -- refs of the result
                  split at fr₁
                  · cases fr₁
                  · rename_i l₂ el₂
                    obtain ⟨a₁, a₂, s, ms, is⟩ := g₁.d _ l₂ el₂ m mm
                    refine ⟨a₁, a₂, ?_⟩
                    have q := List.all_eq_true.1 fr₁ s ms
                    have fo := fun s' (ms' : s' ∈ (W j).refs) => fold_ok _ e s' (List.mem_flatMap.2 ⟨j, hj, ms'⟩)
                    cases s with
                    | got i' =>
                      obtain ⟨k', ek, sub⟩ := fo _ (by simpa using q)
                      simp only [Is, vals] at is; split at is
                      · rename_i v ev
                        simp only [ev] at ek
                        obtain ⟨_, _, s, ms, is⟩ := taken_ok ia yo k' ek m is
                        exact ⟨s, sub _ ms, is⟩
                      · cases is
                    | new g w S =>
                      obtain ⟨k', ek, sub⟩ := fo _ (by simpa using q)
                      cases ek
                      refine ⟨_, sub _ (List.mem_singleton.2 rfl), Nat.le_trans i.base is.1, is.2.1, is.2.2.1, fun v h mv _ => ?_⟩
                      simp only [Rule.all, ite_true, List.mem_range]
                      by_cases q : v < N
                      · exact q
                      · exfalso
                        simp only [Env.set] at mv
                        rw [ite_eq_right (by omega), i.high v (Nat.not_lt.1 q)] at mv; cases mv
                · rcases rm m mm with ⟨i', v, e, mk, mv⟩ | ⟨g', mk, e, l⟩
                  · obtain ⟨s, ms, is⟩ := i.m v m mv
                    exact ⟨s, List.mem_flatMap.2 ⟨j, hj, List.mem_flatMap.2 ⟨_, mk, by simpa [e, after] using ms⟩⟩, is⟩
                  · exact ⟨.own g', List.mem_flatMap.2 ⟨j, hj, List.mem_flatMap.2 ⟨_, mk, by simp⟩⟩, e, Nat.le_trans i.base l⟩
            · cases ch
      · cases h

/-- All functions are as `W` says, the first one gets nothing and nobody hands it a closure. -/
def check (R : Rule) (N : Nat) (W : Nat → Info) (values : List Nat) (I : Nat → List Abs) (pr : Prog) : Bool :=
  decide (4 ≤ N) && (List.range pr.funs.length).all fun k => match pr.funs[k]? with
    | some fn => chkFun pr R N W values k fn (I k)
    | none => true
def init (orc : List Bool) : State := ⟨fun _ => false, fun _ => 0, fun _ => false, 0, orc⟩
/-- **No dead ref is used**, in any function, by any calls and recursion, for any number of steps. -/
theorem calls_safe {pr : Prog} {I main} (h : check .all N W values I pr = true) (m : main ∈ pr.funs) (n orc) :
    run pr n main.body (init orc) ⟨fun _ => .unit, none⟩ ≠ .bad := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  have all : ∀ k fn, pr.funs[k]? = some fn → ∃ I, chkFun pr .all N W values k fn I = true := fun k fn e => by
    have := List.all_eq_true.1 h.2 k (List.mem_range.2 (List.getElem?_eq_some_iff.1 e).1)
    rw [e] at this; exact ⟨_, this⟩
  obtain ⟨k, e⟩ := List.getElem?_of_mem m
  obtain ⟨J, c⟩ := all k main e
  simp only [chkFun] at c; split at c
  · rename_i B I' hc
    have g := run_ok (n := n) (P := fun _ => .unit) (slot := none) (st₀ := init orc) (st := init orc) (ρ := ⟨fun _ => .unit, none⟩) h.1 all hc
      ⟨Nat.le_refl _, fun _ _ _ _ m => (by cases m), fun _ _ m => (by cases m), fun _ _ m => (by cases m), fun _ _ => rfl, rfl⟩ .refl (fun _ _ m => by cases m) rfl (fun _ e => by cases e)
    intro b; rw [b] at g; exact g
  · cases c
#print axioms calls_safe
end Ku.Call
