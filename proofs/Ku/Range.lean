/-!
# Whether a range check may be left out: the core of what the ku version works out

The same steps as in `self/lower/src/bounds.ku`, with its numbers of 16 bits.

- All that is known has the form `a + d <= b`, where `a` and `b` are variables or 0. A slice is the variable of its length.
- It works with signed numbers of 16 bits. `BIG` and `LEAST` mean "not known".
- `Exp.act` is an expression that changes a variable on its way, `{ x = a  b }`.
- `Exp.check a n upto sure` checks an index. With `sure` it is left out; `bad` if it is outside all the same.
-/
namespace Ku.Range
set_option autoImplicit false
def LEAST : Int := -32768
def BIG : Int := 32767
/-- What was wrong before, one by one. -/
structure Rule where
  /-- when the right side changes variables, nothing is said about the left one -/
  order : Bool
  /-- when the divisor may be 0, nothing is said about quotient and remainder -/
  zero : Bool
  /-- `BIG` (not known) is not taken for an exact number -/
  exact : Bool
  /-- lower and upper ends are added each in its own way -/
  down : Bool
def Rule.all : Rule := ⟨true, true, true, true⟩
/-- How both were added before. -/
def sum (a b : Int) : Int :=
  if a = BIG ∨ b = BIG then BIG else if a = LEAST ∨ b = LEAST then LEAST
  else if a + b > BIG then BIG else if a + b < LEAST then LEAST else a + b
/-- Adds lower ends. `LEAST` is "not known". The result is from `LEAST` to `BIG - 1`. -/
def low (R : Rule) (a b : Int) : Int := if !R.down then sum a b else
  if a = LEAST ∨ b = LEAST then LEAST else if a + b ≥ BIG then BIG - 1 else if a + b < LEAST then LEAST else a + b
/-- `~a`: it turns lower and upper ends around, and is 1 off. -/
def inv (a : Int) : Int := -a - 1
/-- Adds upper ends. `BIG` is "not known". The result is from `LEAST + 1` to `BIG`. -/
def high (R : Rule) (a b : Int) : Int := if !R.down then sum a b else inv (low R (low R (inv a) (inv b)) 1)
/-- `0 - a`. In 16 bits, `LEAST` stays `LEAST`. -/
def neg (a : Int) : Int := if a = LEAST then LEAST else -a

inductive Ty | u16 | i16
  deriving DecidableEq
def Ty.lo : Ty → Int
  | .u16 => 0
  | .i16 => -32768
def Ty.hi : Ty → Int
  | .u16 => 65535
  | .i16 => 32767
def wrap : Ty → Int → Int
  | .u16, x => x % 65536
  | .i16, x => (x + 32768) % 65536 - 32768
inductive Op | add | sub | mul | div | rem
  deriving DecidableEq
inductive Exp
  | lit (t : Ty) (n : Int)
  | var (x : Nat)
  | bin (o : Op) (a b : Exp)
  | cast (t : Ty) (a : Exp)
  /-- `{ x = a  b }` -/
  | act (x : Nat) (a b : Exp)
  /-- whether `a` is less than `n` (or, with `upto`, at most `n`); its value is `a` -/
  | check (a n : Exp) (upto sure : Bool)
inductive Cmp | eq | ne | lt | le
  deriving DecidableEq
inductive Cond
  | cmp (o : Cmp) (a b : Exp)
  | not (c : Cond)
  | and (c d : Cond)
  | or (c d : Cond)
structure Fact where
  a : Option Nat
  b : Option Nat
  d : Int
  deriving DecidableEq
abbrev Facts := List Fact
/-- `none`: nobody comes here. -/
abbrev At := Option Facts
inductive Stmt
  | skip
  | seq (a b : Stmt)
  | set (x : Nat) (e : Exp)
  | eval (e : Exp)
  | if_ (c : Cond) (a b : Stmt)
  /-- `I`: what holds at the start of every turn. The compiler finds it by itself. -/
  | loop (I : Facts) (c : Cond) (s : Stmt)

/-! ## What happens -/
abbrev Env := Nat → Int
def Env.set (ρ : Env) (x : Nat) (v : Int) : Env := fun y => if y = x then v else ρ y
inductive Res (α : Type)
  | ok (v : α) (ρ : Env)
  /-- a check stopped it -/
  | trap
  /-- a check was left out, and the index was outside -/
  | bad
  | out
def Res.isBad {α : Type} : Res α → Bool
  | .bad => true
  | _ => false
def Res.then {α β : Type} (r : Res α) (f : α → Env → Res β) : Res β := match r with
  | .ok v ρ => f v ρ
  | .trap => .trap
  | .bad => .bad
  | .out => .out
section
-- `Γ`: the types of the variables. `z`: a number divided by 0 (any).
variable (Γ : Nat → Ty) (z : Int → Int)
def ty : Exp → Ty
  | .lit t _ => t
  | .var x => Γ x
  | .bin _ a _ => ty a
  | .cast t _ => t
  | .act _ _ b => ty b
  | .check a _ _ _ => ty a
def arith : Op → Int → Int → Int
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .div, x, y => if y = 0 then z x else x.tdiv y
  | .rem, x, y => if y = 0 then x else x.tmod y
def ev : Exp → Env → Res Int
  | .lit t n, ρ => .ok (wrap t n) ρ
  | .var x, ρ => .ok (ρ x) ρ
  | .bin o a b, ρ => (ev a ρ).then fun x ρ => (ev b ρ).then fun y ρ => .ok (wrap (ty Γ a) (arith z o x y)) ρ
  | .cast t a, ρ => (ev a ρ).then fun x ρ => .ok (wrap t x) ρ
  | .act x a b, ρ => (ev a ρ).then fun v ρ => ev b (ρ.set x (wrap (Γ x) v))
  | .check a n upto sure, ρ => (ev a ρ).then fun x ρ => (ev n ρ).then fun m ρ =>
      if 0 ≤ x ∧ x + (if upto then 0 else 1) ≤ m then .ok x ρ else if sure then .bad else .trap
def Cmp.holds : Cmp → Int → Int → Bool
  | .eq, x, y => x == y
  | .ne, x, y => x != y
  | .lt, x, y => decide (x < y)
  | .le, x, y => decide (x ≤ y)
def evC : Cond → Env → Res Bool
  | .cmp o a b, ρ => (ev Γ z a ρ).then fun x ρ => (ev Γ z b ρ).then fun y ρ => .ok (o.holds x y) ρ
  | .not c, ρ => (evC c ρ).then fun r ρ => .ok (!r) ρ
  | .and c d, ρ => (evC c ρ).then fun r ρ => if r then evC d ρ else .ok false ρ
  | .or c d, ρ => (evC c ρ).then fun r ρ => if r then .ok true ρ else evC d ρ
def run : Nat → Stmt → Env → Res Unit
  | 0, _, _ => .out
  | n+1, s, ρ => match s with
    | .skip => .ok () ρ
    | .seq a b => (run n a ρ).then fun _ ρ => run n b ρ
    | .set x e => (ev Γ z e ρ).then fun v ρ => .ok () (ρ.set x (wrap (Γ x) v))
    | .eval e => (ev Γ z e ρ).then fun _ ρ => .ok () ρ
    | .if_ c a b => (evC Γ z c ρ).then fun r ρ => if r then run n a ρ else run n b ρ
    | .loop I c s => (evC Γ z c ρ).then fun r ρ => if r then (run n s ρ).then fun _ ρ => run n (.loop I c s) ρ else .ok () ρ
end

/-! ## What is known -/
def says (l : Facts) (a b : Option Nat) : Int := if a = b then 0 else match l.find? (fun f => f.a == a && f.b == b) with
  | some f => f.d
  | none => LEAST
section
variable (R : Rule)
def follows (l : Facts) (a b : Option Nat) : Int := if a = b then 0 else
  l.foldl (fun best f => if f.a = a ∧ f.b ≠ b ∧ says l f.b b ≠ LEAST then max best (low R f.d (says l f.b b)) else best) (says l a b)
/-- At most 16 are kept. -/
def add (l : Facts) (a b : Option Nat) (d : Int) : Facts :=
  if a = b ∨ d ≥ BIG ∨ d ≤ LEAST then l
  else if l.any (fun f => f.a == a && f.b == b) then l.map fun f => if f.a = a ∧ f.b = b ∧ d > f.d then { f with d := d } else f
  else if l.length ≥ 16 then l else l ++ [⟨a, b, d⟩]
def forget (l : Facts) (x : Nat) : Facts :=
  let lo := says l none (some x)
  let hi := says l (some x) none
  (l.foldl (fun m f =>
    let m := if f.a = some x ∧ lo ≠ LEAST then add m none f.b (low R lo f.d) else m
    if f.b = some x ∧ hi ≠ LEAST then add m f.a none (low R f.d hi) else m) l).filter fun f => !(f.a == some x || f.b == some x)
def join (l m : Facts) : Facts :=
  (m.foldl (fun l f => if says l f.a f.b = LEAST then add l f.a f.b (follows R l f.a f.b) else l) l).filterMap fun f =>
    let d := follows R m f.a f.b
    if d = LEAST then none else some { f with d := min d f.d }
def joinAt : At → At → At
  | some l, some m => some (join R l m)
  | none, m => m
  | l, none => l
/-- `I` follows from what is known now. -/
def entails (l : At) (I : Facts) : Bool := (I.all fun f => decide (LEAST ≤ f.d) && decide (f.d < BIG)) && match l with
  | some l => I.all fun f => decide (says l f.a f.b ≥ f.d)
  | none => true

/-! ## What can be said about an expression -/
/-- From `lo` to `hi`. With a `v` it is exactly `v + d`. -/
structure Value where
  lo : Int
  hi : Int
  v : Option Nat
  d : Int
variable (Γ : Nat → Ty)
def every (t : Ty) : Value := ⟨t.lo, 32767, none, 0⟩
def plain : Exp → Bool
  | .lit _ _ | .var _ => true
  | .bin _ a b | .check a b _ _ => plain a && plain b
  | .cast _ a => plain a
  | .act _ _ _ => false
def quiet (b : Exp) : Bool := !R.order || plain b
/-- `d` more than what is near still fits the type. -/
def fits (l : Facts) (x : Option Nat) (d more : Int) (t : Ty) : Bool :=
  x.isSome && l.any fun f => f.a == x && decide (f.d ≥ high R d more) && match f.b with
    | some b => t == .u16 || Γ b == t
    | none => false
def plus (l : Facts) (x y : Value) (near : Int) (t : Ty) : Value :=
  let lo := max (low R x.lo y.lo) near
  let hi := high R x.hi y.hi
  if lo < t.lo ∨ lo = LEAST then every t
  else
    let v := if y.lo = y.hi then x.v else none
    if (hi = BIG ∨ hi > 32767) ∧ y.hi > 0 ∧ !fits R Γ l v x.d y.hi t then every t
    else
      let d := low R x.d y.lo
      ⟨lo, hi, if R.exact ∧ (d = BIG - 1 ∨ d = LEAST) then none else v, d⟩
def with_ (l : Facts) (o : Op) (x y : Value) (t : Ty) : Value := match o with
  | .add => if x.lo = x.hi then plus R Γ l y x LEAST t else plus R Γ l x y LEAST t
  | .sub =>
    let near := match x.v, y.v with
      | some v, some w => if R.down then low R (low R (follows R l (some w) (some v)) x.d) (neg y.d) else sum (follows R l (some w) (some v)) (wrap .i16 (x.d - y.d))
      | _, _ => LEAST
    plus R Γ l x { y with lo := if y.hi = BIG then LEAST else neg y.hi, hi := if y.lo = LEAST then BIG else -y.lo } near t
  | .mul => if x.lo < 0 ∨ y.lo < 0 ∨ x.hi > 181 ∨ y.hi > 180 ∨ x.hi * y.hi > 32767 then every t else ⟨0, x.hi * y.hi, none, 0⟩
  | .div => if x.lo < 0 ∨ y.lo ≤ 0 then every t
    else ⟨0, if x.hi = BIG then (if y.lo > 2 then min BIG (65535 / y.lo) else BIG) else x.hi / y.lo, none, 0⟩
  | .rem => if x.lo < 0 ∨ y.lo ≤ 0 then every t
    else ⟨0, if y.hi = BIG then x.hi else min x.hi (y.hi - 1), none, 0⟩
def of (l : Facts) : Exp → Value
  | .lit t n =>
    let n := wrap t n
    if n > 32767 then ⟨BIG - 1, BIG, none, 0⟩ else if R.down then ⟨min n (BIG - 1), max n (LEAST + 1), none, 0⟩ else ⟨n, n, none, 0⟩
  | .var x =>
    let d := says l (some x) none
    ⟨max (Γ x).lo (says l none (some x)), if d = LEAST then 32767 else min 32767 (-d), some x, 0⟩
  | .bin o a b => if quiet R b && ty Γ a == ty Γ b then with_ R Γ l o (of l a) (of l b) (ty Γ a) else every (ty Γ a)
  | .cast t a =>
    let r := of l a
    if r.lo ≥ t.lo ∧ (r.hi ≠ BIG ∨ t = .u16) then r else every t
  | .act _ _ b => of l b
  | .check a n _ _ => if quiet R n then { of l a with lo := max (of l a).lo 0 } else { every (ty Γ a) with lo := 0 }
/-- Whether `e + more <= n` always holds. -/
def under (l : Facts) (n : Value) : Exp → Int → Bool
  | e, more =>
    let x := of R Γ l e
    (decide (x.hi ≠ BIG) && decide (high R x.hi more ≤ n.lo)) ||
    (match x.v, n.v with
      | some v, some w =>
        let d := follows R l (some v) (some w)
        (R.down || decide (d ≠ LEAST)) && decide (high R x.d more ≤ low R n.d d)
      | _, _ => false) ||
    decide (x.lo ≥ 0) && match e with
      | .act _ _ b => under l n b more
      | .cast _ a => decide ((of R Γ l a).lo ≥ 0) && under l n a more
      | .check a b _ _ => quiet R b && decide ((of R Γ l a).lo ≥ 0) && under l n a more
      | .bin o a b => (o == .div || o == .rem) && quiet R b && (
          (o != .div || !R.zero || decide ((of R Γ l b).lo > 0)) && decide ((of R Γ l a).lo ≥ 0) && under l n a more ||
          o == .rem && (!R.zero || decide ((of R Γ l b).lo > 0)) && decide ((of R Γ l a).lo ≥ 0) && decide ((of R Γ l b).lo ≥ 0) && under l n b (more - 1))
      | _ => false
/-- From here on `x + more <= y`: what follows from the upper end, from each other, from the lower end. -/
def learnTop (x y : Value) (more : Int) (l : Facts) : Facts := match x.v with
  | some v => if y.hi = BIG then l else add l (some v) none (low R (low R x.d more) (neg y.hi))
  | none => l
def learnBoth (x y : Value) (more : Int) (l : Facts) : Facts := match x.v, y.v with
  | some v, some w => add l (some v) (some w) (low R (low R x.d more) (neg y.d))
  | _, _ => l
def learnLow (x y : Value) (more : Int) (l : Facts) : Facts := match y.v with
  | some w => add l none (some w) (low R (low R x.lo more) (neg y.d))
  | none => l
def learn (l : Facts) (a b : Exp) (more : Int) : Facts :=
  learnLow R (of R Γ l a) (of R Γ l b) more (learnBoth R (of R Γ l a) (of R Γ l b) more (learnTop R (of R Γ l a) (of R Γ l b) more l))
/-- `x` is not `y`, a number just at its end. -/
def notLow (x y : Value) (l : Facts) : Facts := match x.v with
  | some v => if x.lo = y.lo then add l none (some v) (low R (if x.lo = BIG then LEAST else x.lo + 1) (neg x.d)) else l
  | none => l
def notTop (x y : Value) (l : Facts) : Facts := match x.v with
  | some v => if x.hi = y.lo then add l (some v) none (if R.down then low R (x.d + 1) (neg x.hi) else sum x.d (1 - x.hi)) else l
  | none => l
def differs (l : Facts) (a b : Exp) : Facts :=
  if (of R Γ l b).lo ≠ (of R Γ l b).hi then l else notTop R (of R Γ l a) (of R Γ l b) (notLow R (of R Γ l a) (of R Γ l b) l)
def Cond.plain : Cond → Bool
  | .cmp _ a b => Range.plain a && Range.plain b
  | .not c => c.plain
  | .and c d | .or c d => c.plain && d.plain
def assume (l : Facts) : Cond → Bool → Facts
  | .not c, yes => assume l c !yes
  | .and c d, yes => if yes then assume (if !R.order || d.plain then assume l c true else l) d true else l
  | .or c d, yes => if yes then l else assume (if !R.order || d.plain then assume l c false else l) d false
  | .cmp o a b, yes => if quiet R b then match o, yes with
      | .eq, true | .ne, false => learn R Γ (learn R Γ l a b 0) b a 0
      | .ne, true | .eq, false => differs R Γ (differs R Γ l a b) b a
      | .lt, true => learn R Γ l a b 1
      | .lt, false => learn R Γ l b a 0
      | .le, true => learn R Γ l a b 0
      | .le, false => learn R Γ l b a 1
    else l
/-- `e` is not larger than this variable. -/
def most (l : Facts) : Exp → Option Nat
  | .act _ _ b => most l b
  | .bin o a b => if (o == .div || o == .rem) && quiet R b && decide ((of R Γ l a).lo ≥ 0) && decide ((of R Γ l a).d = 0) && (o == .rem || !R.zero || decide ((of R Γ l b).lo > 0))
      then (of R Γ l a).v else none
  | _ => none
/-- `x` becomes `x + d`. What is known moves along. -/
def move (l : Facts) (x : Nat) (d : Int) : Facts := l.map fun f =>
  if f.a = f.b then f  -- the compiler never has this form
  else if f.a = some x then { f with d := if R.down then low R f.d (neg d) else min (sum f.d (neg d)) (BIG - 1) }
  else if f.b = some x then { f with d := if R.down then low R f.d d else min (sum f.d d) (BIG - 1) } else f
/-- `x` became `w + d`. What is known of `w` holds for `x` too. -/
def copy (l : Facts) (x : Nat) (t : Value) : Facts := match t.v with
  | some w => add (add (l.foldl (fun m f =>
      let m := if f.a = some w ∧ f.b ≠ none then add m (some x) f.b (low R f.d (neg t.d)) else m
      if f.b = some w ∧ f.a ≠ none then add m f.a (some x) (low R f.d t.d) else m) l) (some x) (some w) (neg t.d)) (some w) (some x) t.d
  | none => l
def atMost (l : Facts) (x : Nat) : Option Nat → Facts
  | some w => if w = x then l else add l (some x) (some w) 0
  | none => l
/-- `x` becomes `e`, which was worked out just now. -/
def give (l : Facts) (x : Nat) (e : Exp) : Facts :=
  let t := of R Γ l e
  if Γ x ≠ ty Γ e then forget R l x
  else if t.v = some x then move R l x t.d
  else add (add (atMost (copy R (forget R l x) x t) x (most R Γ l e)) none (some x) t.lo) (some x) none (if t.hi = BIG then LEAST else neg t.hi)
/-- This check of an index may be left out. -/
def pass (l : Facts) (a n : Exp) (more : Int) : Bool := quiet R n && decide ((of R Γ l a).lo ≥ 0) && under R Γ l (of R Γ l n) a more
/-- What is known behind a check that was not left out. -/
def after (l : Facts) (a n : Exp) (more : Int) : Facts := if quiet R n then learn R Γ (match (of R Γ l a).v with
  | some v => add l none (some v) (neg (of R Γ l a).d)
  | none => l) a n more else l
/-- `none`: a check is left out that must not be. -/
def vis : Exp → At → Option At
  | .lit _ _, l | .var _, l => some l
  | .cast _ a, l => vis a l
  | .bin _ a b, l => (vis a l).bind (vis b)
  | .act x a b, l => (vis a l).bind fun l => vis b (l.map fun l => give R Γ l x a)
  | .check a n upto sure, l => ((vis a l).bind (vis n)).bind fun l => match l with
    | none => some none
    | some l => if sure then (if pass R Γ l a n (if upto then 0 else 1) then some (some l) else none)
      else some (some (after R Γ l a n (if upto then 0 else 1)))
def visC : Cond → At → Option At
  | .cmp _ a b, l => (vis R Γ a l).bind (vis R Γ b)
  | .not c, l => visC c l
  | .and c d, l => (visC c l).bind fun l => (visC d (l.map fun l => assume R Γ l c true)).map fun m => joinAt R m l
  | .or c d, l => (visC c l).bind fun l => (visC d (l.map fun l => assume R Γ l c false)).map fun m => joinAt R m l
def chk : Stmt → At → Option At
  | .skip, l => some l
  | .seq a b, l => (chk a l).bind (chk b)
  | .set x e, l => (vis R Γ e l).map fun l => l.map fun l => give R Γ l x e
  | .eval e, l => vis R Γ e l
  | .if_ c a b, l => (visC R Γ c l).bind fun l =>
      (chk a (l.map fun l => assume R Γ l c true)).bind fun m => (chk b (l.map fun l => assume R Γ l c false)).map fun n => joinAt R m n
  | .loop I c s, l => if entails l I then (visC R Γ c (some I)).bind fun l =>
      (chk s (l.map fun l => assume R Γ l c true)).bind fun m => if entails m I then some (l.map fun l => assume R Γ l c false) else none
    else none
end

/-! ## Examples -/
def n (k : Int) : Exp := .lit .u16 k
def v (x : Nat) : Exp := .var x
/-- Works out one expression where all these conditions hold. -/
def when (cs : List Cond) (e : Exp) : Stmt := cs.foldr (fun c s => .if_ c s .skip) (.eval e)
def U : Nat → Ty := fun _ => .u16
def ok (R : Rule) (s : Stmt) : Bool := (chk R U s (some [])).isSome
/-- A number divided by 0 is the largest one, as on the 6809. -/
def breaks (s : Stmt) (l : List Int) : Bool := (run U (fun _ => 65535) 30 s (fun x => l.getD x 0)).isBad
def now : Rule := ⟨false, false, false, false⟩
/-- Variable 0 is the length of the array. -/
def inside (e : Exp) : Exp := .check e (v 0) false true
def c1 : Stmt := .if_ (.cmp .lt (v 1) (v 0)) (.seq (.set 3 (.bin .div (v 1) (v 2))) (.eval (inside (v 3)))) .skip
def c2 := when [.cmp .lt (v 1) (v 0)] (inside (.bin .div (v 1) (v 2)))
def c3 := when [] (inside (.bin .rem (v 1) (v 0)))
def c4 := when [.cmp .ne (v 1) (n 32767)] (.check (.bin .div (v 1) (n 1000)) (n 33) false true)
def c5 := when [.cmp .le (n 32000) (v 1), .cmp .le (v 2) (n 255), .cmp .le (v 2) (v 1)]
  (.check (n 10) (.bin .sub (.bin .sub (v 1) (n 32000)) (.bin .add (v 2) (n 1000))) true true)
def c7 := when [.cmp .lt (v 1) (.act 1 (n 200) (n 8))] (.check (v 1) (n 8) false true)
def c25 := when [] (.check (.bin .add (v 1) (.act 1 (n 3) (n 1))) (n 8) false true)
def c24 := when [.cmp .le (v 0) (n 66), .cmp .le (n 32765) (v 1), .cmp .le (n 32766) (v 2), .cmp .le (v 1) (.bin .sub (v 2) (n 5)),
  .cmp .le (v 1) (.bin .add (v 0) (n 32700))] (inside (.bin .sub (.bin .sub (.bin .add (v 1) (n 2)) (n 32760)) (n 32760)))
def e4 := when [] (.check (.bin .div (v 1) (.bin .sub (n 32767) (v 2))) (n 4) false true)
/-- Right: `for i in 0..len { s[i]  s[i / 2] }` -/
def good1 : Stmt := .seq (.set 1 (n 0)) (.loop [⟨none, some 1, 0⟩] (.cmp .lt (v 1) (v 0))
  (.seq (.eval (inside (v 1))) (.seq (.eval (inside (.bin .div (v 1) (n 2)))) (.set 1 (.bin .add (v 1) (n 1))))))
def good2 := when [.cmp .ne (v 0) (n 0)] (inside (.bin .rem (v 1) (v 0)))
def good3 := when [.and (.cmp .le (v 1) (v 2)) (.cmp .le (v 2) (v 0))] (.check (v 1) (v 0) true true)
/-! What was taken before and breaks is refused, and what is right is still taken. -/
#guard [(c1, [4, 2, 0]), (c2, [4, 2, 0]), (c3, [0, 2]), (c4, [0, 60000]), (c5, [0, 33000, 0]), (c7, [0, 0]), (c25, [0, 200]),
  (c24, [65, 32765, 40000]), (e4, [0, 200, 32766])].all fun (s, l) => ok now s && breaks s l && !ok Rule.all s
#guard [(good1, [5]), (good2, [5, 9]), (good3, [5, 2, 4])].all fun (s, l) => ok Rule.all s && !breaks s l
end Ku.Range
