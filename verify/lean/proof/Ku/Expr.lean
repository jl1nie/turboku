import Ku.OwnProof
/-!
# Expressions, and what may stand in them

A block with statements is only all of a right side (`setb`, `declb`). Inside of an expression there
are calls, a branch whose arms are one value each, `?`, a part of a value made on the spot, `&&` and
`||`, and the closure of a chain. `Ex.code` and the rest say what happens in which order, in the
words of `Own`: a value on its way has a variable without a name, which ends where the expression
is left. So all that was proved there holds here (`expr_safe`).
-/
namespace Ku.Own
set_option autoImplicit false

mutual
/-- a value with an owner -/
inductive Ex
  /-- `mk()` -/
  | mk
  /-- `None` -/
  | nil
  | var (x : Nat)
  /-- `if c { a } else { b }` -/
  | ite (c : Cd) (a b : Ex)
  /-- `keep(a, p)`, `peek(p, a)` -/
  | keep (a : Ex) (p : Pl)
  | peek (p : Pl) (a : Ex)
  /-- `may(a)?`: when it leaves, `may` has dropped a -/
  | may (a : Ex)
  /-- `replace(x, a)` -/
  | repl (x : Nat) (a : Ex)
/-- a number -/
inductive Pl
  | one
  /-- `see(&x)` -/
  | see (x : Nat)
  /-- `seen(&x, p)`: p comes between the lending and the look -/
  | seen (x : Nat) (p : Pl)
  /-- `(a, 1).1` -/
  | part (a : Ex)
  /-- `opt()?` -/
  | opt
  /-- `use(a)`, which drops it; `use2(a, p)` -/
  | use (a : Ex)
  | use2 (a : Ex) (p : Pl)
  | ite (c : Cd) (p q : Pl)
  /-- `turns().any(|v| { s  c() })` -/
  | any (s : St)
inductive Cd
  | c
  | and (a b : Cd)
  | or (a b : Cd)
  /-- `p == 1` -/
  | is (p : Pl)
inductive St
  | skip
  | seq (a b : St)
  /-- `x = e` and `x = { s  e }` -/
  | set (x : Nat) (e : Ex)
  | setb (x : Nat) (s : St) (e : Ex)
  /-- `var x: T`, and what follows in the block -/
  | decl (x : Nat) (s : St)
  /-- `eat(e)` -/
  | eat (e : Ex)
  /-- `n += p` -/
  | num (p : Pl)
  /-- `let P(_, _) = x` -/
  | apart (x : Nat)
  | ite (c : Cd) (a b : St)
  | loop (c : Cd) (s : St)
  | brk
  | cont
  | ret
end

/-- Not known yet: `fit` finds it. -/
def open_ : Abs := fun _ => .gone
/-- `n` and what follows it are names that nobody has. -/
def Stmt.done : Stmt := .skip
infixr:60 ";; " => Stmt.seq

mutual
/-- The value comes into `t`. -/
def Ex.code : Ex → Nat → Stmt
  | .mk, t => .new t
  | .nil, t => .clear t
  | .var x, t => .move t x
  | .ite c a b, t => c.code (t + 1) (a.code t) (b.code t)
  | .keep a p, t => a.code t ;; p.code (t + 1)
  | .peek p a, t => p.code (t + 1) ;; a.code t
  | .may a, t => a.code t ;; .choice (.eat t ;; .ret) .skip
  | .repl x a, t => a.code t ;; .swap x t
def Pl.code : Pl → Nat → Stmt
  | .one, _ => .skip
  | .see x, _ => .look x
  | .seen x p, t => .lent x (p.code t)
  | .part a, t => .block t (a.code t ;; .eat t)
  | .opt, _ => .choice .ret .skip
  | .use a, t => .block t (a.code t ;; .eat t)
  | .use2 a p, t => .block t (a.code t ;; p.code (t + 1) ;; .eat t)
  | .ite c p q, t => c.code t (p.code t) (q.code t)
  | .any s, t => .loop open_ open_ (.choice (s.code t ;; .choice .brk .skip) .brk)
/-- One of the two happens. -/
def Cd.code : Cd → Nat → Stmt → Stmt → Stmt
  | .c, _, a, b => .choice a b
  | .and p q, t, a, b => p.code t (q.code t a b) b
  | .or p q, t, a, b => p.code t a (q.code t a b)
  -- the number is 1
  | .is p, t, a, _ => p.code t ;; a
def St.code : St → Nat → Stmt
  | .skip, _ => .skip
  | .seq a b, t => a.code t ;; b.code t
  | .set x e, t => .block t (e.code t ;; .move x t)
  | .setb x s e, t => .block t ((s.code (t + 1) ;; e.code t) ;; .move x t)
  | .decl x s, t => .block x (s.code t)
  | .eat e, t => .block t (e.code t ;; .eat t)
  | .num p, t => p.code t
  | .apart x, _ => .eat x
  | .ite c a b, t => c.code t (a.code t) (b.code t)
  | .loop c s, t => .loop open_ open_ (c.code t (s.code t) .brk)
  | .brk, _ => .brk
  | .cont, _ => .cont
  | .ret, _ => .ret
end

/-- The first of these for which it goes, or as it was. -/
def widen (ok : Abs → Bool) (A : Abs) : List Nat → Abs → Abs
  | [], E => E
  | v :: l, E => widen ok A l (if A v = .held ∧ ok (E.set v .held) then E.set v .held else E)
/-- What holds in front of each loop and behind it. Whatever it finds, `plan` looks at it again. -/
def fit : Stmt → Ctx → Abs → Stmt
  | .seq a b, c, A =>
    let a' := fit a c A
    match plan a' c A with
    | some (_, some B) => .seq a' (fit b c B)
    | _ => .seq a' b
  | .choice a b, c, A => .choice (fit a c A) (fit b c A)
  | .block x s, c, A => .block x (fit s { c with inner := x :: c.inner } (A.set x .gone))
  | .lent x s, c, A => .lent x (fit s c A)
  | .loop _ _ s, c, A =>
    let to (E : Abs) := fit s { inner := [], outer := c.live, turn := some (A, E) } A
    let E := widen (fun E => (plan (.loop A E (to E)) c A).isSome) A c.live open_
    .loop A E (to E)
  | s, _, _ => s

/-! ## Rule 7 of chapter 13
A variable that an expression gives away is there once, closures counted; behind `&&` and `||`
nothing is given away. Of the arms of a branch only one happens. `ment`: how often x is there,
`take`: how often it is given away. -/
mutual
def Ex.ment (x : Nat) : Ex → Nat
  | .mk | .nil => 0
  | .var y => if y = x then 1 else 0
  | .ite c a b => c.ment x + max (a.ment x) (b.ment x)
  | .keep a p | .peek p a => a.ment x + p.ment x
  | .may a => a.ment x
  | .repl y a => (if y = x then 1 else 0) + a.ment x
def Pl.ment (x : Nat) : Pl → Nat
  | .one | .opt => 0
  | .see y => if y = x then 1 else 0
  | .seen y p => (if y = x then 1 else 0) + p.ment x
  | .part a | .use a => a.ment x
  | .use2 a p => a.ment x + p.ment x
  | .ite c p q => c.ment x + max (p.ment x) (q.ment x)
  | .any s => s.ment x
def Cd.ment (x : Nat) : Cd → Nat
  | .c => 0
  | .and a b | .or a b => a.ment x + b.ment x
  | .is p => p.ment x
def St.ment (x : Nat) : St → Nat
  | .skip | .brk | .cont | .ret => 0
  | .seq a b => a.ment x + b.ment x
  | .set y e => (if y = x then 1 else 0) + e.ment x
  | .setb y s e => (if y = x then 1 else 0) + s.ment x + e.ment x
  | .decl _ s => s.ment x
  | .eat e => e.ment x
  | .num p => p.ment x
  | .apart y => if y = x then 1 else 0
  | .ite c a b => c.ment x + a.ment x + b.ment x
  | .loop c s => c.ment x + s.ment x
end
mutual
/-- Given away, and more than once there: `lone`. `far`: behind `&&` or `||`. -/
def Ex.take (x : Nat) : Ex → Nat
  | .mk | .nil => 0
  | .var y => if y = x then 1 else 0
  | .ite c a b => c.take x + max (a.take x) (b.take x)
  | .keep a p | .peek p a => a.take x + p.take x
  | .may a | .repl _ a => a.take x
def Pl.take (x : Nat) : Pl → Nat
  | .one | .opt | .see _ | .any _ => 0
  | .seen _ p => p.take x
  | .part a | .use a => a.take x
  | .use2 a p => a.take x + p.take x
  | .ite c p q => c.take x + max (p.take x) (q.take x)
/-- 1000 is too often. -/
def Cd.take (x : Nat) : Cd → Nat
  | .c => 0
  | .and a b | .or a b => a.take x + 1000 * b.take x
  | .is p => p.take x
end
def lone (vs : List Nat) (take ment : Nat → Nat) : Bool := vs.all fun x => take x = 0 || ment x ≤ 1 && take x ≤ 1
mutual
/-- The same of the expressions inside of closures, which are of their own. -/
def Ex.deep (vs : List Nat) : Ex → Bool
  | .mk | .nil | .var _ => true
  | .ite c a b => c.deep vs && a.deep vs && b.deep vs
  | .keep a p | .peek p a => a.deep vs && p.deep vs
  | .may a | .repl _ a => a.deep vs
def Pl.deep (vs : List Nat) : Pl → Bool
  | .one | .opt | .see _ => true
  | .any s => s.lone vs
  | .seen _ p => p.deep vs
  | .part a | .use a => a.deep vs
  | .use2 a p => a.deep vs && p.deep vs
  | .ite c p q => c.deep vs && p.deep vs && q.deep vs
def Cd.deep (vs : List Nat) : Cd → Bool
  | .c => true
  | .and a b | .or a b => a.deep vs && b.deep vs
  | .is p => p.deep vs
def St.lone (vs : List Nat) : St → Bool
  | .skip | .brk | .cont | .ret | .apart _ => true
  | .seq a b => a.lone vs && b.lone vs
  | .set _ e | .eat e => Own.lone vs (e.take ·) (e.ment ·) && e.deep vs
  | .setb _ s e => s.lone vs && Own.lone vs (e.take ·) (e.ment ·) && e.deep vs
  | .decl x s => s.lone (x :: vs)
  | .num p => Own.lone vs (p.take ·) (p.ment ·) && p.deep vs
  | .ite c a b => Own.lone vs (c.take ·) (c.ment ·) && c.deep vs && a.lone vs && b.lone vs
  | .loop c s => Own.lone vs (c.take ·) (c.ment ·) && c.deep vs && s.lone vs
end

/-- A function that takes `ps` by value: its code, if it is right. `t`: names from here on are free. -/
def St.goes (ps : List Nat) (s : St) (t : Nat) : Option Code :=
  Own.check ps (fit (.seq (s.code t) .ret) { inner := ps, outer := [], turn := none } (fun _ => .held) |> fun | .seq s _ => s | s => s)
/-- The same with rule 7 as it was: nothing is there twice that is given away. -/
def St.check (ps : List Nat) (s : St) (t : Nat) : Option Code := if s.lone ps then s.goes ps t else none

/-- Whatever stands in the expressions, no value ends twice, none is looked at after its end, and
none is left, however the function is left. Rule 7 is not asked for: from left to right is enough. -/
theorem order_safe {ps s t k σ o τ} (e : St.goes ps s t = some k) (h : Starts ps σ) (u : Run k σ o τ) :
    o = .ret ∧ ∀ i, τ.alive i = false := own_safe e h u
theorem expr_safe {ps s t k σ o τ} (e : St.check ps s t = some k) (h : Starts ps σ) (u : Run k σ o τ) :
    o = .ret ∧ ∀ i, τ.alive i = false := by
  unfold St.check at e; split at e
  · exact order_safe e h u
  · cases e
end Ku.Own
