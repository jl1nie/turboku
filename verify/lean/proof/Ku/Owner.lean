import Ku.Kept
/-! # One owner: what is asked of a program, and what follows

`takes`: a table says of each variable that has an owner in its type, at each event, whether it has no value (`gone`), has one (`held`), or either (`maybe`).
Nothing is said of how the table is made: only that one event on, what is so is in the table. **`owned`** (OwnerProof.lean): in a program that is taken nothing
that has to be cleaned up is lost, and nothing is cleaned up twice. -/
namespace Ku.Owner
set_option autoImplicit true
open Ku.Base Ku.Judge Ku.Cover
inductive K | gone | held | maybe
  deriving DecidableEq, Repr
def K.le (a b : K) : Bool := a == b || b == .maybe
abbrev Tab := List (Nat × K)
def Tab.has (A : Tab) (x : Nat) : K := (A.lookup x).getD .gone
def Tab.put (A : Tab) (x : Nat) (b : K) : Tab := (x, b) :: A
def mine (pr : Prog) (k : Nat) : List Nat := (pr.funs[k]?).elim [] (·.mine)
section
variable (S : World) (pr : Prog) (k : Nat)
def own (t : Ty) : Bool := S.D.own t
/-- The program says of this variable what its type says. -/
def agree (x : Nat) : Bool := pr.solo k x == own S (S.ty k x)
def owner (x : Nat) : Bool := (mine pr k).contains x
/-- What is in `x` goes somewhere. -/
def hand (A : Tab) (x : Nat) : Option Tab := if !agree S pr k x then none else if pr.solo k x then (if owner pr k x then some (A.put x .gone) else none) else some A
/-- What is cleaned up. -/
def clean (A : Tab) : List (Nat × Bool) → Option Tab
  | [] => some A
  | (x, m) :: r => if pr.solo k x && owner pr k x && (m || A.has x == .held) then clean (A.put x .gone) r else none
/-- `x` gets a value: it had none. -/
def gets (A : Tab) (x : Nat) : Option Tab := if !(owner pr k x && agree S pr k x) then none else if pr.solo k x then (if A.has x == .gone then some (A.put x .held) else none) else some A
/-- Nothing with an owner lies there, by its type. -/
def free (p : Place) : Bool := match Shape.place S k p with | some (u, _, _) => !own S u | none => false
/-- It is one thing, no slice. -/
def single (p : Place) : Bool := match Shape.place S k p with | some (_, b, _) => !b | none => false
/-- It gives nothing away that has an owner by its type. -/
def light : Part → Bool | .take p _ => free S k p | _ => true
def part (A : Tab) : Part → Option Tab
  | .take p mv => if free S k p then some A else match p with
    | ⟨.var y, []⟩ => if mv && pr.solo k y && owner pr k y then some (A.put y .gone) else none
    | _ => none
  | _ => some A
def parts (A : Tab) : List Part → Option Tab
  | [] => some A
  | p :: l => (part S pr k A p).bind (parts · l)
/-- It has a place for each part. -/
def keepsAll : Make → Bool | .same | .tup | .alt _ | .wrap _ | .own _ | .mark .. => true | _ => false
def stepOf (n : Option Nat) (m : Nat) : Step := match n with | none => .part m | some t => .in_ t m none
/-- A part of `y` that is given away gets a name. -/
def isPart (y : Nat) (n : Option Nat) (m : Nat) : Part → Bool | .take p true => p == ⟨.var y, [stepOf n m]⟩ | _ => false
/-- Names for parts of `y`, which is given away with that. -/
def namesOf (y : Nat) (n : Option Nat) (ts : List Ty) (A : Tab) : List (Nat × Part) → Option Tab
  | [] => some A
  | (x, q) :: l => if x == y then none else
    if light S k q || (List.range ts.length).any (isPart y n · q) then (gets S pr k A x).bind (namesOf y n ts · l) else none
def names (A : Tab) : List (Nat × Part) → Option Tab
  | [] => some A
  | (x, q) :: l => if light S k q then (gets S pr k A x).bind (names · l) else none
/-- Of a variant or a struct: which one, and what is in it. -/
def kind (y : Nat) (l : List (Nat × Part)) : Option (Option Nat × List Ty) := match S.ty k y with
  | .struct i a => if (Mean.isMark S.D (.struct i a)).isSome && (S.D.fields i a).any (own S) then none else some (none, S.D.fields i a)
  | .enum i a => l.findSome? fun (_, q) => match q with | .take ⟨.var z, [.in_ t _ none]⟩ true => if z = y then ((S.D.variants i a)[t]?).map (some t, ·) else none | _ => none
  | _ => none
/-- Nothing else is cleaned up. -/
def lone (y : Nat) : List (Nat × Bool) → Bool | [(z, _)] => z == y | _ => false
def hands (A : Tab) : List Nat → Option Tab
  | [] => some A
  | x :: l => (hand S pr k A x).bind (hands · l)
/-- These may end. -/
def over (A : Tab) (l : List Nat) : Bool := l.all fun x => agree S pr k x && (!pr.solo k x || owner pr k x && A.has x == .gone)
/-- One event: what is so behind it. -/
def ev (A : Tab) (e : Ev) : Option Tab :=
  let done (A : Tab) := clean pr k A e.gone
  match e.what with
  | .join | .either | .head | .out | .point | .look .. | .aim _ | .tag _ | .check .. | .size .. => done A
  | .begin_ x v => if !(owner pr k x && agree S pr k x) then none else if pr.solo k x then (if A.has x == .gone then done (A.put x (if v.isNone then .gone else .held)) else none) else done A
  | .def_ x how l => if keepsAll how || l.all (light S k) then (parts S pr k A l).bind fun A => (gets S pr k A x).bind done else none
  | .put p x => (hand S pr k A x).bind fun A =>
    if free S k p then done A else match p with
    | ⟨.var y, []⟩ => if owner pr k y then (done A).bind (gets S pr k · y) else if pr.solo k y && agree S pr k y && lone y e.gone then some A else none
    | _ => none
  | .fill p x => if free S k p then (hand S pr k A x).bind done else none
  | .swap old p x => if free S k p || p.way.all (fun | .in_ _ _ raw => raw.isNone | _ => true) then (hand S pr k A x).bind fun A => (gets S pr k A old).bind done else none
  | .change p _ => if free S k p then done A else none
  | .open_ p l apart =>
    if pr.spent k p l apart then match p with
      | ⟨.var y, []⟩ => if !(owner pr k y && agree S pr k y) then none else match kind S k y l with
        | some (n, ts) => if (List.range ts.length).all fun m => !(ts[m]?).any (own S) || l.any (isPart y n m ·.2) then (namesOf S pr k y n ts A l).bind fun A => done (A.put y .gone) else none
        | none => none
      | _ => none
    else if apart && !(free S k p && single S k p) then none else (names S pr k A l).bind done
  | .call r _ args => (hands S pr k A args).bind fun A => (gets S pr k A r).bind done
  | .drop x => (clean pr k A [(x, true)]).bind done
  | .end_ l | .turn l | .fail l => (done A).bind fun A => if over S pr k A l then some A else none
  | .ret x => (match x with | some x => hand S pr k A x | none => some A).bind fun A => (done A).bind fun A => if over S pr k A (mine pr k) then some A else none
/-- All that is so by `A` is in `B`. -/
def le (A B : Tab) : Bool := (mine pr k).all fun x => !pr.solo k x || (A.has x).le (B.has x)
end
/-- What holds before each event of each function; nothing: nobody gets there. -/
abbrev Tables := List (List (Option Tab))
def Tables.get (t : Tables) (k i : Nat) : Option Tab := ((t[k]?).bind (·[i]?)).join
def takesFun (S : World) (pr : Prog) (t : Tables) (k : Nat) (f : Fun) : Bool :=
  f.prim != .no || (mine pr k).all (agree S pr k) && decide f.params.Nodup && (match t.get k 0 with | some A => le pr k (f.params.map (·, .held)) A | none => false)
    && f.evs.zipIdx.all fun (e, i) => match t.get k i with
      | none => true
      | some A => match ev S pr k A e with
        | none => false
        | some B => e.to.all fun j => match t.get k j with | some C => le pr k B C | none => false
/-- **The check.** It runs. -/
def takes (S : World) (pr : Prog) (t : Tables) : Bool := pr.funs.zipIdx.all fun (f, k) => takesFun S pr t k f
/-! ## What is asked of what is not in ku -/
/-- Of the variables and all else that has an owner by its type, one that had a value has one, and one without has none. -/
def Rel (S : World) (T : Objs) (P : Nat → Prop) (st st' : St) : Prop := ∀ o b, P o → st.objs[o]? = some b → ∃ c, st'.objs[o]? = some c ∧
  (own S (T o).ty = true → c.live = true → b.live = true ∧ (b.val = .none ↔ c.val = .none))
/-- It does not say that something was cleaned up twice. -/
def Calm (r : Got α) (Q : α → Prop) : Prop := match r with | .ok a => Q a | .bad w => w ≠ .twice ∧ w ≠ .again | .stop => True
structure Promised (S : World) (pr : Prog) : Prop where
  zero : ∀ {k : Nat} {f : Fun}, pr.funs[k]? = some f → f.prim = .outside → f.does = none → f.zero ≠ .none
  does : ∀ {k : Nat} {f : Fun} {g T st args}, pr.funs[k]? = some f → f.prim = .outside → f.does = some g → Mem S T st → GlobT S T → FitL S T args (S.params k) → (∀ v ∈ args, v ≠ .none) →
    Calm (g args st) fun (v, st') => st'.lost = st.lost ∧ Rel S T (fun _ => True) st st' ∧ v ≠ .none
/-- Where a program begins memory is as it is typed. -/
def Begins (S : World) (pr : Prog) (k : Nat) : Prop := S.params k = [] ∧ ∀ orc, ∃ T, Mem S T { objs := pr.globs.map fun v => { val := v }, orc := orc } ∧ GlobT S T
/-- **Nothing that has to be cleaned up is lost, and nothing is cleaned up twice.** -/
def Owned (pr : Prog) (k : Nat) : Prop := ∀ n orc, (∀ v st, pr.go n k orc = .ok (v, st) → st.lost = false) ∧ pr.go n k orc ≠ .bad .twice ∧ pr.go n k orc ≠ .bad .again
/-- The statement: proven in OwnerProof.lean. -/
def Says : Prop := ∀ S pr seen t k, Fit S pr seen → Promised S pr → Begins S pr k → takes S pr t = true → Owned pr k
end Ku.Owner
