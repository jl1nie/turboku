import Ku.Base
/-! # What is known of numbers

Of the numbers in variables and of how long slices are: the least and the most, and of two of them how far apart they are at
least. The same steps as `bounds.rs`, with numbers that have no end. With this the judge works out itself which checks may be left
out (R13). -/
namespace Ku.Num
open Ku.Base (NumE Place)
inductive Key
  | var (x : Nat)
  /-- how many are in the slice in `x` -/
  | len (x : Nat)
  deriving DecidableEq, Repr, Inhabited
abbrev Span := Int × Int
structure State where
  span : List (Key × Span) := []
  /-- `((a, b), d)`: a + d ≤ b -/
  gap : List ((Key × Key) × Int) := []
  deriving DecidableEq, Repr, Inhabited
/-- What the type of each variable allows; nothing for one that is no number. -/
abbrev Full := Key → Option Span
def put [BEq κ] (l : List (κ × α)) (k : κ) (v : α) : List (κ × α) := (k, v) :: l.filter (·.1 != k)
def State.apart (s : State) (a b : Key) : Option Int :=
  if a == b then some 0 else
    let far := s.gap.filterMap fun (k, d) => if k.1 == a && k.2 != b then (s.gap.lookup (k.2, b)).map (d + ·) else none
    ((s.gap.lookup (a, b)).toList ++ far).max?
def State.follows (s : State) (a b : Key) : Option Int :=
  let far := match s.span.lookup a, s.span.lookup b with | some x, some y => [y.1 - x.2] | _, _ => []
  ((s.apart a b).toList ++ far).max?
def State.part (s : State) (a b : Key) (d : Int) : State :=
  if a == b then s else match s.gap.lookup (a, b) with
    | some e => if d > e then { s with gap := put s.gap (a, b) d } else s
    | none => { s with gap := ((a, b), d) :: s.gap }
/-- As far as is known, with what is above and below it. -/
def State.spanOf (s : State) (k : Key) : Option Span := do
  let r ← s.span.lookup k
  let r := s.gap.foldl (fun r ((a, b), d) =>
    let r := if a == k then (match s.span.lookup b with | some y => (r.1, min r.2 (y.2 - d)) | none => r) else r
    if b == k then (match s.span.lookup a with | some x => (max r.1 (x.1 + d), r.2) | none => r) else r) r
  return r
/-- It gets another value: what its numbers say of others stays true. -/
def State.forget (s : State) (k : Key) : State :=
  let near := s.gap.foldl (fun sp ((a, b), d) => match s.span.lookup k with
    | none => sp
    | some x =>
      let sp := if a == k then (match sp.lookup b with | some y => put sp b (max y.1 (x.1 + d), y.2) | none => sp) else sp
      if b == k then (match sp.lookup a with | some y => put sp a (y.1, min y.2 (x.2 - d)) | none => sp) else sp) s.span
  let left := s.gap.filter fun ((a, b), _) => a != k && b != k
  -- Two that it stood between are still so far apart.
  let s := s.gap.foldl (fun t ((a, x), d) => if x == k && a != k then s.gap.foldl (fun s ((y, b), e) => if y == k && b != k then s.part a b (d + e) else s) t else t) { s with gap := left }
  { s with span := near.filter (·.1 != k) }
def State.lose (s : State) (x : Nat) : State := (s.forget (.var x)).forget (.len x)
/-- What holds on both ways. -/
def State.join (a b : State) : State :=
  let span := a.span.filterMap fun (k, x) => (b.span.lookup k).map fun y => (k, (min x.1 y.1, max x.2 y.2))
  let keys := ((a.gap ++ b.gap).map (·.1)).eraseDups
  { span, gap := keys.filterMap fun k => match a.follows k.1 k.2, b.follows k.1 k.2 with
      | some x, some y =>
        let d := min x y
        let known : Bool := match span.lookup k.1, span.lookup k.2 with | some u, some v => v.1 - u.2 ≥ d | _, _ => false
        if known == true then none else some (k, d)
      | _, _ => none }
/-- All of `a` holds where `b` does. -/
def State.has (a b : State) : Bool :=
  a.span.all (fun (k, x) => match b.span.lookup k with | some y => x.1 ≤ y.1 && y.2 ≤ x.2 | none => false) && a.gap.all fun (k, d) => match b.follows k.1 k.2 with | some e => d ≤ e | none => false
/-- At the head of a loop: nothing new, and what moves on (`far`) goes all the way. -/
def State.turn (full : Full) (a b : State) (far : Bool) : State :=
  let j := a.join b
  let gap := j.gap.filter fun (k, d) => match a.gap.lookup k with | some e => !far || d ≥ e | none => false
  { gap, span := if !far then j.span else j.span.filterMap fun (k, s) => match a.span.lookup k with
      | none => some (k, s)
      | some w => if w == s then some (k, s) else (full k).map fun f => (k, (if s.1 < w.1 then f.1 else s.1, if s.2 > w.2 then f.2 else s.2)) }
def within (r all : Span) : Bool := all.1 ≤ r.1 && r.2 ≤ all.2
def shl (a b : Int) : Int := a * 2 ^ b.toNat
mutual
/-- The least and the most it can be. -/
def span (s : State) : NumE → Option Span
  | .any => none
  | .lit n => some (n, n)
  | .at_ ⟨.var x, []⟩ => s.spanOf (.var x)
  | .len ⟨.var x, []⟩ => s.spanOf (.len x)
  | .at_ _ | .len _ => none
  | .cut lo hi a => match span s a with | some r => if within r (lo, hi) then some r else some (lo, hi) | none => some (lo, hi)
  | .bin op a b =>
    let x := span s a; let y := span s b
    if 5 ≤ op && op ≤ 9 then some (0, 1) else match op, x, y with
    | 0, some x, some y => some (x.1 + y.1, x.2 + y.2)
    | 1, some x, some y =>
      let near := match term s a, term s b with | some (k, c), some (l, d) => (s.apart l k).map (· + c - d) | _, _ => none
      some (match near with | some g => max (x.1 - y.2) g | none => x.1 - y.2, x.2 - y.1)
    | 2, some x, some y => if x.1 ≥ 0 && y.1 ≥ 0 then some (x.1 * y.1, x.2 * y.2) else none
    | 3, some x, some y => if x.1 ≥ 0 && y.1 > 0 then some (x.1 / y.2, x.2 / y.1) else none
    | 4, some x, some y => if x.1 ≥ 0 && y.1 > 0 then some (0, min x.2 (y.2 - 1)) else none
    | 10, x, y =>
      let up (z : Option Span) := z.bind fun z => if z.1 ≥ 0 then some z.2 else none
      match up x, up y with | some u, some v => some (0, min u v) | some u, none | none, some u => some (0, u) | _, _ => none
    | 11, some x, some y => if x.1 ≥ 0 && y.1 ≥ 0 then some (0, x.2 / 2 ^ y.1.toNat) else none
    | 12, some x, some y => if x.1 ≥ 0 && y.1 ≥ 0 && y.2 ≤ 16 then some (shl x.1 y.1, shl x.2 y.2) else none
    | _, _, _ => none
/-- It as one of the known ones and a number. -/
def term (s : State) : NumE → Option (Key × Int)
  | .at_ ⟨.var x, []⟩ => some (.var x, 0)
  | .len ⟨.var x, []⟩ => some (.len x, 0)
  | .cut lo hi a => match span s a with | some r => if within r (lo, hi) then term s a else none | none => none
  | .bin 0 a (.lit c) => (term s a).map fun (k, d) => (k, d + c)
  | .bin 1 a (.lit c) => (term s a).map fun (k, d) => (k, d - c)
  | .bin 0 (.lit c) a => (term s a).map fun (k, d) => (k, d + c)
  | _ => none
end
/-- Whether 0 ≤ e and e < n (or e ≤ n) for sure. -/
def inside (s : State) (e n : NumE) (le : Bool) : Bool :=
  let more : Int := if le then 0 else 1
  match span s e with
  | some a => a.1 ≥ 0 && ((match span s n with | some b => a.2 + more ≤ b.1 | none => false) ||
      match term s e, term s n with | some (k, c), some (l, d) => (match s.apart k l with | some g => c + more ≤ g + d | none => false) | _, _ => false)
  | none => false
/-- From here on e is from `r`; nothing if that cannot be. -/
def State.set (s : State) (e : NumE) (r : Span) : Option State :=
  if r.1 > r.2 then none else match term s e with | some (k, c) => some { s with span := put s.span k (r.1 - c, r.2 - c) } | none => some s
/-- From here on a + `more` ≤ b. -/
def learnLe (s : State) (a b : NumE) (more : Int) : Option State := do
  let x := span s a; let y := span s b
  let k := term s a; let l := term s b
  let s ← match x, y with | some x, some y => s.set a (x.1, min x.2 (y.2 - more)) | _, _ => some s
  let s ← match x, y with | some x, some y => s.set b (max y.1 (x.1 + more), y.2) | _, _ => some s
  return match k, l with | some (k, c), some (l, d) => s.part k l (c + more - d) | _, _ => s
def learnNe (s : State) (a b : NumE) : Option State := do
  let off (x y : Span) : Span := if y.1 != y.2 then x else (if x.1 == y.1 then x.1 + 1 else x.1, if x.2 == y.1 then x.2 - 1 else x.2)
  match span s a, span s b with
    | some x, some y => (← s.set a (off x y)).set b (off y x)
    | _, _ => some s
def joinAt : Option State → Option State → Option State | some a, some b => some (a.join b) | none, b => b | a, none => a
def isTest : NumE → Bool | .bin 13 _ b => isTest b | .bin op _ _ => 5 ≤ op && op ≤ 9 | _ => false
/-- From here on this is true (not 0), or not. Nothing: nobody gets there. -/
def learn (s : State) : NumE → Bool → Option State
  | .bin 8 a b, true => do learn (← learn s a true) b true
  | .bin 8 a b, false => joinAt (learn s a false) ((learn s a true).bind (learn · b false))
  | .bin 9 a b, false => do learn (← learn s a false) b false
  | .bin 9 a b, true => joinAt (learn s a true) ((learn s a false).bind (learn · b true))
  | .bin 13 a b, yes => do learn (← learn s a true) b yes
  | .bin 5 a b, yes =>
    if isTest a && (match b with | .lit 0 => true | _ => false) then learn s a !yes
    else if yes then do learnLe (← learnLe s a b 0) b a 0 else learnNe s a b
  | .bin 6 a b, yes => if yes then learnLe s a b 1 else learnLe s b a 0
  | .bin 7 a b, yes => if yes then learnLe s a b 0 else learnLe s b a 1
  | .lit n, yes => if (n != 0) == yes then some s else none
  | _, _ => some s
/-- Behind a check that let it through. -/
def behind (s : State) (a n : NumE) (le : Bool) : Option State := do learnLe (← learnLe s (.lit 0) a 0) a n (if le then 0 else 1)
/-- The variable gets this value. -/
def give (full : Full) (s : State) (k : Key) (e : NumE) : State :=
  let rec core : NumE → NumE | .cut lo hi a => (match span s a with | some r => if within r (lo, hi) then core a else .cut lo hi a | none => .cut lo hi a) | e => e
  let pos (a : NumE) : Bool := match span s a with | some r => r.1 ≥ 0 | none => false
  let more (a : NumE) : Bool := match span s a with | some r => r.1 > 0 | none => false
  -- It is no more than what it is made of.
  let (t, below) := match core e with
    | .bin 11 a b => ((term s a).filter fun _ => pos a && pos b, true)
    | .bin 3 a b | .bin 4 a b => ((term s a).filter fun _ => pos a && more b, true)
    | .bin 10 a b => (((term s a).filter fun _ => pos a) <|> ((term s b).filter fun _ => pos b), true)
    | _ => (term s e, false)
  let gap := match t with
    | none => []
    | some (from_, c) =>
      (s.gap.map fun ((a, b), d) => (if a == from_ && b != k then [((k, b), d - c)] else []) ++ if b == from_ && a != k && !below then [((a, k), d + c)] else []).flatten
      ++ if from_ != k then ((k, from_), -c) :: (if below then [] else [((from_, k), c)]) else []
  let r := span s e
  let s := s.forget k
  let s := gap.foldl (fun s ((a, b), d) => s.part a b d) s
  match r, full k with
    | some r, some f => { s with span := put s.span k (max r.1 f.1, min r.2 f.2) }
    | some r, none => { s with span := put s.span k r }
    | none, some f => { s with span := put s.span k f }
    | none, none => s
/-- Where what grows may stop: at a number of the function, or at the end of the type. -/
def grow (stops : List Int) (full : Option Span) (far : Bool) (a b : Option Span) : Option Span := do
  let a ← a; let b ← b
  let lo ← if b.1 ≥ a.1 then some a.1 else if far then ((stops.filter (· ≤ b.1)).max?).or (full.map (·.1)) else some b.1
  let hi ← if b.2 ≤ a.2 then some a.2 else if far then ((stops.filter (· ≥ b.2)).min?).or (full.map (·.2)) else some b.2
  return (lo, hi)
end Ku.Num
