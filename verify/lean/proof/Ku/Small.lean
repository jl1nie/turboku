import Ku.Expr
/-! All small programs, what the rules say of each, and what happens when it runs. -/
namespace Ku.Own
set_option autoImplicit false
set_option linter.constructorNameAsVariable false

mutual
partial def Ex.text : Ex → String
  | .mk => "mk()" | .nil => "None"
  | .var x => if x = 0 then "x" else "y"
  | .ite c a b => s!"if {c.text} \{ {a.text} } else \{ {b.text} }"
  | .keep a p => s!"keep({a.text}, {p.text})"
  | .peek p a => s!"peek({p.text}, {a.text})"
  | .may a => s!"may({a.text})?"
  | .repl x a => s!"replace({if x = 0 then "x" else "y"}, {a.text})"
partial def Pl.text : Pl → String
  | .one => "1"
  | .see x => s!"see(&{if x = 0 then "x" else "y"})"
  | .seen x p => s!"seen(&{if x = 0 then "x" else "y"}, {p.text})"
  | .part a => s!"({a.text}, 1).1"
  | .opt => "opt()?"
  | .use a => s!"use_({a.text})"
  | .use2 a p => s!"use2({a.text}, {p.text})"
  | .ite c a b => s!"if {c.text} \{ {a.text} } else \{ {b.text} }"
  | .any s => s!"one(Turns(0).any(|v| \{ {s.text}\\n c() }))"
partial def Cd.text : Cd → String
  | .c => "c()"
  | .and a b => s!"({a.text} && {b.text})"
  | .or a b => s!"({a.text} || {b.text})"
  | .is p => s!"{p.text} == 1"
partial def St.text : St → String
  | .skip => ""
  | .seq a .skip => a.text
  | .seq a b => s!"{a.text}\\n {b.text}"
  | .set x e => s!"{if x = 0 then "x" else "y"} = {e.text}"
  | .setb x s e => s!"{if x = 0 then "x" else "y"} = \{ {s.text}\\n {e.text} }"
  | .decl _ s => s!"var y: TY\\n {s.text}"
  | .eat e => s!"eat({e.text})"
  | .num p => s!"n += {p.text}"
  | .apart x => s!"let P(_, _) = {if x = 0 then "x" else "y"}"
  | .ite c a .skip => s!"if {c.text} \{ {a.text} }"
  | .ite c a b => s!"if {c.text} \{ {a.text} } else \{ {b.text} }"
  | .loop c s => s!"while {c.text} \{ {s.text} }"
  | .brk => "break" | .cont => "continue" | .ret => "return None"
end

/-- Whether the condition can fail, so that a loop comes to an end. -/
def Cd.ends : Cd → Bool
  | .c => true
  | .is _ => false
  | .and a b => a.ends || b.ends
  | .or a b => a.ends && b.ends
mutual
/-- `?`, which the closure of a chain cannot have. -/
partial def Ex.leaves : Ex → Bool
  | .may _ => true | .mk | .nil | .var _ => false
  | .ite c a b => c.leaves || a.leaves || b.leaves | .keep a p | .peek p a => a.leaves || p.leaves | .repl _ a => a.leaves
partial def Pl.leaves : Pl → Bool
  | .opt => true | .one | .see _ | .any _ => false | .seen _ p => p.leaves | .part a | .use a => a.leaves
  | .use2 a p => a.leaves || p.leaves | .ite c a b => c.leaves || a.leaves || b.leaves
partial def Cd.leaves : Cd → Bool
  | .c => false | .and a b | .or a b => a.leaves || b.leaves | .is p => p.leaves
partial def St.leaves : St → Bool
  | .seq a b => a.leaves || b.leaves | .set _ e | .eat e => e.leaves | .setb _ s e => s.leaves || e.leaves
  | .num p => p.leaves | .ite c a b => c.leaves || a.leaves || b.leaves | .loop c s => c.leaves || s.leaves | _ => false
end
/-- Nothing gets behind it. -/
def St.jumps : St → Bool
  | .brk | .cont | .ret => true
  | .seq a b => a.jumps || b.jumps
  | .ite _ a b => a.jumps && b.jumps
  | _ => false
/-- `None` without anybody who says of what. -/
def Ex.bare : Ex → Bool
  | .nil => true
  | .ite _ a b => a.bare && b.bare
  | _ => false
/-- All splits of n in two. -/
def splits (n : Nat) : List (Nat × Nat) := (List.range (n + 1)).map fun i => (i, n - i)
/-- in: 0 a function, 1 a loop of it, 2 a closure (no jumps) -/
abbrev Tab := Array (List Ex) × Array (List Pl) × Array (List Cd) × Array (Array (List St))
def at_ {α} (a : Array (List α)) (n : Nat) : List α := a.getD n []
/-- Everything of size n, from what is smaller. Names, `mk()`, `see(&x)` and `?` have size 1, a
statement and all that joins things 1; `1` and `c()` nothing. -/
def grow (t : Tab) (n : Nat) : Tab := Id.run do
  let (e, p, c, s) := t
  let two {α β γ} (a : Array (List α)) (b : Array (List β)) (m : Nat) (f : α → β → γ) : List γ :=
    (splits m).flatMap fun (i, j) => (at_ a i).flatMap fun x => (at_ b j).map (f x)
  let m := n - 1
  let ex : List Ex := if n = 0 then [] else (if n = 1 then [.mk, .nil, .var 0, .var 1] else []) ++
    ((splits m).flatMap fun (i, j) => (at_ c i).flatMap fun q => (two e e j fun a b => Ex.ite q a b)) ++
    two e p m .keep ++ ((two p e m .peek).filter fun | .peek .one _ => false | _ => true) ++ (at_ e m).map .may ++ (at_ e m).flatMap fun a => [.repl 0 a, .repl 1 a]
  let pl : List Pl := if n = 0 then [.one] else (if n = 1 then [.see 0, .see 1, .opt] else []) ++
    (at_ p m).flatMap (fun q => if q matches .one then [] else [.seen 0 q, .seen 1 q]) ++ (at_ e m).flatMap (fun a => (if a.bare then [] else [.part a]) ++ [.use a]) ++
    ((two e p m .use2).filter fun | .use2 _ .one => false | _ => true) ++
    ((splits m).flatMap fun (i, j) => (at_ c i).flatMap fun q => ((two p p j fun a b => Pl.ite q a b)).filter fun | .ite _ .one .one => false | _ => true) ++
    ((at_ (s.getD 2 #[]) m).filter fun s => !s.leaves).map .any
  let cd : List Cd := if n = 0 then [.c] else two c c m .and ++ two c c m .or ++ ((at_ p m).filterMap fun | .one => none | q => some (.is q))
  let mut s := s
  for k in [0, 1, 2] do
    let b := s.getD k #[]
    let l := s.getD (if k = 2 then 2 else 1) #[]
    let one (n : Nat) : List St := if n = 0 then [] else
      let m := n - 1
      (at_ e m).flatMap (fun a => [.set 0 a, .set 1 a, .eat a]) ++ ((at_ p m).filterMap fun | .one => none | q => some (.num q)) ++
      (if n = 1 then [.apart 0, .apart 1] else []) ++
      ((splits m).flatMap fun (i, j) => (at_ c i).flatMap fun q => two b b j fun x y => St.ite q x y).filter (fun | .ite _ .skip _ => false | _ => true) ++
      ((two c l m .loop).filter fun | .loop q _ => q.ends | _ => true) ++
      (two b e m fun x y => (x, y)).flatMap (fun | (.skip, _) => [] | (x, y) => if x.jumps then [] else [.setb 0 x y, .setb 1 x y])
    let last : List St := if n = 1 then (if k = 1 then [.brk, .cont] else []) ++ (if k = 2 then [] else [.ret]) else []
    let all : List St := if n = 0 then [.skip] else
      (last.map fun x => .seq x .skip) ++ (splits n).flatMap fun (i, j) => if i = 0 then [] else (one i).flatMap fun x => (if j = 0 then [.skip] else at_ b j).map fun y => St.seq x y
    s := s.set! k (b.push all)
  return (e.push ex, p.push pl, c.push cd, s)
def table (n : Nat) : Tab := (List.range (n + 1)).foldl grow (#[], #[], #[], #[#[], #[], #[]])

structure Ev where
  st : State
  /-- what was seen: a value begins, ends, is looked at -/
  h : UInt16
  g : UInt16
  bad : Bool
def Ev.say (e : Ev) (c : Nat) (both : Bool := true) : Ev :=
  let f (h : UInt16) := h * 31 + UInt16.ofNat c
  { e with h := f e.h, g := if both then f e.g else e.g }
/-- `Run`, with a number of steps at most, and the ways to go given: true is left, and none is right. -/
def exec : Nat → Code → List Bool → Ev → Out × Ev × List Bool
  | 0, _, w, e => (.bad, { e with bad := true }, w)
  | n + 1, c, w, e => match c with
    | .skip => (.done, e, w)
    | .seq a b => match exec n a w e with | (.done, f, w) => exec n b w f | r => r
    | .choice a b => match w with | true :: w => exec n a w e | _ :: w => exec n b w e | [] => exec n b [] e
    | .loop s => match exec n s w e with
      | (.done, f, w) | (.cont, f, w) => exec n (.loop s) w f
      | (.brk, f, w) => (.done, f, w)
      | r => r
    | .brk => (.brk, e, w)
    | .cont => (.cont, e, w)
    | .ret => (.ret, e, w)
    | .make x => (.done, { e.say 43 with st := e.st.fresh x }, w)
    | .none x => (.done, { e with st := e.st.put x none }, w)
    | .copy x y => (.done, { e with st := e.st.put x (e.st.cell y) }, w)
    | .swap x y => (.done, { e with st := (e.st.put x (e.st.cell y)).put y (e.st.cell x) }, w)
    | .drop x => match e.st.cell x with
      | none => (.done, e, w)
      | some i => if e.st.alive i then (.done, { e.say (97 + i) with st := e.st.kill i }, w) else (.bad, { e with bad := true }, w)
    | .look x => match e.st.cell x with
      | none => (.done, e, w)
      | some i => if e.st.alive i then (.done, e.say (65 + i) false, w) else (.bad, { e with bad := true }, w)
def bits (k m : Nat) : List Bool := (List.range k).map fun i => m / 2 ^ i % 2 = 1
/-- All ways of k choices in turn: what is said of a program with a value in x. -/
def runs (k : Nat) (c : Code) : Ev := (List.range (2 ^ k)).foldl (fun e m =>
    let start : State := { cell := fun v => if v = 0 then some 0 else none, alive := fun i => i = 0, next := 1 }
    let (_, f, _) := exec 400 c (bits k m) { e with st := start }
    f.say 124) { st := ⟨fun _ => none, fun _ => false, 0⟩, h := 0, g := 0, bad := false }
def line (k : Nat) (s : St) (order := false) : String :=
  let p : St := .decl 1 s
  match if order then St.goes [0] p 10 else St.check [0] p 10 with
  | none => s!"0\t0\t0\t{p.text}"
  | some c => let e := runs k c; s!"{if e.bad then 2 else 1}\t{e.h}\t{e.g}\t{p.text}"
end Ku.Own
