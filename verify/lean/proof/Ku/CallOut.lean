import Ku.CallInfer
/-! What leaves a function by a `&mut` parameter. For the time of the call nobody else can see the place that is lent, so the
call is one that gets what is there and gives back what is there then: its result is a pair of the result and of that. So
`calls_safe` holds for it as it stands, if a rule counts it as a result: `gives` has what the parameters lead to at the end,
and the caller puts that into the place. `.part` may give either half: so it is enough to have one `gives` for all of it. -/
namespace Ku.Call
/-- `r = f(&mut y, z)`; `t` is a variable that nothing else uses. -/
def lendTo (t r : Nat) (f : Who) (y z : Nat) (c : Slot := .none) : Stmt := seqs [.call t f y z c, .part r t, .part y t]
/-- A function whose first parameter is a `&mut`: variable 1 is what is there, and it leaves with the result `r`. -/
def outFn (l : List Stmt) (r : Nat := 12) : Fun := ⟨seqs (l ++ [.pair 13 r 1]), 13⟩
/-- `p.* = mark()`: the one that was there ends. -/
def newMark (p : Nat) : Stmt := .seq (.back p) (.mark p 1)
def main_ (l : List Stmt) : Fun := ⟨seqs l, 13⟩
-- global 0 is an enum, 1 the arena
def cases_ : List (String × Bool × Prog) := [
  ("h.* = view of k; caller: k = B(99), use h", false, ⟨[outFn [.get 1 0 false], main_ [.get 5 2 false, lendTo 10 11 (.fn 0) 5 12, .change 0, .use 5]], []⟩),
  ("the same without the change", true, ⟨[outFn [.get 1 0 false], main_ [.get 5 2 false, lendTo 10 11 (.fn 0) 5 12, .use 5]], []⟩),
  ("h.* = view of k, k = B(99) inside", false, ⟨[outFn [.get 1 0 false, .change 0], main_ [.get 5 2 false, lendTo 10 11 (.fn 0) 5 12, .use 5]], []⟩),
  ("let m = mark, h.* = node, m ends inside", false, ⟨[outFn [.mark 4 1, .get 1 1 false, .back 4], main_ [.get 5 1 false, lendTo 10 11 (.fn 0) 5 12, .use 5]], []⟩),
  ("h.* = node, then a mark that ends", true, ⟨[outFn [.get 1 1 false, .mark 4 1, .back 4], main_ [.get 5 1 false, lendTo 10 11 (.fn 0) 5 12, .use 5]], []⟩),
  ("caller has a mark, h.* = node, the mark ends", false, ⟨[outFn [.get 1 1 false], main_ [.get 5 1 false, .mark 6 1, lendTo 10 11 (.fn 0) 5 12, .back 6, .use 5]], []⟩),
  ("p.* = mark inside, a node from before is used inside", false, ⟨[outFn [.get 4 1 false, newMark 1, .use 4], main_ [.mark 5 1, lendTo 10 11 (.fn 0) 5 12, .back 5]], []⟩),
  ("p.* = mark inside, a node from before is the result", false, ⟨[outFn [.get 4 1 false, newMark 1] 4, main_ [.mark 5 1, lendTo 10 11 (.fn 0) 5 12, .use 11, .back 5]], []⟩),
  ("p.* = mark inside, the caller uses a node of the time of the old one", false, ⟨[outFn [newMark 1], main_ [.mark 5 1, .get 6 1 false, lendTo 10 11 (.fn 0) 5 12, .use 6, .back 5]], []⟩),
  ("p.* = mark inside, the caller uses an older node", true, ⟨[outFn [newMark 1], main_ [.get 6 1 false, .mark 5 1, lendTo 10 11 (.fn 0) 5 12, .use 6, .back 5, .use 6]], []⟩),
  ("p.* = mark, then a node as result, used while the mark is held", true, ⟨[outFn [newMark 1, .get 4 1 false] 4, main_ [.mark 5 1, lendTo 10 11 (.fn 0) 5 12, .use 11, .back 5]], []⟩),
  ("the same, used after the mark went", false, ⟨[outFn [newMark 1, .get 4 1 false] 4, main_ [.mark 5 1, lendTo 10 11 (.fn 0) 5 12, .back 5, .use 11]], []⟩),
  ("p.* handed on to one that does p.* = mark", false, ⟨[outFn [newMark 1], outFn [.get 4 1 false, lendTo 10 11 (.fn 0) 1 12, .use 4], main_ [.mark 5 1, lendTo 10 11 (.fn 1) 5 12, .back 5]], []⟩)]
/-- Breaks for some way through: `.part` takes a half by chance. -/
def breaksSome (pr : Prog) : Bool := match pr.funs.getLast? with
  | some fn => (List.range 64).any fun m => match run pr 80 fn.body (init ((List.range 6).map fun i => m / 2 ^ i % 2 == 1)) ⟨fun _ => .unit, none⟩ with | .bad => true | _ => false
  | none => false
def main_all : IO Unit := do
  for (n, want, p) in cases_ do
    let ok := ask .all p
    IO.println s!"{if ok == want && breaksSome p == !want then "as it should" else "WRONG"} | taken {ok} | breaks {breaksSome p} | {n}"
end Ku.Call
def main : IO Unit := Ku.Call.main_all
