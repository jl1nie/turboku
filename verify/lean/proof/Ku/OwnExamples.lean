import Ku.OwnProof
import Ku.MatchProof
/-!
# Small programs for `Own` and `Match`

What breaks has to be refused, and what is right let through. The code that the compilers made once
for what is refused here is written out, and breaks.
-/
namespace Ku.Own
set_option autoImplicit false
/-- `run` with a number of turns at most, and the ways to go given: true is left. -/
def run : Nat → Code → List Bool → State → Out × State × List Bool
  | 0, _, w, σ => (.ret, σ, w)
  | n + 1, c, w, σ => match c with
    | .skip => (.done, σ, w)
    | .seq a b => match run n a w σ with | (.done, τ, w) => run n b w τ | r => r
    | .choice a b => match w with | true :: w => run n a w σ | _ :: w => run n b w σ | [] => run n a [] σ
    | .loop s => match run n s w σ with
      | (.done, τ, w) | (.cont, τ, w) => run n (.loop s) w τ
      | (.brk, τ, w) => (.done, τ, w)
      | r => r
    | .brk => (.brk, σ, w)
    | .cont => (.cont, σ, w)
    | .ret => (.ret, σ, w)
    | .make x => (.done, σ.fresh x, w)
    | .none x => (.done, σ.put x none, w)
    | .copy x y => (.done, σ.put x (σ.cell y), w)
    | .swap x y => (.done, (σ.put x (σ.cell y)).put y (σ.cell x), w)
    | .drop x => match σ.cell x with | none => (.done, σ, w) | some i => if σ.alive i then (.done, σ.kill i, w) else (.bad, σ, w)
    | .look x => match σ.cell x with | none => (.done, σ, w) | some i => if σ.alive i then (.done, σ, w) else (.bad, σ, w)
def zero : State := ⟨fun _ => none, fun _ => false, 0⟩
/-- What is there at the end, or nothing if it broke. -/
def after (c : Code) (w : List Bool := []) : Option (List Nat) :=
  match run 200 c w zero with | (.bad, _) => none | (_, τ, _) => some ((List.range τ.next).filter τ.alive)
def allows (s : Stmt) : Bool := (check [] s).isSome
/-- It is let through, and leaves nothing on either way. -/
def fine (s : Stmt) : Bool := match check [] s with | none => false | some k => [[], [false], [true, false], [false, true]].all fun w => after k w == some []
infixr:60 ";;" => Stmt.seq
def x := 0
def y := 1
def t := 2
def var1 (s : Stmt) : Stmt := .block x (.new x ;; s)
def two (s : Stmt) : Stmt := .block x (.block y (.new x ;; .new y ;; s))

#guard fine (var1 .skip)
#guard fine (var1 (.eat x))
#guard !allows (var1 (.eat x ;; .eat x))
#guard !allows (var1 (.eat x ;; .look x))
#guard fine (var1 (.eat x ;; .new x))
#guard fine (var1 (.choice (.eat x) .skip))
#guard !allows (var1 (.choice (.eat x) .skip ;; .look x))
#guard fine (two (.move x y))
#guard fine (two (.swap x y ;; .eat x))
#guard fine (.block x (.clear x ;; .fill x))
#guard fine (.block x (.clear x ;; .choice (.fill x) .skip))
#guard fine (var1 (.choice .ret (.eat x)))
/-- What holds before a turn, and behind: x is there. -/
def here : Abs := fun _ => .held
def gone : Abs := fun _ => .gone
#guard fine (var1 (.loop here here (.choice .brk (.new x ;; .cont))))
#guard fine (var1 (.loop here gone (.choice (.eat x ;; .brk) .brk)))
#guard !allows (var1 (.loop here here (.choice .brk (.eat x))))
#guard fine (.loop here here (.block x (.new x ;; .choice .brk (.choice .cont .skip))))
-- `see(&x, { eat(x)  1 })`
#guard !allows (var1 (.lent x (.eat x)))
#guard fine (var1 (.lent x .skip))
#guard fine (var1 (.lent x (.new x)))
-- `two(x, { x = make()  1 })`: what is on its way is t, and x is gone meanwhile
#guard fine (var1 (.block t (.move t x ;; .new x ;; .eat t)))
#guard !allows (var1 (.block t (.move t x ;; .look x ;; .eat t)))
-- `let y = replace(x, { eat(x)  make() })`
#guard !allows (var1 (.block y (.eat x ;; .new y ;; .swap x y)))
-- What the compilers made of the three: x was not given away yet when the block began.
#guard after (.seq (.make x) (.seq (.drop x) (.look x))) == none
#guard after (.seq (.make x) (.seq (.copy t x) (.seq (.seq (.drop x) (.make x)) (.drop t)))) == none
#guard after (.seq (.make x) (.seq (.drop x) (.seq (.make y) (.seq (.swap x y) (.drop y))))) == none
-- What was made of a variable with None that counted as empty: filled by `&mut`, its value stayed.
#guard after (.seq (.none x) (.make x)) == some [0]
end Ku.Own

namespace Ku.Match
def F : Ty := ⟨1, true, 1⟩
/-- a slice with an owner -/
def H : Ty := ⟨4, true, 2⟩
def u8 : Ty := ⟨1, false, 3⟩
def u16 : Ty := ⟨2, false, 4⟩
def n (i : Nat) : Option Nat := some i
/-- What an arm does to a value of a variant is right. -/
def right (e : Enum) (a : Arm) (tag : Nat) : Bool :=
  (code e a).reads.all ((places 0 (e.getD tag [])).contains ·) && (code e a).ends.all ((places 0 (e.getD tag [])).contains ·) &&
  ((places 0 (e.getD tag [])).filter (·.2.own)).all fun q => (code e a).reads.contains q || (code e a).ends.contains q
-- enum E { A(F, H), B(F, u16, u16) }: `A(f, _) | B(f, _, _)`
def e1 : Enum := [[F, H], [F, u16, u16]]
def a1 : Arm := [⟨0, [n 0, none]⟩, ⟨1, [n 0, none, none]⟩]
#guard !check e1 ⟨[a1], false⟩
#guard !right e1 a1 1
#guard check e1 ⟨[[⟨0, [n 0, none]⟩], [⟨1, [n 0, none, none]⟩]], false⟩
-- enum E { A(F, u8, H), B(F, u16, H) }: the same order, and not the same place
def e2 : Enum := [[F, u8, H], [F, u16, H]]
def a2 : Arm := [⟨0, [n 0, none, none]⟩, ⟨1, [n 0, none, none]⟩]
#guard !check e2 ⟨[a2], false⟩
#guard !right e2 a2 1
-- enum E { A(F, u16, F), B(F, u8, u8, F) }: another order, and the same place
def e3 : Enum := [[F, u16, F], [F, u8, u8, F]]
def a3 : Arm := [⟨0, [n 0, none, none]⟩, ⟨1, [n 0, none, none, none]⟩]
#guard check e3 ⟨[a3], false⟩
#guard right e3 a3 1
-- Without a name for something with an owner nothing is taken apart, so the rest may differ.
#guard check e1 ⟨[[⟨0, [none, none]⟩, ⟨1, [none, none, none]⟩]], false⟩
-- A variant twice, one that is missing though there are as many patterns as variants, `_` for nothing.
#guard !check [[], [u8]] ⟨[[⟨0, []⟩], [⟨0, []⟩]], false⟩
#guard !check [[], [u8]] ⟨[[⟨0, []⟩]], false⟩
#guard !check [[], [u8]] ⟨[[⟨0, []⟩], [⟨1, [none]⟩]], true⟩
#guard check [[], [u8]] ⟨[[⟨0, []⟩]], true⟩
end Ku.Match
