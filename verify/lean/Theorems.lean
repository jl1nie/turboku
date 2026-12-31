import Ku.Mean
import Ku.Library
/-! # What is to be proven about memory: the statements

Each `Says` is a statement and nothing more: **not proven yet**. What is a `theorem` here is proven: that the parts give the whole.
`J` is the judge (which programs are taken), which comes next; until then every statement is about any judge. -/
namespace Ku.Theorems
open Ku.Base
/-- A statement that is not proven yet. -/
abbrev Says := Prop
/-! ## The whole -/
/-- Which programs are taken; `k`: where they begin. -/
abbrev Judge := Prog → Nat → Bool
/-- 1. A program that is taken never touches what is gone, is another thing, has no value, is outside, or has two owners. -/
def safe (J : Judge) : Says := ∀ pr k, J pr k = true → Right pr k
/-- 2. What has an owner is cleaned up: nothing is lost on the way. (That it is not done twice is a part of 1.) -/
def once (J : Judge) : Says := ∀ pr k, J pr k = true → ∀ n orc v st, pr.go n k orc = .ok (v, st) → st.lost = false
/-- 3. What is seen by a reference that only reads stays as it was, if all such references lead to variables (`own`): not into
globals and nodes, where another one may write. -/
def still (J : Judge) (own : Prog → Bool) : Says := ∀ pr k, J pr k = true → own pr = true → ∀ n orc v st, pr.go n k orc = .ok (v, st) → st.changed = false
/-! ## What always holds

`Pre` says what holds before something is done, `Post` what holds behind it, for each kind of thing to do: an event, a call, a
clean-up. -/
structure Inv where
  Pre : Todo → St → Prop
  Post : Todo → St → Val → St → Prop
/-- Whoever does it comes out right: it does not break, and `Post` holds behind it. -/
def Inv.does (I : Inv) (f : Rest) : Prop := ∀ t st, I.Pre t st → match f t st with | .bad _ => False | .stop => True | .ok (v, st') => I.Post t st v st'
/-- The events, by name. -/
inductive Name
  | join | either | head | out | point | begin_ | def_ | put | swap | fill | look | aim | tag | change | check | size | open_ | call | drop | end_ | turn | fail | ret
  deriving DecidableEq, Repr
def Do.name : Do → Name
  | .join => .join | .either => .either | .head => .head | .out => .out | .point => .point | .begin_ .. => .begin_ | .def_ .. => .def_ | .put .. => .put | .swap .. => .swap
  | .fill .. => .fill | .look .. => .look | .aim _ => .aim | .tag _ => .tag | .change .. => .change | .check .. => .check | .size .. => .size | .open_ .. => .open_ | .call .. => .call | .drop _ => .drop
  | .end_ _ => .end_ | .turn _ => .turn | .fail _ => .fail | .ret _ => .ret
def what (pr : Prog) (k i : Nat) : Option Name := ((pr.funs[k]?).bind (·.evs[i]?)).map fun e => Do.name e.what
/-- 4. Each event keeps it, if what comes behind keeps it. 23 cases, one for each name. -/
def event (pr : Prog) (I : Inv) (m : Name) : Says := ∀ f n, I.does f → ∀ k i ρ st, what pr k i = some m → I.Pre (.ev k i ρ) st →
  match step pr f n (.ev k i ρ) st with | .bad _ => False | .stop => True | .ok (v, st') => I.Post (.ev k i ρ) st v st'
/-- 5. A call keeps it: what the table of functions says of `k` is all that `k` does to others, also if `k` calls itself. -/
def call (pr : Prog) (I : Inv) : Says := ∀ f n, I.does f → ∀ k args vars st, I.Pre (.call k args vars) st →
  match step pr f n (.call k args vars) st with | .bad _ => False | .stop => True | .ok (v, st') => I.Post (.call k args vars) st v st'
/-- 6. Cleaning up keeps it: a value, and what is in variables. -/
def clean (pr : Prog) (I : Inv) : Says := ∀ f n, I.does f → ∀ st, (∀ l, I.Pre (.clean l) st →
    match step pr f n (.clean l) st with | .bad _ => False | .stop => True | .ok (v, st') => I.Post (.clean l) st v st') ∧
  ∀ l ρ, I.Pre (.vars l ρ) st → match step pr f n (.vars l ρ) st with | .bad _ => False | .stop => True | .ok (v, st') => I.Post (.vars l ρ) st v st'
/-- There is no event there: that does not happen. -/
def there (pr : Prog) (I : Inv) : Says := ∀ k i ρ st, I.Pre (.ev k i ρ) st → what pr k i ≠ none
/-- 7. It holds where a program begins. -/
def begins (J : Judge) (I : Prog → Inv) : Says := ∀ pr k, J pr k = true → ∀ orc, (I pr).Pre (.call k [] []) { objs := pr.globs.map fun v => { val := v }, orc := orc }
/-- 8. What is promised of a function that is not in ku keeps it, for each of the promises of `Library.lean`. -/
def promise (I : Inv) (p : Promise) : Says := ∀ args st, I.Pre (.call 0 args []) st →
  match p.run args st with | .bad _ => False | .stop => True | .ok (v, st') => I.Post (.call 0 args []) st v st'
/-- 9. Events made of a tree that the rules of types take fit together: each place is of the type that it is used as, only what
has no owner is copied, and each way leads somewhere. `Fits`: what that means for one function. That `trace.rs` makes the same
events is not a theorem: it is compared, function by function. -/
def fits (Fits : Defs → Fn → Array Mean.Node → Prop) : Says := ∀ (c : Mean.Cfg) n, c.D.ok = .ok () → Fn.ok c.D c.F = .ok () → Fits c.D c.F (Mean.events c n)
/-! ## The parts give the whole: proven -/
/-- All that has to be shown of the machine for one program. -/
structure Parts (pr : Prog) (I : Inv) : Prop where
  event : ∀ m, event pr I m
  there : there pr I
  call : call pr I
  clean : clean pr I
theorem step_does (h : Parts pr I) (hf : I.does f) : I.does (step pr f n) := by
  intro t st hp
  cases t with
  | ev k i ρ =>
    cases hm : what pr k i with
    | none => exact absurd hm (h.there k i ρ st hp)
    | some m => exact h.event m f n hf k i ρ st hm hp
  | call k args vars => exact h.call f n hf k args vars st hp
  | clean l => exact (h.clean f n hf st).1 l hp
  | vars l ρ => exact (h.clean f n hf st).2 l ρ hp
theorem run_does (h : Parts pr I) : ∀ n, I.does (run pr n)
  | 0 => fun _ _ _ => trivial
  | n + 1 => step_does h (run_does h n)
/-- 4 to 7 give 1. -/
theorem safe_of (I : Prog → Inv) (h : ∀ pr k, J pr k = true → Parts pr (I pr)) (hb : begins J I) : safe J := by
  intro pr k hj n orc w hw
  have := run_does (h pr k hj) n _ _ (hb pr k hj orc)
  simp only [Prog.go] at hw
  simp [hw] at this
/-- 4 to 7 give 2, if `Post` of a call says that nothing was lost. -/
theorem once_of (I : Prog → Inv) (h : ∀ pr k, J pr k = true → Parts pr (I pr)) (hb : begins J I)
    (hp : ∀ pr k st v st', st.lost = false → (I pr).Post (.call k [] []) st v st' → st'.lost = false) : once J := by
  intro pr k hj n orc v st hv
  have := run_does (h pr k hj) n _ _ (hb pr k hj orc)
  simp only [Prog.go] at hv
  simp only [hv] at this
  exact hp pr k _ _ _ rfl this
/-- 4 to 7 give 3, in the same way. -/
theorem still_of (I : Prog → Inv) (own : Prog → Bool) (h : ∀ pr k, J pr k = true → Parts pr (I pr)) (hb : begins J I)
    (hp : ∀ pr k st v st', own pr = true → st.changed = false → (I pr).Post (.call k [] []) st v st' → st'.changed = false) : still J own := by
  intro pr k hj ho n orc v st hv
  have := run_does (h pr k hj) n _ _ (hb pr k hj orc)
  simp only [Prog.go] at hv
  simp only [hv] at this
  exact hp pr k _ _ _ ho rfl this
#print axioms safe_of
end Ku.Theorems
