import Ku.EventOutOff
namespace Ku.Event.Revised
open Ku Ku.Judge
set_option autoImplicit true

theorem forIn_id_inv {P : β → Prop} {l : List α} {b : β}
    {f : α → β → Id (ForInStep β)}
    (start : P b)
    (step : ∀ a z, P z → match (f a z).run with
      | .yield z' | .done z' => P z') :
    P (forIn l b f : Id β).run := by
  induction l generalizing b with
  | nil => exact start
  | cons a l ih =>
    rw [List.forIn_cons]
    have hh := step a b start
    cases he : (f a b).run with
    | done z =>
      change f a b = ForInStep.done z at he
      change P (match f a b with | .done b => b | .yield b => (forIn l b f : Id β).run)
      change (match f a b with | .yield z' | .done z' => P z') at hh
      rw [he] at hh ⊢; exact hh
    | yield z =>
      change f a b = ForInStep.yield z at he
      change P (match f a b with | .done b => b | .yield b => (forIn l b f : Id β).run)
      change (match f a b with | .yield z' | .done z' => P z') at hh
      rw [he] at hh ⊢
      exact ih hh

theorem begins_noVar (c : Cx) : NoVarOuts (begins c) := by
  unfold begins
  simp only [Id.run, bind, pure]
  split
  · apply forIn_id_inv
    · apply forIn_id_inv
      · intro l v h; cases h
      · intro x z hz
        change NoVarOuts (forIn _ z _ : Id Fact)
        apply forIn_id_inv hz
        intro a z hz
        simp only [Id.run]
        cases h : fullOf c.f.types a <;> first | exact hz | (split <;> rename_i z' heq <;> split at heq <;> cases heq <;> exact hz)
    · intro x z hz
      simp only [Id.run]
      by_cases h1 : fns c.D (c.f.types.getD x .void) = true <;>
        by_cases h3 : (marky c.D (c.f.types.getD x .void) && (deref (c.f.types.getD x .void)).isNone) = true <;>
        simp only [h1,h3,Bool.false_eq_true,ite_true,ite_false] <;> first | exact hz | (split <;> rename_i z' heq <;> split at heq <;> cases heq <;> exact hz)
  · apply forIn_id_inv
    · intro l v h; cases h
    · intro x z hz
      simp only [Id.run]
      by_cases h1 : fns c.D (c.f.types.getD x .void) = true <;>
        by_cases h3 : (marky c.D (c.f.types.getD x .void) && (deref (c.f.types.getD x .void)).isNone) = true <;>
        simp only [h1,h3,Bool.false_eq_true,ite_true,ite_false] <;> first | exact hz | (split <;> rename_i z' heq <;> split at heq <;> cases heq <;> exact hz)
/-- I's table property, independent of memory and At. -/
def TableNoVar (M : Form) : Prop := ∀ k i, NoVarOuts (M.F k i)

theorem table_outOff {M : Form} (h : TableNoVar M) (k i x : Nat) :
    OutOff x (M.F k i) := noVar_off (h k i)

/-- The I worklist need only prove that each inserted fact is obtained
from an entrance, an accepted edge, or a join preserving NoVarOuts. -/
inductive TableFact (c : Cx) (edge : Fact → Fact → Prop) : Fact → Prop
  | entry : TableFact c edge (begins c)
  | next : TableFact c edge f → edge f f' → TableFact c edge f'
  | join : TableFact c edge f → TableFact c edge f' → TableFact c edge (f.join f')

theorem tableFact_noVar {c : Cx} {edge : Fact → Fact → Prop}
    (preserve : ∀ f f', edge f f' → NoVarOuts f → NoVarOuts f')
    (h : TableFact c edge f) : NoVarOuts f := by
  induction h with
  | entry => exact begins_noVar c
  | next _ he ih => exact preserve _ _ he ih
  | join _ _ ih ih' => exact join_outs_noVar ih ih'

#print axioms begins_noVar
#print axioms tableFact_noVar
#print axioms table_outOff
end Ku.Event.Revised
