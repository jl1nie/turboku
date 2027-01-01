import Ku.EventMask
import Ku.EventPastControl
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1500000

structure PendingCore (c : Cx) (g : Call) (ρ : Env) (st : St) (f : Fact) (x : Nat) : Prop where
  at_ : AtCore c g ρ st (mask x f)
  pending : Pending ρ st x
  full : (f.vs.getD x {}).has = .full

def MaskedCore (c : Cx) (g : Call) (ρ : Env) (st : St) (f : Fact) : Option Nat → Prop
  | none => AtCore c g ρ st f
  | some x => PendingCore c g ρ st f x

def LiveMaskedCore (S : World) (c : Cx) (g : Call) (k : Nat) (ρ : Env) (st : St) (f : Fact)
    (mode : Option Nat) (dead : List Nat) : Prop :=
  MaskedCore c g ρ st f mode ∧ Live S g k ρ st dead ∧
    (∀ x, mode = some x → PendingFresh g ρ st x)

theorem masked_core_has {c : Cx} {g : Call} {ρ : Env} {st : St} {f f' : Fact} {mode : Option Nat}
    (h : MaskedCore c g ρ st f mode)
    (weak : match mode with | none => f'.has f = true | some x => (mask x f').has (mask x f) = true)
    (size : f'.vs.size = f.vs.size)
    (full : ∀ x, mode = some x → (f'.vs.getD x {}).has = .full) :
    MaskedCore c g ρ st f' mode := by
  cases mode with
  | none => exact h.has weak size
  | some x =>
    exact ⟨h.at_.has weak (by rw [mask_size,mask_size,size]),h.pending,full x rfl⟩

def MaskCoreEdgeRule (M : MaskForm) (rest : Rest) (k i : Nat) (w : W) (g : Call) (ρ : Env) : Prop :=
  ∀ g' s t f, Grown g g' → (t,f) ∈ (goes (M.cx k) i w).2 →
    LiveMaskedCore M.S (M.cx k) g' k ρ s f (M.pending k t) (M.dead k t) →
    Safe (rest (.ev k t ρ) s) (fun (v,s') => M.Ret k g v s')

end Ku.Event.Revised
