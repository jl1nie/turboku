import Ku.EventCore
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- The judge fact remains unchanged; the proof reads just the one
initialization handle as bad until fill. This changes neither There
nor Leads nor the machine. -/
def mask (x : Nat) (f : Fact) : Fact :=
  { f with vs := f.vs.modify x fun v => { v with has := .bad "not filled yet" } }

theorem mask_size (x : Nat) (f : Fact) : (mask x f).vs.size = f.vs.size := by simp [mask]

/-- The pending handle is real, and its pointed-to node is live but empty. -/
structure Pending (ρ : Env) (st : St) (x : Nat) : Prop where
  node : ∃ o b born, st.var ρ x = .ok (.ref o [] true none born true) ∧
    st.objs[o]? = some b ∧ b.live = true ∧ b.val = .none ∧ b.arena.isSome = true

structure MaskForm extends Form where
  pending : Nat → Nat → Option Nat

/-- The waiting node is allocated during the present call, unlike an
outer node reached via a captured reference. -/
def PendingFresh (g : Call) (ρ : Env) (st : St) (x : Nat) : Prop :=
  ∃ o born, st.var ρ x = .ok (.ref o [] true none born true) ∧ g.start ≤ o

def MaskEdgeFacts (M : MaskForm) (k i : Nat) (w : W) : Prop :=
  ∀ t f, (t,f) ∈ (goes (M.cx k) i w).2 →
    (M.F k t).vs.size = f.vs.size ∧
    (match M.pending k t with
      | none => (M.F k t).has f = true
      | some x => (mask x (M.F k t)).has (mask x f) = true) ∧
    (∀ x, M.pending k t = some x → ((M.F k t).vs.getD x {}).has = .full)

end Ku.Event.Revised
