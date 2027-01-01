import Ku.GPuts
import Ku.GSpare
/-! # G 22: the promise of a call is so as long as it runs, whatever is made since -/
namespace Ku.G
open Ku.Base Ku.Judge Ku.Cover Ku.Event Ku.Event.Revised
set_option autoImplicit true

theorem Clear.grow {c : Cx} {g : Call} {U : Objs} (h : Clear c g) (le : Objs.le g.T U) (low : g.start ≤ g.T.n) (outs : ∀ x d r, g.outs x d r → r.o < g.T.n) : Clear c { g with T := U } := by
  have hT : ∀ {o : Nat}, o < g.T.n → ({ g with T := U } : Call).T o = g.T o := fun lt => le.2 _ lt
  have hard : ∀ {o : Nat}, o < g.T.n → (Hard { g with T := U } o ↔ Hard g o) := fun lt => back_hard le lt
  refine ⟨h.one, h.noin, fun x d k0 hk hh => ?_, fun p hp q ρ o way e1 e2 e3 hh hr x d k0 hot hk ho ne e k1 rb tw => ?_, ⟨fun o lt hh w => h.hit.1 o lt ((hard (Nat.lt_of_lt_of_le lt low)).mp hh) w, h.hit.2⟩, fun r hr => ?_,
    fun p hp q ρ o way e1 e2 e3 hh hr x d k0 hot hk ho ne => ?_⟩
  · have lt := outs _ _ _ hk
    rw [hT lt]; exact h.hard x d k0 hk ((hard lt).mp hh)
  · have lt := outs _ _ _ hk
    rw [hT lt]
    rw [ho] at lt
    exact h.base p hp q ρ o way e1 e2 e3 (fun h1 => hh ((hard lt).mpr h1)) (back_reaches le lt hr) x d k0 hot hk ho ne e k1 rb tw
  · obtain ⟨h1, h2, h3, h4⟩ := h.spare r hr
    have lt := Nat.lt_of_lt_of_le h1 low
    refine ⟨h1, fun hh => h2 ((hard lt).mp hh), by unfold RefT at h3 ⊢; rw [hT lt]; exact h3, fun p hp q ρ0 o way tw e1 e2 hr eo => ?_⟩
    rw [hT lt]
    exact h4 p hp q ρ0 o way tw e1 e2 (back_reaches le (eo ▸ lt) hr) eo
  · have lt := ho ▸ outs _ _ _ hk
    exact h.other p hp q ρ o way e1 e2 e3 (fun h1 => hh ((hard lt).mpr h1)) (back_reaches le lt hr) x d k0 hot hk ho ne
#print axioms Clear.grow
end Ku.G
