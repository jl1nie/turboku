import Ku.NumLink
import Ku.Lend
import Ku.Steps
import Ku.Theorems

/-! F: the local boundary between the judge and the machine.
The continuation is an induction hypothesis, not a proof that an arbitrary rest is safe.
Cleaning and the numerical branch/edge checks are named interfaces to the other parts. -/
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- As in Theorems.Inv.does, a stop is allowed, every bad is excluded. -/
def Safe (r : Base.Got α) (Q : α → Prop) : Prop :=
  match r with
  | .ok a => Q a
  | .stop => True
  | .bad _ => False

theorem Safe.bind {r : Base.Got α} {m : α → Base.Got β} {P : α → Prop}
    {Q : β → Prop} (h : Safe r P)
    (k : ∀ a, r = .ok a → P a → Safe (m a) Q) : Safe (r.bind m) Q := by
  cases r with
  | ok a => exact k a rfl h
  | bad w => exact h.elim
  | stop => trivial

theorem Safe.map {r : Base.Got α} {P Q : α → Prop}
    (h : Safe r P) (k : ∀ a, P a → Q a) : Safe r Q := by
  cases r with
  | ok a => exact k a h
  | bad w => exact h
  | stop => trivial

/-- A local state of the two machines. Type- and table-correctness are stated
separately because they are not consequences of Cov alone. -/
structure Before (c : Cx) (g : Call) (ρ : Env) (st : St) (w : W) : Prop where
  cov : Cov g ρ st w.f
  typ : Typ c g ρ st
  tab : Ku.Cover.Tab c g ρ st

/-- The actual cleanup suffix of Judge.does when the event's gone list is fixed. -/
def cleanJ (l : List (Nat × Bool)) : J Unit := do
  modify fun w => { w with gone := l }
  l.forM fun (x, m) => Ku.Judge.clean x m
  modify fun w => { w with held := [] }

/-- G/H/I: the cleaning part (function calls/drop, arena and numerical facts).
This is deliberately only a statement for .vars, not for an event. -/
def CleanRule (c : Cx) (rest : Rest) (g : Call) (ρ : Env)
    (st : St) (w : W) (l : List (Nat × Bool)) : Prop :=
  Cov g ρ st w.f → Ok c ((cleanJ l c) w).2 →
    Safe (rest (.vars l ρ) st) fun (_, st') =>
      ∃ g', Cov g' ρ st' ((cleanJ l c) w).2.f

/-- I: numerical expressions used by a condition are well-formed and safe.
Only the .when selector needs this interface. -/
def GuardRule (ρ : Env) (st : St) (e : Ev) : Prop :=
  ∀ l all n, e.by_ = .when l all n → Ku.Cover.Out ρ st n

/-- The induction hypothesis for successor events, with the branch-specific
fact weakening/checks of I (cov_has at the edge). -/
def EdgeRule (rest : Rest) (k : Nat) (e : Ev) (g : Call)
    (ρ : Env) (f : Fact) (Q : Val × St → Prop) : Prop :=
  ∀ i ∈ e.to, ∀ s, Cov g ρ s f → Safe (rest (.ev k i ρ) s) Q

theorem go_cov {rest : Rest} {k i : Nat} {e : Ev} {g : Call}
    {ρ : Env} {st : St} {f : Fact} {Q : Val × St → Prop}
    (hc : Cov g ρ st f) (edge : EdgeRule rest k e g ρ f Q) :
    Safe (goE rest k ρ e st i) Q := by
  unfold goE
  split
  · rename_i j hj
    exact edge j (List.mem_of_getElem? hj) st hc
  · trivial

/-- Ordinary control-flow selection changes no memory. The tag selector is
handled separately because it reads the discriminant. -/
theorem on_cov {rest : Rest} {k : Nat} {e : Ev} {g : Call}
    {ρ : Env} {st : St} {f : Fact} {Q : Val × St → Prop}
    (hc : Cov g ρ st f) (edge : EdgeRule rest k e g ρ f Q)
    (guard : GuardRule ρ st e) (notTag : ∀ p, e.what ≠ .tag p) :
    Safe (onE rest k e st ρ) Q := by
  have coin : ∀ i, Safe (goE rest k ρ e st.coin.2 i) Q :=
    fun _ => go_cov (same_coin.cov hc) edge
  unfold onE
  split
  · rename_i l all n hb
    dsimp only
    split
    · split
      · exact go_cov hc edge
      · split
        · exact coin _
        · have hn := guard l all n hb
          rcases hn with e0 | ⟨v, s, hs, he, _⟩
          · simp only [bind, e0, Got.bind]; trivial
          · rw [show n.eval st ρ = .ok (v, s) from he]
            exact go_cov (hs.cov hc) edge
    · exact go_cov hc edge
  · rename_i l p hb hw
    exact (notTag p hw).elim
  · split
    · trivial
    · split
      · exact go_cov hc edge
      · exact coin _

/-- The common suffix: prove the local operation, apply cleaning, and hand the
new Cov to the successor. The proof never asks the induction hypothesis about
the original event. -/
theorem done_cov {c : Cx} {rest : Rest} {k : Nat} {e : Ev} {g : Call}
    {ρ : Env} {st : St} {w : W} {Q : Val × St → Prop}
    (hc : Cov g ρ st w.f) (hj : Ok c ((cleanJ e.gone c) w).2)
    (clean : CleanRule c rest g ρ st w e.gone)
    (guard : ∀ s, GuardRule ρ s e)
    (edge : ∀ g', EdgeRule rest k e g' ρ ((cleanJ e.gone c) w).2.f Q)
    (notTag : ∀ p, e.what ≠ .tag p) :
    Safe (doneE rest k e st ρ) Q := by
  unfold doneE
  exact Safe.bind (clean hc hj) fun (_, s) _ ⟨g', h⟩ =>
    on_cov h (edge g') (guard s) notTag

#print axioms go_cov
#print axioms on_cov
#print axioms done_cov
end Ku.Event
