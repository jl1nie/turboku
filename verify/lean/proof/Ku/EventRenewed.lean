import Ku.EventInLocDeferred

/-! # After an arena began again: which places may still be gone through

`Renewed` is for H to show. With it a way through a reference is found after a reset as it is before one. -/

namespace Ku.G
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- `r` lies where `k` leads. Of a slice: in all of what it is a slice of. -/
def Next (st : St) (k r : Ref) : Prop := ∃ b u, st.objs[k.o]? = some b ∧ b.live = true ∧ b.val.get k.way = .ok u ∧ r ∈ refs u

/-- `x` leads there by `d` references, or into the same global variable by somebody else's hands. -/
def Behind (g : Call) (ρ : Env) (x d : Nat) (k : Ref) : Prop := From g ρ (.out x d) k ∨ ∃ n, g.firm x d (.glob n) ∧ 2 ≤ d ∧ k.o = n ∧ n < g.globs

/-- (H) If an arena began again in the caller, then a node is found behind one of its parameters only in a place that got another value since:
`looks` asks for that by the type (`Clean`). Before, there is nothing to ask. -/
def Renewed (c : Cx) (g : Call) (ρ : Env) (st : St) (f : Fact) : Prop := f.old = true → ∀ x d k r, Behind g ρ x d k → Next st k r → OfNode st r →
  Seen c (.out x d) → Clean c f (.out x d) → PastRecorded c f (.out x d) → .out x d ∈ f.renew
end Ku.G
namespace Ku.Cover
open Ku.Base Ku.Judge
set_option autoImplicit true

theorem less_trans {f f1 f2 : Fact} (h : Less f f1) (k : Less f1 f2) : Less f f2 := by
  have tr : ∀ {u v w : VF}, LessV u v → LessV v w → LessV u w := fun h k =>
    ⟨k.1.trans h.1, k.2.1.trans h.2.1, k.2.2.elim (fun e => by rw [e]; exact h.2.2) .inr⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.rest
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := k.rest
  refine ⟨k.size.trans h.size, fun x => tr (h.vs x) (k.vs x), fun l u hu => ?_, k.marks.trans h.marks, fun p hp => h.flags p (k.flags p hp),
    ⟨k1.trans h1, k2.trans h2, k3.trans h3, k4.trans h4, k5.trans h5, k6.trans h6⟩, k.asked.elim (fun e => by rw [e]; exact h.asked) .inr⟩
  obtain ⟨u1, i1, i2⟩ := h.outs l u hu; obtain ⟨u2, j1, j2⟩ := k.outs l u1 i1; exact ⟨u2, j1, tr i2 j2⟩

theorem clean_less {c : Cx} {f f' : Fact} {l : Loc} (h : Less f f') (hc : Clean c f' l) : Clean c f l := by
  obtain ⟨h1, h2, h3, h4, _⟩ := h.rest
  intro a b d
  have := hc a b d
  rw [h1, h2, h3, h4] at this
  refine ⟨this.1, fun o => ?_⟩
  have := this.2 o
  cases l <;> simp only [PastExempt, h3] at this ⊢ <;> exact this

theorem renewed_less {c : Cx} {g : Call} {ρ : Env} {st : St} {f f' : Fact} (h : Less f f') (hr : Ku.G.Renewed c g ρ st f) : Ku.G.Renewed c g ρ st f' := by
  obtain ⟨h1, h2, h3, _⟩ := h.rest
  intro old x d k r a b n s cl pr
  rw [h3]
  refine hr (h2 ▸ old) x d k r a b n s (clean_less h cl) ?_
  intro o y e he
  have := pr (h2 ▸ o) y e he
  simpa only [PastExempt, h3] using this

theorem renewed_same {c : Cx} {g : Call} {ρ : Env} {st s : St} {f : Fact} (h : Same st s) (hr : Ku.G.Renewed c g ρ st f) : Ku.G.Renewed c g ρ s f := by
  intro old x d k r a ⟨b, u, h1, h2⟩ n sn cl pr
  exact hr old x d k r a ⟨b, u, by rw [← h.objs]; exact h1, h2⟩ (by simpa only [OfNode, h.objs] using n) sn cl pr

/-- Before the first reset there is nothing to ask. -/
theorem renewed_before_reset {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact} (old : f.old = false) : Ku.G.Renewed c g ρ st f :=
  fun h => by rw [old] at h; cases h

/-- What lies where a place leads is behind what that place is told by. -/
theorem renewed_ready {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact} {l : Loan} {b : Bool} {a : Base.At} {v : Val} {r : Ref}
    (hr : Ku.G.Renewed c g ρ st f) (way : Way g ρ l b a.o a.way) (read : st.read a = .ok v) (hv : r ∈ refs v)
    (clean : Clean c f l.loc) (seen : Seen c l.loc) (past : PastRecorded c f l.loc) : OutRenewReady st f l.loc r := by
  intro x d e old node
  obtain ⟨k, _, w, h1, h2, h3, _⟩ := way
  obtain ⟨b0, g1, g2, g3⟩ := read_get read
  rw [h3, get_app] at g3
  obtain ⟨u, g4, g5⟩ := Got.bind_ok g3
  rw [e] at h1 clean seen past ⊢
  exact hr old x d k r (.inl h1) ⟨b0, u, by rw [h2]; exact g1, g2, g4, refs_of g5 r hv⟩ node seen clean past

end Ku.Cover
