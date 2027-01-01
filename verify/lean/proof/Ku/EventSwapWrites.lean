import Ku.EventSwapWas
import Ku.EventWriteCarry
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def swapWritesJ (r : Found) (G was : Judge.Got) : J Unit := do
  let turn ← ofD (turns · r.ty)
  bringing [G.v,was.v] (for a in r.at_ do write a (.of turn) r.by_)

/-- The actual swap write checks the freedom of both values carried
through it. In particular the old value has not been assumed disjoint
from the changed object simply because it was successfully read. -/
theorem swap_writes_relation {c : Cx} {r : Found} {G was : Judge.Got} {w : W}
    (ok : Ok c (swapWritesJ r G was c w).2) :
    Acts c r.at_ (turns c.D r.ty) w.f (swapWritesJ r G was c w).2.f ∧
      ∀ q ∈ r.at_, Told c q (.of (turns c.D r.ty)) ∧
        Free c q (turns c.D r.ty) (fitG c.D r.ty G).v.loans ∧
        Free c q (turns c.D r.ty) was.v.loans := by
  have h : Tri c (fun s => s.f = w.f)
      (bringing [G.v,was.v] (for a in r.at_ do write a (.of (turns c.D r.ty)) r.by_)) fun _ s =>
    Acts c r.at_ (turns c.D r.ty) w.f s.f ∧
      ∀ q ∈ r.at_, Told c q (.of (turns c.D r.ty)) ∧
        Free c q (turns c.D r.ty) (fitG c.D r.ty G).v.loans ∧
        Free c q (turns c.D r.ty) was.v.loans := by
    apply tri_bringing
    · intro s H hs; exact hs
    · intro s H hs; exact hs
    · intro H
      exact (tri_writes (c := c) (L := r.at_) (H := H ++ [G.v,was.v]) (f := w.f)
        (es := turns c.D r.ty) (by_ := r.by_)).post fun _ _ h =>
        ⟨h.1,fun q hq => ⟨(h.2 q hq).1,((h.2 q hq).2 G.v (by simp)).fit,
          (h.2 q hq).2 was.v (by simp)⟩⟩
  exact h.spec w rfl ok

/-- When the old value is held, the E write relation proves that its
metadata stays valid through the concrete machine write. -/
theorem swap_old_after_write {c : Cx} {g : Call} {ρ : Env} {st s : St}
    {a : Base.At} {v u : Val} {t : Ty} {q : Loan} {r : Found}
    {G was : Judge.Got} {w : W}
    (hD : g.S.D = c.D) (ht : r.ty = t)
    (wr : Wr c g ρ st a v s q t) (fit : Fits g.S false g.T u t)
    (said : Said g ρ st u t was.v) (hq : q ∈ r.at_)
    (ok : Ok c (swapWritesJ r G was c w).2) :
    Said g ρ s u t was.v := by
  apply said_after_write wr fit said
  have hh := ((swap_writes_relation ok).2 q hq).2.2
  simpa only [hD,ht] using hh

#print axioms swap_writes_relation
#print axioms swap_old_after_write
end Ku.Event.Revised
