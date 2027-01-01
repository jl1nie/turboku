import Ku.EventSwapWrites
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def swapStoresJ (r : Found) (G : Judge.Got) : J Unit := do
  for a in r.at_ do store a G r.ty false (r.at_.length == 1 && a.way.isEmpty)

theorem swap_stores_eq (r : Found) (G : Judge.Got) :
    swapStoresJ r G = putStoresJ r G {} := rfl

def swapWritten (c : Cx) (r : Found) (G was : Judge.Got) (w : W) :=
  (swapWritesJ r G was c w).2

def swapStored (c : Cx) (r : Found) (G was : Judge.Got) (w : W) :=
  (swapStoresJ r G c (swapWritten c r G was w)).2

theorem swap_writes_more_none {c : Cx} {r : Found} {G was : Judge.Got} {w : W}
    (nonempty : r.at_ ≠ []) (ok : Ok c (swapWritten c r G was w)) :
    (swapWritten c r G was w).f.more = none := by
  have h : Tri c (fun _ => True)
      (bringing [G.v,was.v] (for a in r.at_ do write a (.of (turns c.D r.ty)) r.by_)) fun _ w =>
        w.f.more = none := by
    apply tri_bringing
    · intro _ _ _; trivial
    · intro w H h; exact h
    · intro H
      exact (tri_put_writes_none (c := c) (L := r.at_) (es := turns c.D r.ty)
        (by_ := r.by_) nonempty).pre fun _ _ => trivial
  exact h.spec w trivial ok

/-- Actual nested swap write/store, before marks and binding old.
The old value remains a carried Said after the write; all memory and
live invariants are established by the E write/store lemmas. -/
theorem swap_nested_write {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {d : List Nat} {a : Base.At} {r : Found}
    {t : Ty} {v u : Val} {q : Loan} {G was : Judge.Got} {w : W}
    (at_ : At c g ρ st w.f) (live : Live S g k ρ st d)
    (read : st.read a = .ok u) (nested : a.way ≠ [])
    (ty : tyAt g.S.D (g.T a.o).ty a.way = some t)
    (ht : r.ty = t) (fit : Fits g.S false g.T v t)
    (oldfit : Fits g.S false g.T u t) (oldsaid : Said g ρ st u t was.v)
    (way : Way g ρ q false a.o a.way) (hq : q ∈ r.at_)
    (apart : Apart c g ρ q (turns g.S.D t))
    (node : (g.T a.o).node = true → ∀ r ∈ refs v, There st r ∧ Firm g r)
    (rely : Rely c g ρ) (said : Said g ρ st v t G.v) (full : G.v.has = .full)
    (okW : Ok c (swapWritten c r G was w))
    (okS : Ok c (swapStored c r G was w))
    (outSafe : WriteOutSafe c g st a v)
    (aside : ∀ s, st.write a v = .ok s → Aside g ρ s (swapStored c r G was w).f) :
    ∃ s, st.write a v = .ok s ∧ AtMore c g ρ s (swapStored c r G was w).f ∧
      Live S g k ρ s d ∧ Said g ρ s u t was.v := by
  have eq : swapStored c r G was w = putStoresW c r G {} (swapWritten c r G was w) := by
    unfold swapStored putStoresW; rw [swap_stores_eq]
  rw [eq] at okS
  obtain ⟨acts,free⟩ := swap_writes_relation okW
  obtain ⟨store,kept⟩ := put_stores_general okS
  have act := ht ▸ acts
  rw [← at_.typ.D] at act
  have sto := ht ▸ store
  rw [← eq] at sto
  have fr : Free c q (turns g.S.D t) (fitG c.D t G).v.loans := by
    simpa only [at_.typ.D,ht] using (free q hq).2.1
  have ke := ht ▸ kept q hq
  have ne : r.at_ ≠ [] := by intro h; rw [h] at hq; cases hq
  have hm : (swapStored c r G was w).f.more = none := by
    rw [eq,put_stores_more okS]
    exact swap_writes_more_none ne okW
  obtain ⟨sf,sh⟩ := said_fit at_.typ.D fit said
  obtain ⟨s,hw,after,later⟩ := put_nested_suffix at_ live read nested ty fit way apart node rely hq sf
    (sh.trans full) act fr sto ke outSafe aside hm
  obtain ⟨s',hw',wr⟩ := Ku.Event.nested_write_wr read nested live.fine.mem ty fit way at_.tab apart node
  have eqs : s' = s := by rw [hw] at hw'; exact (Base.Got.ok.inj hw').symm
  subst s'
  exact ⟨s,hw,after,later,swap_old_after_write at_.typ.D ht wr oldfit oldsaid hq okW⟩

#print axioms swap_stores_eq
#print axioms swap_writes_more_none
#print axioms swap_nested_write
end Ku.Event.Revised
