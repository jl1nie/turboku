import Ku.EventSwapNested
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- A non-whole swap can target an entire object (global, captured
variable or dereferenced object). The old value is carried through
the real root write, just as for a nested place. -/
theorem swap_root_write {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {d : List Nat} {a : Base.At} {r : Found}
    {t : Ty} {v u : Val} {q : Loan} {G was : Judge.Got} {w : W}
    (at_ : At c g ρ st w.f) (live : Live S g k ρ st d)
    (read : st.read a = .ok u) (root : a.way = []) (oldNonempty : u ≠ .none)
    (noArena : NoArenaAt st a.o)
    (ready : ∀ x, ρ.lookup x = some a.o → ScalarReady (g.T a.o).ty v)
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
  obtain ⟨s,hw,after,later⟩ := put_root_suffix at_ live read root oldNonempty noArena ready ty fit way apart node rely hq sf
    (sh.trans full) act fr sto ke outSafe aside hm
  have hw0 : st.write {o := a.o} v = .ok s := by
    cases a with
    | mk o path sl since =>
      change path = [] at root
      subst path
      exact hw
  have wr : Wr c g ρ st a v s q t := by
    refine ⟨live.fine.mem,hw,?_,ty,fit,way,at_.tab,apart,node⟩
    exact whole_write_lasts hw0 noArena
  exact ⟨s,hw,after,later,swap_old_after_write at_.typ.D ht wr oldfit oldsaid hq okW⟩

#print axioms swap_root_write
end Ku.Event.Revised
