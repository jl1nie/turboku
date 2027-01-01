import Ku.EventPastWrites
import Ku.EventFillNestedLive
import Ku.EventSwapRoot
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000
theorem fill_nested_write_core {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {d : List Nat} {w : W} {r : Found} {p : Place}
    {G : Judge.Got} {v u : Val} {a : Base.At} {q : Loan}
    (at_ : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (read : st.read a = .ok u) (nested : a.way ≠ [])
    (ty : tyAt g.S.D (g.T a.o).ty a.way = some r.ty)
    (fit : Fits g.S false g.T v r.ty) (way : Way g ρ q false a.o a.way)
    (apart : Apart c g ρ q (turns g.S.D r.ty))
    (node : (g.T a.o).node = true → ∀ r ∈ refs v, There st r ∧ Firm g r)
    (rely : Rely c g ρ) (hq : q ∈ r.at_)
    (said : Said g ρ st v r.ty G.v) (full : G.v.has = .full)
    (free : FillFree c r.at_ (turns g.S.D r.ty) w.f)
    (freeV : Free c q (turns g.S.D r.ty) G.v.loans)
    (ok : Ok c (fillStores r G p c w).2)
    (aside : ∀ s, st.write a v = .ok s → Aside g ρ s (fillStores r G p c w).2.f)
    (more : w.f.more = none) :
    ∃ s, st.write a v = .ok s ∧ AtCore c g ρ s (fillStores r G p c w).2.f ∧ Live S g k ρ s d := by
  obtain ⟨s,hw,wr⟩ := Ku.Event.nested_write_wr read nested live.fine.mem ty fit way at_.tab apart node
  have cov := fill_write_cov at_.cov at_.typ.D wr rely hq said full free freeV nested ok (aside s hw)
  obtain ⟨store,kept⟩ := (fill_store_tri (c := c) (r := r) (got := G) (p := p) (f := w.f)).spec w rfl ok
  obtain ⟨fitted,hhas⟩ := said_fit at_.typ.D fit said
  have typed := nested_write_typed at_.typ.typed live.fine.mem nested ty fit hw
  have typ := nested_write_typ_core wr at_.typ typed nested
  have tab := nested_write_tab wr at_.tab rely fitted (hhas.trans full) (kept q hq)
  have live' := live.write_core at_ (live.fine.write ty (fits_relax fit) hw) hw (fun _ _ he => (nested he).elim)
  exact ⟨s,hw,⟨cov,typ,tab,More.none ((fill_stores_more ok).trans more)⟩,live'⟩

theorem swap_root_write_core {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {d : List Nat} {a : Base.At} {r : Found}
    {t : Ty} {v u : Val} {q : Loan} {G was : Judge.Got} {w : W}
    (at_ : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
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
    (aside : ∀ s, st.write a v = .ok s → Aside g ρ s (swapStored c r G was w).f) :
    ∃ s, st.write a v = .ok s ∧ AtCore c g ρ s (swapStored c r G was w).f ∧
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
  obtain ⟨s,hw,after,later⟩ := put_root_suffix_core at_ live read root oldNonempty noArena ready ty fit way apart node rely hq sf
    (sh.trans full) act fr sto ke aside hm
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

theorem swap_nested_write_core {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {d : List Nat} {a : Base.At} {r : Found}
    {t : Ty} {v u : Val} {q : Loan} {G was : Judge.Got} {w : W}
    (at_ : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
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
    (aside : ∀ s, st.write a v = .ok s → Aside g ρ s (swapStored c r G was w).f) :
    ∃ s, st.write a v = .ok s ∧ AtCore c g ρ s (swapStored c r G was w).f ∧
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
  obtain ⟨s,hw,after,later⟩ := put_nested_suffix_core at_ live read nested ty fit way apart node rely hq sf
    (sh.trans full) act fr sto ke aside hm
  obtain ⟨s',hw',wr⟩ := Ku.Event.nested_write_wr read nested live.fine.mem ty fit way at_.tab apart node
  have eqs : s' = s := by rw [hw] at hw'; exact (Base.Got.ok.inj hw').symm
  subst s'
  exact ⟨s,hw,after,later,swap_old_after_write at_.typ.D ht wr oldfit oldsaid hq okW⟩


#print axioms fill_nested_write_core
#print axioms swap_root_write_core
#print axioms swap_nested_write_core
end Ku.Event.Revised
