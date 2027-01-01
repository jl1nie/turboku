import Ku.EventSwapWholeLive
import Ku.EventFillGeneral
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem fill_stores_more {c : Cx} {r : Found} {G : Judge.Got} {p : Place} {w : W}
    (ok : Ok c (fillStores r G p c w).2) :
    (fillStores r G p c w).2.f.more = w.f.more := by
  have h : Tri c (fun s => s.f.more = w.f.more) (fillStores r G p) fun _ s => s.f.more = w.f.more := by
    unfold fillStores
    have store : Tri c (fun s => s.f.more = w.f.more)
        (forIn r.at_ PUnit.unit fun a _ => do store a G r.ty true false; pure (.yield PUnit.unit))
        fun _ s => s.f.more = w.f.more := by
      apply (tri_for (I := fun (_ : PUnit) s => s.f.more = w.f.more))
      intro a _ u
      exact by_seq tri_store_more fun _ => tri_pure fun _ h => h
    refine by_seq store fun _ => ?_
    cases p.root
    · exact tri_upd fun _ h => h
    · exact tri_pure fun _ h => h
  exact h.spec w rfl ok

/-- Actual nested fill: E's store and C's write produce all the local
invariants. More is retained by Judge.fill, so this version uses the
I condition that there is no pending +1 slot at this event. -/
theorem fill_nested_write_live {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {d : List Nat} {w : W} {r : Found} {p : Place}
    {G : Judge.Got} {v u : Val} {a : Base.At} {q : Loan}
    (at_ : AtMore c g ρ st w.f) (live : Live S g k ρ st d)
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
    (outSafe : WriteOutSafe c g st a v)
    (aside : ∀ s, st.write a v = .ok s → Aside g ρ s (fillStores r G p c w).2.f)
    (more : w.f.more = none) :
    ∃ s, st.write a v = .ok s ∧ AtMore c g ρ s (fillStores r G p c w).2.f ∧ Live S g k ρ s d := by
  obtain ⟨s,hw,wr⟩ := Ku.Event.nested_write_wr read nested live.fine.mem ty fit way at_.tab apart node
  have cov := fill_write_cov at_.cov at_.typ.D wr rely hq said full free freeV nested ok (aside s hw)
  obtain ⟨store,kept⟩ := (fill_store_tri (c := c) (r := r) (got := G) (p := p) (f := w.f)).spec w rfl ok
  obtain ⟨fitted,hhas⟩ := said_fit at_.typ.D fit said
  have typed := nested_write_typed at_.typ.typed live.fine.mem nested ty fit hw
  have typ := nested_write_typ wr at_.typ typed nested outSafe
  have tab := nested_write_tab wr at_.tab rely fitted (hhas.trans full) (kept q hq)
  have live' := live.write at_.toAt (live.fine.write ty (fits_relax fit) hw) hw (fun _ _ he => (nested he).elim)
  exact ⟨s,hw,AtMore.no_more ⟨cov,typ,tab⟩ ((fill_stores_more ok).trans more),live'⟩

#print axioms fill_stores_more
#print axioms fill_nested_write_live
end Ku.Event.Revised
