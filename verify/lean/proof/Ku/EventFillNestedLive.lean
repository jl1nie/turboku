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

theorem fill_nested_place_live {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {d : List Nat} {w : W} {v : Val} {G : Judge.Got}
    {p : Place} {t : Ty}
    (at_ : AtMore c g ρ st w.f) (live : Live S g k ρ st d)
    (ty : ReadType c g ρ p t false)
    (rootFull : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full)
    (said : Said g ρ st v t G.v) (fit : Fits g.S false g.T v t) (full : G.v.has = .full)
    (okFind : Ok c (fillFind c w p).2)
    (okStores : Ok c (fillPost c w p G))
    (nested : ∀ a s, st.place ρ p = .ok (a,s) → a.way ≠ [])
    (rely : Rely c g ρ)
    (free : FillFree c (fillFind c w p).1.at_ (turns g.S.D t) (fillFind c w p).2.f)
    (apart : ∀ q ∈ (fillFind c w p).1.at_, Apart c g ρ q (turns g.S.D t))
    (freeV : ∀ q ∈ (fillFind c w p).1.at_, Free c q (turns g.S.D t) G.v.loans)
    (node : ∀ a s, st.place ρ p = .ok (a,s) → (g.T a.o).node = true → ∀ r ∈ refs v, There s r ∧ Firm g r)
    (outSafe : ∀ a s, st.place ρ p = .ok (a,s) → WriteOutSafe c g s a v)
    (aside : ∀ a s s', st.place ρ p = .ok (a,s) → s.write a v = .ok s' → Aside g ρ s' (fillPost c w p G).f)
    (more : w.f.more = none) :
    Safe ((st.place ρ p).bind fun (a,s) => s.write a v) fun s =>
      AtMore c g ρ s (fillPost c w p G).f ∧ Live S g k ρ s d := by
  obtain ⟨hr,ht,hi⟩ := ty
  obtain ⟨hfact,hfind⟩ := (tri_find at_.tab at_.typ at_.cov hr ht hi rootFull).spec w rfl okFind
  rcases hfind with hstop | ⟨a,s,hs,he,hfound⟩
  · simp [hstop,Got.bind,Safe]
  · rcases hfound with found | ⟨hfalse,_⟩
    · obtain ⟨u,hu,_,hty⟩ := found.here
      obtain ⟨q,hq,way⟩ := found.loan
      have aty := here_ty found.here
      have rty := found.ty
      have hat : AtMore c g ρ s (fillFind c w p).2.f := hfact.symm ▸ at_.same hs
      have hm : (fillFind c w p).2.f.more = none := by rw [show (fillFind c w p).2.f = w.f from hfact]; exact more
      obtain ⟨s',hw,after,later⟩ := fill_nested_write_live
        (w := (fillFind c w p).2) (r := (fillFind c w p).1) (p := p)
        hat (live.same hs) hu (nested a s he) (rty.symm ▸ aty)
        (rty.symm ▸ fit) way (rty.symm ▸ apart q hq) (node a s he)
        rely hq (rty.symm ▸ Ku.Event.same_said hs said) full (rty.symm ▸ free)
        (rty.symm ▸ freeV q hq) okStores (outSafe a s he) (aside a s · he) hm
      rw [he,Got.bind]
      dsimp only
      rw [hw]
      exact ⟨after,later⟩
    · cases hfalse

#print axioms fill_nested_place_live
#print axioms fill_stores_more
#print axioms fill_nested_write_live
end Ku.Event.Revised
