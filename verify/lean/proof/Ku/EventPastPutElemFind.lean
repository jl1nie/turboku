import Ku.EventPutElementHere
import Ku.EventPutPlaceEnd
import Ku.FFill
import Ku.FPutMore
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2000000

theorem put_zero_elem_core {c : Cx} {g : Call} {ρ : Env} {st : St} {a : Base.At} {i : Idx}
    (ht : TypCore c g ρ st) (zero : Zero a) (hi : IdxOk st ρ i) (notNear : i ≠ .near) :
    st.at_ ρ true a [.elem i] = .stop := by
  obtain ⟨b0,h1,h2⟩ := ht.first
  obtain ⟨o,w,s,since⟩ := a
  obtain ⟨rfl,rfl,rfl⟩ := zero
  have hr : st.read ⟨0, [], some (0, 0), since⟩ = .ok b0.val := by
    simp [St.read,St.obj,h1,h2,bind,Got.bind,Val.get]
  cases i with
  | near => exact (notNear rfl).elim
  | last => exact hi.elim
  | any => simp [St.at_,hr,bind,Got.bind]
  | lit n s => cases hi; simp [St.at_,hr,bind,Got.bind] <;> omega
  | var x s =>
    obtain ⟨rfl,v,hv,hn⟩ := hi
    rcases hn with rfl | ⟨m,rfl⟩ <;> simp [St.at_,hr,hv,St.num,bind,Got.bind] <;> intro h3 h4 <;> omega

/-- The full find for an ordinary terminal element. The prefix is the
actual judge find and the last real index is chosen by more=true.
Only the prefix value must be nonnone; the target slot need not be. -/
theorem put_elem_find_core {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {p : Place} {i : Idx} {t u : Ty} {bare : Bool}
    (h : AtCore c g ρ st w.f) (ty : ReadType c g ρ p t bare)
    (elemTy : stepTy g.S.D (t,bare) (.elem i) = some (u,false))
    (findReady : FindReady c g ρ st w.f p)
    (rootFull : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full)
    (idxTy : okIdx c i) (ready : IdxReady w.f i)
    (notNear : i ≠ .near) (ok : Ok c (find p false c w).2) :
    Safe (st.place ρ (elemPlace p i) true) fun (b,s) =>
      Same st s ∧ b.way ≠ [] ∧ tyAt g.S.D (g.T b.o).ty b.way = some u ∧
      (∃ old, s.read b = .ok old) ∧ (find (elemPlace p i) false c w).1.ty = u ∧
      ∃ q ∈ (find (elemPlace p i) false c w).1.at_, Way g ρ q false b.o b.way := by
  obtain ⟨_,hfind⟩ := (tri_find_core_ready h.tab h.typ h.cov ty findReady rootFull).spec w rfl ok
  have eq := find_elem_eq rootFull ready notNear ok
  have okIdx0 : Ok c (idx i c w).2 := by
    rw [idx_ready_noop ready]
    exact (find_f (c := c) (p := p) (f := w.f)).mono w ok
  have hi0 := ((tri_idx_core h.typ h.cov idxTy).spec w rfl okIdx0).2
  rw [show st.place ρ (elemPlace p i) true = _ from place_put_append (by simp)]
  rcases hfind with stop | ⟨a,s,same,hplace,found⟩
  · simp [stop,Got.bind,Safe]
  · simp only [hplace,Got.bind]
    have hi : IdxOk s ρ i := by
      cases i with
      | var x sure =>
        obtain ⟨h1,v,h2,h3⟩ := hi0
        exact ⟨h1,v,same.var.trans h2,h3⟩
      | _ => all_goals exact hi0
    rcases found with found | ⟨_,zero⟩
    · refine (put_elem_here found.here elemTy hi notNear).map ?_
      intro bs hh
      obtain ⟨b,s'⟩ := bs
      obtain ⟨hs,k,hb0,hb,read⟩ := hh
      subst b
      obtain ⟨ht,hq⟩ := last_found_elem_way (k := k) found elemTy h.typ.D
      exact ⟨same.trans hs,by simp,hb,read,by rw [eq]; exact ht,by rw [eq]; exact hq⟩
    · simp [put_zero_elem_core (h.typ.same same) zero hi notNear,Safe]

#print axioms put_zero_elem_core
#print axioms put_elem_find_core
end Ku.Event.Revised
