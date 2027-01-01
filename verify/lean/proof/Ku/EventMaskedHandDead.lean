import Ku.EventFillNestedEvent
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem masked_hand_live_dead {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St} {w : W}
    {x y : Nat} {own : Bool} {d : List Nat} (h : PendingAt c g ρ st w.f y) (live : Live S g k ρ st d)
    (fresh : PendingFresh g ρ st y)
    (ne : x ≠ y) (full : (w.f.vs.getD x {}).has = .full)
    (agree : own = c.D.own (handTy c x)) (ok : Ok c (hand x c w).2)
    (rule : own = true → MaskMoveRule c g ρ st w x y)
    (pendingFull : (((hand x c w).2.f).vs.getD y {}).has = .full) :
    Safe (st.hand ρ x own) fun (v,s) =>
      PendingAt c g ρ s (hand x c w).2.f y ∧ Live S g k ρ s d ∧ PendingFresh g ρ s y ∧
      Said g ρ s v (handTy c x) (hand x c w).1.v ∧ (hand x c w).1.v.has = .full ∧
      Fits g.S false g.T v (handTy c x) := by
  cases own with
  | false =>
    obtain ⟨v,he,hp,said,full,fit⟩ := masked_hand_copy_exact h ne full agree.symm ok pendingFull
    rw [he]
    exact ⟨hp,live,fresh,said,full,fit⟩
  | true =>
    have hf0 : ((mask y w.f).vs.getD x {}).has = .full := by rwa [mask_get_other ne]
    obtain ⟨o,b,ho,hb,hl,hr,hne,_⟩ := hand_source h.at_.cov hf0
    obtain ⟨s,hw,hh⟩ := hand_write ho hb hl hne (.inr rfl : b.val.owned.isEmpty = false ∨ true = true)
    have safe := masked_hand_move h live.toLiveBase fresh ne full agree.symm ok (rule rfl) pendingFull
    rw [hh] at safe ⊢
    obtain ⟨hp,base,pf,said,hfull,fit⟩ := safe
    have live' := live.write h.at_ base.fine hw (fun _ _ _ => scalar_ready_none _)
    exact ⟨hp,live',pf,said,hfull,fit⟩

#print axioms masked_hand_live_dead
end Ku.Event.Revised
