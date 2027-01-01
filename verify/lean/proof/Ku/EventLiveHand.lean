import Ku.EventDefTakeFull
import Ku.EventLiveWrite
import Ku.EventMaskedMove
import Ku.EventSmall
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- General actual Base.hand: type/table preservation and Live follow
from the already proved E hand and C hand_keeps, not from a poststate
premise. No prior carried value is assumed to survive a move. -/
theorem hand_live {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {x : Nat} {own : Bool} {d : List Nat}
    (h : At c g ρ st w.f) (live : Live S g k ρ st d)
    (agree : own = c.D.own (handTy c x))
    (ok : Ok c (hand x c w).2)
    (move : own = true → HandMoveRule c g ρ st w x) :
    Safe (st.hand ρ x own) fun (v,s) =>
      At c g ρ s (hand x c w).2.f ∧ Live S g k ρ s d ∧
      Said g ρ s v (handTy c x) (hand x c w).1.v ∧
        (hand x c w).1.v.has = .full ∧ Fits g.S false g.T v (handTy c x) ∧ v ≠ .none := by
  have full := hand_full_ok ok
  let before : Before c g ρ st w := ⟨h.cov,h.typ,h.tab⟩
  have safe := hand_general before full agree ok move
  obtain ⟨o,b,hl,hb,hlive,hr,hne,hfit,hcov,hsaid,hfull⟩ := hand_said_before before full ok
  cases own with
  | false =>
    have ho : c.D.own (handTy c x) = false := agree.symm
    have howned := plain_no_owned hfit (by rw [h.typ.D]; exact ho)
    rw [hand_copy hr hne (by simp [howned])] at safe ⊢
    exact ⟨⟨safe.1,h.typ,h.tab⟩,live,safe.2.1,safe.2.2.1,safe.2.2.2,hne⟩
  | true =>
    have rule := move rfl
    obtain ⟨s,hw,hh⟩ := hand_write hl hb hlive hne (.inr rfl : b.val.owned.isEmpty = false ∨ true = true)
    rw [hh] at safe ⊢
    have last := hand_write_lasts hw (rule.arena o hl)
    have ⟨typ,tab⟩ := move_typ_tab h.typ h.tab live.fine.mem hl (live.toLiveBase.local_bound hl) hw last
    have fine := live.fine.write (live.fine.var_ty hl) (.none rfl) hw
    have live' := live.grown_same_env (Grown.refl _) fine (write_asked hw) (write_small hw)
      (Settled.write live.settled hw (fun _ _ _ => scalar_ready_none _)) last (live.arenas.write hw)
    exact ⟨⟨safe.1,typ,tab⟩,live',safe.2.1,safe.2.2.1,safe.2.2.2,hne⟩

end Ku.Event.Revised
