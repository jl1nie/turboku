import Ku.EventPastNew
import Ku.EventPastHand
import Ku.EventFillRootEventDead
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1500000

theorem masked_hand_meta_cov_core {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {x y : Nat} (h : PendingCore c g ρ st w.f y)
    (ok : Ok c (handMeta c w x).2) :
    Cov g ρ st (mask y (handMeta c w x).2.f) ∧
      (handMeta c w x).1 = (if handMetaNeeded c x then
        (((handMeta c w x).2.f.vs.getD x {}).loans,
         ((handMeta c w x).2.f.vs.getD x {}).codes) else ([],[])) ∧
      (handMetaNeeded c x = true → ((handMeta c w x).2.f.vs.getD x {}).has = .full) := by
  have ok' : Ok c (handRead c w x) := by
    unfold handMeta at ok
    split at ok
    · exact (tri_inLoc_var (c := c) (f := (handRead c w x).f) (x := x)).mono _ ok
    · exact ok
  have hc := (tri_masked_there (c := c) (g := g) (ρ := ρ) (st := st) (p := ⟨.var x,[]⟩) (x := y)).spec w h.at_.cov ok'
  by_cases hm : handMetaNeeded c x = true
  · have ht := (tri_inLoc_var (c := c) (f := (handRead c w x).f) (x := x))
    have okm : Ok c ((inLoc (.var x) c) (handRead c w x)).2 := by
      simpa only [handMeta,hm,ite_true] using ok
    obtain ⟨hfact,hpair,hfull⟩ := ht.spec _ rfl okm
    simp only [handMeta,hm,ite_true]
    rw [hfact,hpair]
    exact ⟨hc,rfl,fun _ => hfull⟩
  · have hm' : handMetaNeeded c x = false := by simpa using hm
    simp only [handMeta,hm',Bool.false_eq_true,ite_false]
    exact ⟨hc,trivial,fun h => h.elim⟩

theorem masked_hand_copy_core {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {x y : Nat} (h : PendingCore c g ρ st w.f y)
    (ne : x ≠ y) (full : (w.f.vs.getD x {}).has = .full)
    (ho : c.D.own (handTy c x) = false)
    (ok : Ok c (hand x c w).2)
    (pendingFull : (((hand x c w).2.f).vs.getD y {}).has = .full) :
    ∃ v, st.hand ρ x false = .ok (v,st) ∧ PendingCore c g ρ st (hand x c w).2.f y ∧
      Said g ρ st v (handTy c x) (hand x c w).1.v ∧ (hand x c w).1.v.has = .full ∧
      Fits g.S false g.T v (handTy c x) := by
  have hf0 : ((mask y w.f).vs.getD x {}).has = .full := by rwa [mask_get_other ne]
  obtain ⟨o,b,hl,hb,hlive,hr,hne,_⟩ := hand_source h.at_.cov hf0
  have hf : Fits g.S false g.T b.val (handTy c x) := by
    rcases h.at_.typ.typed.fits o b hb with e | e
    · exact (hne e).elim
    · rw [(h.at_.typ.vars x o hl).1] at e; exact e
  obtain ⟨hc,hpair,hfull⟩ := masked_hand_meta_cov_core h (handMeta_ok ok)
  have hval := hc.vars x o b hl hb hlive
  rw [mask_get_other ne] at hval
  have hraw : Said g ρ st b.val (handTy c x) (handRawGot c w x).v := by
    change Said g ρ st b.val (handTy c x)
      (handRawVF c x (handMeta c w x).1.1 (handMeta c w x).1.2)
    rw [hpair]
    exact hand_raw_said h.at_.typ.D hf hval hfull hne
  obtain ⟨hsaid,hhas⟩ := said_fit h.at_.typ.D hf hraw
  have howned := plain_no_owned hf (by rw [h.at_.typ.D]; exact ho)
  have he : (hand x c w).2 = (handMeta c w x).2 := by rw [hand_state_eq,ho]; rfl
  have hm := hand_more_fact ok
  rw [ho] at hm
  refine ⟨b.val,hand_copy hr hne (by simp [howned]),⟨⟨by rw [he]; exact hc,h.at_.typ,h.at_.tab,fun p hp => h.at_.more p (hm.symm.trans hp)⟩,h.pending,pendingFull⟩,?_,?_,hf⟩
  · rw [hand_value_eq]; exact hsaid
  · rw [hand_value_eq,hhas]; rfl

theorem masked_hand_move_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St} {w : W}
    {x y : Nat} (h : PendingCore c g ρ st w.f y) (live : Live S g k ρ st dead)
    (fresh : PendingFresh g ρ st y)
    (ne : x ≠ y) (full : (w.f.vs.getD x {}).has = .full)
    (ho : c.D.own (handTy c x) = true)
    (ok : Ok c (hand x c w).2)
    (rule : MaskMoveRule c g ρ st w x y)
    (pendingFull : (((hand x c w).2.f).vs.getD y {}).has = .full) :
    Safe (st.hand ρ x true) fun (v,s) =>
      PendingCore c g ρ s (hand x c w).2.f y ∧ Live S g k ρ s dead ∧ PendingFresh g ρ s y ∧
      Said g ρ s v (handTy c x) (hand x c w).1.v ∧ (hand x c w).1.v.has = .full ∧
      Fits g.S false g.T v (handTy c x) := by
  have hf0 : ((mask y w.f).vs.getD x {}).has = .full := by rwa [mask_get_other ne]
  obtain ⟨o,b,hl,hb,hlive,hr,hne,_⟩ := hand_source h.at_.cov hf0
  have hf : Fits g.S false g.T b.val (handTy c x) := by
    rcases h.at_.typ.typed.fits o b hb with e | e
    · exact (hne e).elim
    · rw [(h.at_.typ.vars x o hl).1] at e; exact e
  obtain ⟨hc,hpair,hfull⟩ := masked_hand_meta_cov_core h (handMeta_ok ok)
  have hval := hc.vars x o b hl hb hlive
  rw [mask_get_other ne] at hval
  have hraw : Said g ρ st b.val (handTy c x) (handRawGot c w x).v := by
    change Said g ρ st b.val (handTy c x)
      (handRawVF c x (handMeta c w x).1.1 (handMeta c w x).1.2)
    rw [hpair]
    exact hand_raw_said h.at_.typ.D hf hval hfull hne
  obtain ⟨hsaid,hhas⟩ := said_fit h.at_.typ.D hf hraw
  have said : Said g ρ st b.val (handTy c x) (hand x c w).1.v := by rw [hand_value_eq]; exact hsaid
  have full' : (hand x c w).1.v.has = .full := by rw [hand_value_eq,hhas]; rfl
  have he : (hand x c w).2 = (moveOut x false c (handMeta c w x).2).2 := by
    rw [hand_state_eq,ho]; rfl
  obtain ⟨s,hw,hh⟩ := hand_write hl hb hlive hne (.inr rfl : b.val.owned.isEmpty = false ∨ true = true)
  have ok' : Ok c ((moveOut x false c) (handMeta c w x).2).2 := by rwa [← he]
  have hj := (tri_moveOut (c := c) (f := (handMeta c w x).2.f)
    (H := (handMeta c w x).2.held) (x := x) (over := false)).spec _ ⟨rfl,rfl⟩ ok'
  have ysize : y < (handMeta c w x).2.f.vs.size := by
    obtain ⟨d,b,born,he,hb,hl,_,_⟩ := h.pending.node
    obtain ⟨z,b0,hz,hb0,hl0,_⟩ := var_ok ρ st he
    rw [← mask_size y (handMeta c w x).2.f]
    exact hc.size y z hz
  have last := hand_write_lasts hw (rule.arena o hl)
  have left := write_left hw last
  have cov : Cov g ρ s (mask y (hand x c w).2.f) := by
    rw [he]
    exact gone_cov hc left (rule.lone o hl) h.at_.tab (went_mask hj.1 ne ysize)
      (by rw [← he]; exact rule.aside o s hl hw)
  have ⟨typ,tab⟩ := move_typ_tab_core h.at_.typ h.at_.tab live.fine.mem hl (live.local_bound hl) hw last
  have fine := live.fine.write (live.fine.var_ty hl) (.none rfl) hw
  have live' := live.write_core h.at_ fine hw (fun _ _ _ => scalar_ready_none _)
  obtain ⟨d,b0,born,hv,hb0,hl0,hv0,ha0⟩ := h.pending.node
  have dne : d ≠ o := by
    intro eq
    have node := (live.fine.mem.node d b0 hb0).mpr ha0
    rw [eq,(h.at_.typ.vars x o hl).2] at node; cases node
  have hp : Pending ρ s y := ⟨⟨d,b0,born,by rw [left.var (rule.lone o hl) (Ne.symm ne)]; exact hv,
    by rw [left.else_ dne]; exact hb0,hl0,hv0,ha0⟩⟩
  obtain ⟨d',born',hv',base⟩ := fresh
  have pf : PendingFresh g ρ s y := ⟨d',born',by rw [left.var (rule.lone o hl) (Ne.symm ne)]; exact hv',base⟩
  rw [hh]
  have hm := hand_more_fact ok
  rw [ho] at hm
  exact ⟨⟨⟨cov,typ,tab,More.none hm⟩,hp,pendingFull⟩,live',pf,said_after_move said left (rule.lone o hl) h.at_.tab rule.off,full',hf⟩

theorem masked_hand_live_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St} {w : W}
    {x y : Nat} {own : Bool} (h : PendingCore c g ρ st w.f y) (live : Live S g k ρ st dead)
    (fresh : PendingFresh g ρ st y)
    (ne : x ≠ y) (full : (w.f.vs.getD x {}).has = .full)
    (agree : own = c.D.own (handTy c x))
    (ok : Ok c (hand x c w).2)
    (rule : own = true → MaskMoveRule c g ρ st w x y)
    (pendingFull : (((hand x c w).2.f).vs.getD y {}).has = .full) :
    Safe (st.hand ρ x own) fun (v,s) =>
      PendingCore c g ρ s (hand x c w).2.f y ∧ Live S g k ρ s dead ∧ PendingFresh g ρ s y ∧
      Said g ρ s v (handTy c x) (hand x c w).1.v ∧ (hand x c w).1.v.has = .full ∧
      Fits g.S false g.T v (handTy c x) := by
  cases own with
  | false =>
    obtain ⟨v,he,hp,said,full,fit⟩ := masked_hand_copy_core h ne full agree.symm ok pendingFull
    rw [he]
    exact ⟨hp,live,fresh,said,full,fit⟩
  | true => exact masked_hand_move_core h live fresh ne full agree.symm ok (rule rfl) pendingFull

#print axioms masked_hand_meta_cov_core
#print axioms masked_hand_copy_core
#print axioms masked_hand_move_core
#print axioms masked_hand_live_core
end Ku.Event.Revised
