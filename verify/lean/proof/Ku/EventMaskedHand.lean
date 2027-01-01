import Ku.EventNewComplete
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem less_mask {f f' : Fact} (h : Less f f') (x : Nat) : Less (mask x f) (mask x f') := by
  refine {h with size := ?_,vs := ?_}
  · rw [mask_size,mask_size,h.size]
  · intro y
    by_cases he : y = x
    · subst y
      by_cases hx : x < f.vs.size
      · have hx' : x < f'.vs.size := by rwa [h.size]
        rw [mask_get_self hx,mask_get_self hx']
        exact ⟨(h.vs x).1,(h.vs x).2.1,.inl rfl⟩
      · have hx' : ¬x < f'.vs.size := by rwa [h.size]
        have h0 : (mask x f).vs.getD x {} = {} := by simp [mask,Array.getD_eq_getD_getElem?,hx]
        have h1 : (mask x f').vs.getD x {} = {} := by simp [mask,Array.getD_eq_getD_getElem?,hx']
        rw [h0,h1]; exact LessV.refl
    · rw [mask_get_other he,mask_get_other he]; exact h.vs y

theorem tri_masked_there {c : Cx} {g : Call} {ρ : Env} {st : St} {p : Place} {x : Nat} :
    Tri c (fun w => Cov g ρ st (mask x w.f)) (there p) fun _ w => Cov g ρ st (mask x w.f) := by
  let F : Fact → Prop := fun f => Cov g ρ st (mask x f)
  have hF : ∀ f f', Less f f' → F f → F f' := fun _ _ h hc => (less_mask h x).cov hc
  have rest : ∀ r : Found, Tri c (fun w => F w.f)
      ((r.at_.forM fun a => do usableAt a.loc; act a .read r.by_) >>= fun _ => pure r)
      fun _ w => F w.f := fun r => by_seq (reads_f hF) fun _ => tri_pure fun _ h => h
  unfold there
  refine tri_fix (P0 := fun _ => False) (Q0 := fun _ _ => False)
    (tri_bind (Q := fun _ _ => False) (find_f (f := default)).no fun r => (rest r).no)
    (F := F) fun f hc => ?_
  refine tri_bind (find_f (f := f)) fun r => (rest r).pre ?_
  intro w hw
  rw [hw]; exact hc

theorem masked_hand_plain_exact {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {x y : Nat} (h : PendingAt c g ρ st w.f y)
    (ne : x ≠ y) (full : (w.f.vs.getD x {}).has = .full)
    (ho : c.D.own (handTy c x) = false) (hv : views c.D (handTy c x) = false)
    (hs : shares c.D (handTy c x) = false) (hf : fns c.D (handTy c x) = false)
    (ok : Ok c (hand x c w).2)
    (pendingFull : (((hand x c w).2.f).vs.getD y {}).has = .full) :
    ∃ v, st.hand ρ x false = .ok (v,st) ∧ PendingAt c g ρ st (hand x c w).2.f y ∧
      Said g ρ st v (handTy c x) (hand x c w).1.v ∧ (hand x c w).1.v.has = .full ∧
      Fits g.S false g.T v (handTy c x) := by
  have hf0 : ((mask y w.f).vs.getD x {}).has = .full := by rwa [mask_get_other ne]
  obtain ⟨o,b,hl,hb,hlive,hr,hne,_⟩ := hand_source h.at_.cov hf0
  have fit : Fits g.S false g.T b.val (handTy c x) := by
    rcases h.at_.typ.typed.fits o b hb with he | fit
    · exact (hne he).elim
    · rwa [(h.at_.typ.vars x o hl).1] at fit
  have ho' := plain_no_owned fit (by rw [h.at_.typ.D]; exact ho)
  have hrefs := plain_no_refs fit (by rw [h.at_.typ.D]; exact hv) (by rw [h.at_.typ.D]; exact hs)
  have hcodes := plain_no_codes fit (by rw [h.at_.typ.D]; exact hf)
  obtain ⟨eq,hfull,_,_⟩ := hand_plain_judge c w x ho hv hs hf
  have ok' : Ok c (there ⟨.var x,[]⟩ false c w).2 := by rwa [← eq]
  have cov := (tri_masked_there (c := c) (g := g) (ρ := ρ) (st := st) (p := ⟨.var x,[]⟩) (x := y)).spec w h.at_.cov ok'
  rw [← eq] at cov
  refine ⟨b.val,hand_copy hr hne (by simp [ho']),⟨⟨cov,h.at_.typ,h.at_.tab⟩,h.pending,pendingFull⟩,
    ⟨⟨?_,fun _ => hne,?_,?_,?_⟩,?_⟩,hfull,fit⟩
  · rw [hfull]; intro e; cases e
  · simp [hrefs]
  · simp [hcodes]
  · simp [hrefs]
  · simp [hrefs]

theorem masked_hand_meta_cov {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {x y : Nat} (h : PendingAt c g ρ st w.f y)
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

theorem masked_hand_copy_exact {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {x y : Nat} (h : PendingAt c g ρ st w.f y)
    (ne : x ≠ y) (full : (w.f.vs.getD x {}).has = .full)
    (ho : c.D.own (handTy c x) = false)
    (ok : Ok c (hand x c w).2)
    (pendingFull : (((hand x c w).2.f).vs.getD y {}).has = .full) :
    ∃ v, st.hand ρ x false = .ok (v,st) ∧ PendingAt c g ρ st (hand x c w).2.f y ∧
      Said g ρ st v (handTy c x) (hand x c w).1.v ∧ (hand x c w).1.v.has = .full ∧
      Fits g.S false g.T v (handTy c x) := by
  have hf0 : ((mask y w.f).vs.getD x {}).has = .full := by rwa [mask_get_other ne]
  obtain ⟨o,b,hl,hb,hlive,hr,hne,_⟩ := hand_source h.at_.cov hf0
  have hf : Fits g.S false g.T b.val (handTy c x) := by
    rcases h.at_.typ.typed.fits o b hb with e | e
    · exact (hne e).elim
    · rw [(h.at_.typ.vars x o hl).1] at e; exact e
  obtain ⟨hc,hpair,hfull⟩ := masked_hand_meta_cov h (handMeta_ok ok)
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
  refine ⟨b.val,hand_copy hr hne (by simp [howned]),⟨⟨by rw [he]; exact hc,h.at_.typ,h.at_.tab⟩,h.pending,pendingFull⟩,?_,?_,hf⟩
  · rw [hand_value_eq]; exact hsaid
  · rw [hand_value_eq,hhas]; rfl

#print axioms less_mask
#print axioms tri_masked_there
#print axioms masked_hand_plain_exact
#print axioms masked_hand_copy_exact
end Ku.Event.Revised
