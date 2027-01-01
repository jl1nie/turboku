import Ku.EventDefBuild
import Ku.EventLiveWrite
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem part_take_var_judge {c : Cx} {w : W} {x : Nat} {mv extra ptr : Bool}
    (agree : mv = c.D.own (handTy c x)) :
    defPartJ extra ptr (.take ⟨.var x,[]⟩ mv) c w = hand x c w := by
  unfold defPartJ part hand
  simp [isOwned,ty,ofD,bind,ReaderT.bind,StateT.bind,read,readThe,MonadReaderOf.read,ReaderT.read,pure,ReaderT.pure,StateT.pure,agree,handTy]

theorem part_take_var_copy {st : St} {ρ : Env} {x o : Nat} {v : Val}
    (ho : ρ.lookup x = some o) (hr : st.var ρ x = .ok v)
    (hne : v ≠ .none) (hown : v.owned.isEmpty = true) :
    Part.make st ρ none (.take ⟨.var x,[]⟩ false) = .ok (v,st.saw {o := o}) := by
  have he : st.read {o := o} = .ok v := by
    simpa [St.var,Env.obj,ho,bind,Got.bind] using hr
  rw [Part.make]
  simp only [St.find,St.place,Env.obj,ho,bind,Got.bind,St.at_,he]
  cases v <;> simp_all

theorem part_take_var_move {st s : St} {ρ : Env} {x o : Nat} {v : Val}
    (ho : ρ.lookup x = some o) (hr : st.var ρ x = .ok v)
    (hne : v ≠ .none) (hw : st.write {o := o} .none = .ok s) :
    Part.make st ρ none (.take ⟨.var x,[]⟩ true) = .ok (v,s) := by
  have he : st.read {o := o} = .ok v := by
    simpa [St.var,Env.obj,ho,bind,Got.bind] using hr
  rw [Part.make]
  simp only [St.find,St.place,Env.obj,ho,bind,Got.bind,St.at_,he]
  cases v <;> simp_all

theorem carried_same_take {g : Call} {ρ : Env} {st s : St} {l : List (Val × Ty × VF)}
    (h : Carried g ρ st l) (hs : Same st s) : Carried g ρ s l :=
  fun v t A hm => let ⟨hf,hv,ha⟩ := h v t A hm; ⟨hf,same_said hs hv,ha⟩

/-- A whole variable, without moving its owner. Machine Part.make records
the saw operation; E's hand proof supplies the actual Judge metadata. -/
theorem part_take_copy_live {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {x : Nat} {extra ptr : Bool} {l : List (Val × Ty × VF)} {d : List Nat}
    (h : At c g ρ st w.f) (live : Live S g k ρ st d) (carry : Carried g ρ st l)
    (full : (w.f.vs.getD x {}).has = .full) (ho : c.D.own (handTy c x) = false)
    (ok : Ok c (defPartJ extra ptr (.take ⟨.var x,[]⟩ false) c w).2) :
    Safe (Part.make st ρ none (.take ⟨.var x,[]⟩ false)) fun (v,s) =>
      At c g ρ s (defPartJ extra ptr (.take ⟨.var x,[]⟩ false) c w).2.f ∧ Live S g k ρ s d ∧
        Carried g ρ s (l ++ [(v,handTy c x,(defPartJ extra ptr (.take ⟨.var x,[]⟩ false) c w).1.v)]) := by
  rw [part_take_var_judge ho.symm] at ok ⊢
  obtain ⟨o,b,hl,hb,hlive,hr,hne,hfit,hcov,hsaid,hfull⟩ :=
    hand_said_before (⟨h.cov,h.typ,h.tab⟩ : Before c g ρ st w) full ok
  have howned := plain_no_owned hfit (by rw [h.typ.D]; exact ho)
  rw [part_take_var_copy hl hr hne (by simp [howned])]
  have he : (hand x c w).2 = (handMeta c w x).2 := by rw [hand_state_eq,ho]; rfl
  have ha : At c g ρ st (hand x c w).2.f := ⟨by rw [he]; exact hcov,h.typ,h.tab⟩
  exact ⟨ha.same same_saw,live.same same_saw,
    carried_append (carried_same_take carry same_saw) hfit (same_said same_saw hsaid) hfull⟩

/-- The prior held values are explicitly checked by E's Off condition;
for an owner move no whole-event postcondition is assumed. -/
theorem part_take_move_live {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {x : Nat} {extra ptr : Bool} {l : List (Val × Ty × VF)} {d : List Nat}
    (h : At c g ρ st w.f) (live : Live S g k ρ st d) (carry : Carried g ρ st l)
    (full : (w.f.vs.getD x {}).has = .full) (ho : c.D.own (handTy c x) = true)
    (ok : Ok c (defPartJ extra ptr (.take ⟨.var x,[]⟩ true) c w).2)
    (rule : HandMoveRule c g ρ st w x)
    (prior : ∀ v t A, (v,t,A) ∈ l → Off x A.loans) :
    Safe (Part.make st ρ none (.take ⟨.var x,[]⟩ true)) fun (v,s) =>
      At c g ρ s (defPartJ extra ptr (.take ⟨.var x,[]⟩ true) c w).2.f ∧ Live S g k ρ s d ∧
        Carried g ρ s (l ++ [(v,handTy c x,(defPartJ extra ptr (.take ⟨.var x,[]⟩ true) c w).1.v)]) := by
  rw [part_take_var_judge ho.symm] at ok ⊢
  obtain ⟨o,b,hl,hb,hlive,hr,hne,hfit,hcov,hsaid,hfull⟩ :=
    hand_said_before (⟨h.cov,h.typ,h.tab⟩ : Before c g ρ st w) full ok
  have he : (hand x c w).2 = (moveOut x false c (handMeta c w x).2).2 := by rw [hand_state_eq,ho]; rfl
  obtain ⟨s,hw,_⟩ := hand_write hl hb hlive hne (.inr rfl : b.val.owned.isEmpty = false ∨ true = true)
  have ok' : Ok c ((moveOut x false c) (handMeta c w x).2).2 := by rwa [← he]
  have hj := (tri_moveOut (c := c) (f := (handMeta c w x).2.f)
    (H := (handMeta c w x).2.held) (x := x) (over := false)).spec _ ⟨rfl,rfl⟩ ok'
  have last := hand_write_lasts hw (rule.arena o hl)
  have left := write_left hw last
  have cov : Cov g ρ s (hand x c w).2.f := by
    rw [he]
    exact gone_cov hcov left (rule.lone o hl) h.tab hj.1 (by rw [← he]; exact rule.aside o s hl hw)
  have ⟨typ,tab⟩ := move_typ_tab h.typ h.tab live.fine.mem hl (live.toLiveBase.local_bound hl) hw last
  have fine := live.fine.write (live.fine.var_ty hl) (.none rfl) hw
  have hlive' := live.grown_same_env (Grown.refl _) fine (write_asked hw) (write_small hw) (Settled.write live.settled hw (fun _ _ _ => scalar_ready_none _)) last (live.arenas.write hw)
  have carry' : Carried g ρ s l := fun v t A hm =>
    let ⟨fit,said,full⟩ := carry v t A hm
    ⟨fit,said_after_move said left (rule.lone o hl) h.tab (prior v t A hm),full⟩
  rw [part_take_var_move hl hr hne hw]
  exact ⟨⟨cov,typ,tab⟩,hlive',carried_append carry' hfit
    (said_after_move hsaid left (rule.lone o hl) h.tab rule.off) hfull⟩

#print axioms part_take_var_judge
#print axioms part_take_var_copy
#print axioms part_take_var_move
#print axioms carried_same_take
#print axioms part_take_copy_live
#print axioms part_take_move_live
end Ku.Event.Revised
