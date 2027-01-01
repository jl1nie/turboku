import Ku.EventPastWrites
import Ku.EventHandMore
import Ku.EventNumCore
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2000000

theorem move_typ_tab_core {c : Cx} {g : Call} {ρ : Env} {st s : St} {o x : Nat}
    (h : TypCore c g ρ st) (tab : Tab c g ρ st)
    (mem : Mem g.S g.T st) (hx : ρ.lookup x = some o)
    (local_ : g.globs ≤ o) (write : st.write {o := o} .none = .ok s)
    (last : Lasts st s) :
    TypCore c g ρ s ∧ Tab c g ρ s := by
  have newMem := mem_write mem (a := {o := o}) (t := (g.T o).ty) (fun _ => rfl) (.none rfl) write
  have left := write_left write last
  have typed : Typed g.S g.T s := by
    refine ⟨?_,newMem.node,fun i b hb ht => (newMem.text i b hb ht).1⟩
    intro i b hb
    by_cases e : i = o
    · subst i
      obtain ⟨b0,hb0⟩ := left.back _ b hb
      obtain ⟨b1,hb1,_,he⟩ := (write_objs write).2 o b0 hb0
      rw [hb] at hb1; cases hb1
      rcases he with ⟨h,_⟩ | ⟨_,_,he⟩
      · exact (h rfl).elim
      · simp only [Val.set,Got.ok.injEq] at he
        exact .inl he.symm
    · rw [left.else_ e] at hb; exact h.typed.fits i b hb
  have typ : TypCore c g ρ s := by
    refine {h with typed := typed,full := ?_,first := ?_}
    · intro n hn
      obtain ⟨b,hb,hl,hv⟩ := h.full n hn
      exact ⟨b,by rw [left.else_ (by omega)]; exact hb,hl,hv⟩
    · obtain ⟨b,hb,hl⟩ := h.first
      obtain ⟨b',hb',_,_,_⟩ := left.objs 0 b hb
      exact ⟨b',hb',(last 0 b b' hb hb').trans hl⟩
  have tab' : Tab c g ρ s := by
    refine {tab with globs := ?_,nodes := ?_}
    · intro n v hv r hr
      obtain ⟨j,b,hi,hb,hl,hv⟩ := hv
      have hn : j ≠ o := by obtain ⟨rfl,hj⟩ := hi; omega
      rw [left.else_ hn] at hb
      exact tab.globs n v ⟨j,b,hi,hb,hl,hv⟩ r hr
    · intro v hv r hr
      obtain ⟨j,b,hi,hb,hl,hv⟩ := hv
      have hn : j ≠ o := by
        intro e
        obtain ⟨b',hb',ha⟩ := hi
        have no : (g.T j).node = true := (newMem.node j b' hb').mpr (by simpa using ha)
        rw [e,(h.vars x o hx).2] at no; cases no
      have old := left_ofNode_back (r := ⟨j,[],false,none,0,false⟩) left hi
      rw [left.else_ hn] at hb
      exact tab.nodes v ⟨j,b,old,hb,hl,hv⟩ r hr
  exact ⟨typ,tab'⟩

theorem hand_meta_cov_core {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {x : Nat} (h : AtCore c g ρ st w.f)
    (full : (w.f.vs.getD x {}).has = .full)
    (ok : Ok c (handMeta c w x).2) :
    Cov g ρ st (handMeta c w x).2.f ∧
      (handMeta c w x).1 = (if handMetaNeeded c x then
        (((handMeta c w x).2.f.vs.getD x {}).loans,
         ((handMeta c w x).2.f.vs.getD x {}).codes) else ([],[])) ∧
      (handMetaNeeded c x = true → ((handMeta c w x).2.f.vs.getD x {}).has = .full) := by
  have hr : Rooted g ρ (.var x) := by
    obtain ⟨o,b,ho,hb,hl⟩ := h.cov.there x full
    exact ⟨o,ho⟩
  have ok' : Ok c (handRead c w x) := by
    unfold handMeta at ok
    split at ok
    · exact (tri_inLoc_var (c := c) (f := (handRead c w x).f) (x := x)).mono _ ok
    · exact ok
  obtain ⟨hc,_⟩ := (tri_there_no_to (p := ⟨.var x,[]⟩) (t := handTy c x)
    (b := false) h.tab h.typ hr rfl (by simp) (by simp)).spec w h.cov ok'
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

theorem hand_said_before_core {c : Cx} {g : Call} {ρ : Env} {st : St}
    {w : W} {x : Nat} (h : AtCore c g ρ st w.f)
    (full : (w.f.vs.getD x {}).has = .full) (ok : Ok c (hand x c w).2) :
    ∃ o b, ρ.lookup x = some o ∧ st.objs[o]? = some b ∧ b.live = true ∧
      st.var ρ x = .ok b.val ∧ b.val ≠ .none ∧
      Fits g.S false g.T b.val (handTy c x) ∧
      Cov g ρ st (handMeta c w x).2.f ∧
      Said g ρ st b.val (handTy c x) (hand x c w).1.v ∧
      (hand x c w).1.v.has = .full := by
  obtain ⟨o,b,hl,hb,hlive,hr,hne,_⟩ := hand_source h.cov full
  have hf : Fits g.S false g.T b.val (handTy c x) := by
    rcases h.typ.typed.fits o b hb with e | e
    · exact (hne e).elim
    · rw [(h.typ.vars x o hl).1] at e; exact e
  obtain ⟨hc,hpair,hfull⟩ := hand_meta_cov_core h full (handMeta_ok ok)
  have hval := hc.vars x o b hl hb hlive
  have hraw : Said g ρ st b.val (handTy c x) (handRawGot c w x).v := by
    change Said g ρ st b.val (handTy c x)
      (handRawVF c x (handMeta c w x).1.1 (handMeta c w x).1.2)
    rw [hpair]
    exact hand_raw_said h.typ.D hf hval hfull hne
  obtain ⟨hsaid,hhas⟩ := said_fit h.typ.D hf hraw
  refine ⟨o,b,hl,hb,hlive,hr,hne,hf,hc,?_,?_⟩
  · rw [hand_value_eq]
    exact hsaid
  · rw [hand_value_eq,hhas]
    rfl

theorem hand_general_core {c : Cx} {g : Call} {ρ : Env} {st : St}
    {w : W} {x : Nat} {own : Bool}
    (h : AtCore c g ρ st w.f)
    (full : (w.f.vs.getD x {}).has = .full)
    (agree : own = c.D.own (handTy c x))
    (ok : Ok c (hand x c w).2)
    (rule : own = true → HandMoveRule c g ρ st w x) :
    Safe (st.hand ρ x own) fun (v,s) =>
      Cov g ρ s (hand x c w).2.f ∧
      Said g ρ s v (handTy c x) (hand x c w).1.v ∧
      (hand x c w).1.v.has = .full ∧ Fits g.S false g.T v (handTy c x) := by
  obtain ⟨o,b,hl,hb,hlive,hr,hne,hfit,hcov,hsaid,hfull⟩ := hand_said_before_core h full ok
  cases own with
  | false =>
    have ho : c.D.own (handTy c x) = false := agree.symm
    have howned := plain_no_owned hfit (by rw [h.typ.D]; exact ho)
    rw [hand_copy hr hne (by simp [howned])]
    have he : (hand x c w).2 = (handMeta c w x).2 := by rw [hand_state_eq,ho]; rfl
    exact ⟨by rw [he]; exact hcov,hsaid,hfull,hfit⟩
  | true =>
    have ho : c.D.own (handTy c x) = true := agree.symm
    have r := rule rfl
    have he : (hand x c w).2 = (moveOut x false c (handMeta c w x).2).2 := by
      rw [hand_state_eq,ho]; rfl
    obtain ⟨s,hw,hh⟩ := hand_write hl hb hlive hne (.inr rfl : b.val.owned.isEmpty = false ∨ true = true)
    have ok' : Ok c ((moveOut x false c) (handMeta c w x).2).2 := by rwa [← he]
    have hj := (tri_moveOut (c := c) (f := (handMeta c w x).2.f)
      (H := (handMeta c w x).2.held) (x := x) (over := false)).spec _ ⟨rfl,rfl⟩ ok'
    have left := write_left hw (hand_write_lasts hw (r.arena o hl))
    have hc : Cov g ρ s (hand x c w).2.f := by
      rw [he]
      exact gone_cov hcov left (r.lone o hl) h.tab hj.1 (by rw [← he]; exact r.aside o s hl hw)
    rw [hh]
    exact ⟨hc,said_after_move hsaid left (r.lone o hl) h.tab r.off,hfull,hfit⟩

theorem hand_live_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {x : Nat} {own : Bool} {d : List Nat}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (agree : own = c.D.own (handTy c x))
    (ok : Ok c (hand x c w).2)
    (move : own = true → HandMoveRule c g ρ st w x) :
    Safe (st.hand ρ x own) fun (v,s) =>
      AtCore c g ρ s (hand x c w).2.f ∧ Live S g k ρ s d ∧
      Said g ρ s v (handTy c x) (hand x c w).1.v ∧
        (hand x c w).1.v.has = .full ∧ Fits g.S false g.T v (handTy c x) ∧ v ≠ .none := by
  have full := hand_full_ok ok
  have safe := hand_general_core h full agree ok move
  obtain ⟨o,b,hl,hb,hlive,hr,hne,hfit,hcov,hsaid,hfull⟩ := hand_said_before_core h full ok
  have hm := hand_more_fact ok
  cases own with
  | false =>
    have ho : c.D.own (handTy c x) = false := agree.symm
    have howned := plain_no_owned hfit (by rw [h.typ.D]; exact ho)
    rw [hand_copy hr hne (by simp [howned])] at safe ⊢
    have e : (hand x c w).2.f.more = w.f.more := by rw [← agree] at hm; exact hm
    exact ⟨⟨safe.1,h.typ,h.tab,fun p hp => h.more p (e ▸ hp)⟩,live,safe.2.1,safe.2.2.1,safe.2.2.2,hne⟩
  | true =>
    have rule := move rfl
    obtain ⟨s,hw,hh⟩ := hand_write hl hb hlive hne (.inr rfl : b.val.owned.isEmpty = false ∨ true = true)
    rw [hh] at safe ⊢
    have last := hand_write_lasts hw (rule.arena o hl)
    have ⟨typ,tab⟩ := move_typ_tab_core h.typ h.tab live.fine.mem hl (live.toLiveBase.local_bound hl) hw last
    have fine := live.fine.write (live.fine.var_ty hl) (.none rfl) hw
    have live' := live.grown_same_env (Grown.refl _) fine (write_asked hw) (write_small hw)
      (Settled.write live.settled hw (fun _ _ _ => scalar_ready_none _)) last (live.arenas.write hw)
    have e : (hand x c w).2.f.more = none := by rw [← agree] at hm; exact hm
    exact ⟨⟨safe.1,typ,tab,More.none e⟩,live',safe.2.1,safe.2.2.1,safe.2.2.2,hne⟩

#print axioms move_typ_tab_core
#print axioms hand_meta_cov_core
#print axioms hand_said_before_core
#print axioms hand_general_core
#print axioms hand_live_core
end Ku.Event.Revised
