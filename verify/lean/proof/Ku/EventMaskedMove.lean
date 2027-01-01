import Ku.EventMaskedHand
import Ku.EventLiveState
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem went_mask {f f' : Fact} {x y : Nat} (h : Went x f f') (ne : x ≠ y)
    (hy : y < f.vs.size) : Went x (mask y f) (mask y f') := by
  have hy' : y < f'.vs.size := by rwa [h.size]
  refine {h with size := ?_,vs := ?_,it := ?_}
  · rw [mask_size,mask_size,h.size]
  · intro z hz
    by_cases e : z = y
    · subst z
      rw [mask_get_self hy,mask_get_self hy']
      refine ⟨⟨(h.vs y hz).1.1,(h.vs y hz).1.2.1,.inl rfl⟩,?_⟩
      intro e; rcases e with e | e <;> cases e
    · rw [mask_get_other e,mask_get_other e]; exact h.vs z hz
  · rw [mask_get_other ne]; exact h.it

theorem left_ofNode_back {st s : St} {o : Nat} {r : Ref} (left : Left o st s)
    (h : OfNode s r) : OfNode st r := by
  obtain ⟨b,hb,ha⟩ := h
  obtain ⟨b0,hb0⟩ := left.back _ b hb
  obtain ⟨b1,hb1,har,_,_⟩ := left.objs _ b0 hb0
  rw [hb] at hb1; cases hb1
  exact ⟨b0,hb0,by rwa [har] at ha⟩

theorem move_typ_tab {c : Cx} {g : Call} {ρ : Env} {st s : St} {o x : Nat}
    (h : Typ c g ρ st) (tab : Tab c g ρ st)
    (mem : Mem g.S g.T st) (hx : ρ.lookup x = some o)
    (local_ : g.globs ≤ o) (write : st.write {o := o} .none = .ok s)
    (last : Lasts st s) :
    Typ c g ρ s ∧ Tab c g ρ s := by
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
  have typ : Typ c g ρ s := by
    refine {h with typed := typed,full := ?_,first := ?_,outs := ?_}
    · intro n hn
      obtain ⟨b,hb,hl,hv⟩ := h.full n hn
      exact ⟨b,by rw [left.else_ (by omega)]; exact hb,hl,hv⟩
    · obtain ⟨b,hb,hl⟩ := h.first
      obtain ⟨b',hb',_,_,_⟩ := left.objs 0 b hb
      exact ⟨b',hb',(last 0 b b' hb hb').trans hl⟩
    · intro x d v hv ht r hr hn
      have old : Lies' g ρ st (.out x d) v := by
        rcases hv with ⟨k,b,hk,hb,hl,hv⟩ | ⟨x',d',n,e,hf,hg⟩
        · by_cases e : k.o = o
          · obtain ⟨b0,hb0⟩ := left.back _ b hb
            obtain ⟨b1,hb1,_,_,he⟩ := left.objs _ b0 hb0
            rw [hb] at hb1; cases hb1
            rw [he e hl] at hv
            cases hw : k.way with
            | nil => rw [hw] at hv; cases hv; cases hr
            | cons a l => rw [hw] at hv; cases a <;> simp [Val.get,Val.sel,Got.bind] at hv
          · exact .inl ⟨k,b,hk,by rwa [left.else_ e] at hb,hl,hv⟩
        · obtain ⟨j,b,hi,hb,hl,hv⟩ := hg
          have hn : j ≠ o := by obtain ⟨rfl,hj⟩ := hi; omega
          exact .inr ⟨x',d',n,e,hf,⟨j,b,hi,by rwa [left.else_ hn] at hb,hl,hv⟩⟩
      exact h.outs x d v old ht r hr (left_ofNode_back left hn)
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

structure MaskMoveRule (c : Cx) (g : Call) (ρ : Env) (st : St) (w : W) (x y : Nat) : Prop where
  lone : ∀ o, ρ.lookup x = some o → Lone g ρ x o
  arena : ∀ o, ρ.lookup x = some o → NoArenaAt st o
  off : Off x (hand x c w).1.v.loans
  aside : ∀ o s, ρ.lookup x = some o → st.write {o := o} .none = .ok s →
    Aside g ρ s (mask y (hand x c w).2.f)

theorem masked_hand_move {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St} {w : W}
    {x y : Nat} (h : PendingAt c g ρ st w.f y) (live : LiveBase S g k ρ st)
    (fresh : PendingFresh g ρ st y)
    (ne : x ≠ y) (full : (w.f.vs.getD x {}).has = .full)
    (ho : c.D.own (handTy c x) = true)
    (ok : Ok c (hand x c w).2)
    (rule : MaskMoveRule c g ρ st w x y)
    (pendingFull : (((hand x c w).2.f).vs.getD y {}).has = .full) :
    Safe (st.hand ρ x true) fun (v,s) =>
      PendingAt c g ρ s (hand x c w).2.f y ∧ LiveBase S g k ρ s ∧ PendingFresh g ρ s y ∧
      Said g ρ s v (handTy c x) (hand x c w).1.v ∧ (hand x c w).1.v.has = .full ∧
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
  have ⟨typ,tab⟩ := move_typ_tab h.at_.typ h.at_.tab live.fine.mem hl (live.local_bound hl) hw last
  have fine := live.fine.write (live.fine.var_ty hl) (.none rfl) hw
  have live' := live.grown_same_env (Grown.refl _) fine (write_asked hw) (write_small hw) (Settled.write live.settled hw (fun _ _ _ => scalar_ready_none _)) (live.arenas.write hw)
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
  exact ⟨⟨⟨cov,typ,tab⟩,hp,pendingFull⟩,live',pf,said_after_move said left (rule.lone o hl) h.at_.tab rule.off,full',hf⟩

theorem masked_hand_live {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St} {w : W}
    {x y : Nat} {own : Bool} (h : PendingAt c g ρ st w.f y) (live : LiveBase S g k ρ st)
    (fresh : PendingFresh g ρ st y)
    (ne : x ≠ y) (full : (w.f.vs.getD x {}).has = .full)
    (agree : own = c.D.own (handTy c x))
    (ok : Ok c (hand x c w).2)
    (rule : own = true → MaskMoveRule c g ρ st w x y)
    (pendingFull : (((hand x c w).2.f).vs.getD y {}).has = .full) :
    Safe (st.hand ρ x own) fun (v,s) =>
      PendingAt c g ρ s (hand x c w).2.f y ∧ LiveBase S g k ρ s ∧ PendingFresh g ρ s y ∧
      Said g ρ s v (handTy c x) (hand x c w).1.v ∧ (hand x c w).1.v.has = .full ∧
      Fits g.S false g.T v (handTy c x) := by
  cases own with
  | false =>
    obtain ⟨v,he,hp,said,full,fit⟩ := masked_hand_copy_exact h ne full agree.symm ok pendingFull
    rw [he]
    exact ⟨hp,live,fresh,said,full,fit⟩
  | true => exact masked_hand_move h live fresh ne full agree.symm ok (rule rfl) pendingFull

#print axioms went_mask
#print axioms move_typ_tab
#print axioms masked_hand_move
#print axioms masked_hand_live
end Ku.Event.Revised
