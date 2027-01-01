import Ku.EventDefSetLive
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem mask_acted {c : Cx} {q : Loan} {es : List Nat} {f f' : Fact}
    (h : Acted c q es f f') (y : Nat) :
    Acted c q es (mask y f) (mask y f') := by
  refine {h with size := ?_,vs := ?_}
  · rw [mask_size,mask_size,h.size]
  · intro z
    by_cases e : z = y
    · subst z
      by_cases hy : y < f.vs.size
      · have hy' : y < f'.vs.size := by rwa [h.size]
        rw [mask_get_self hy,mask_get_self hy']
        refine ⟨⟨(h.vs y).1.1,(h.vs y).1.2.1,.inl rfl⟩,?_⟩
        intro he; rcases he with he | he <;> cases he
      · have hy' : ¬y < f'.vs.size := by rwa [h.size]
        have h0 : (mask y f).vs.getD y {} = {} := by simp [mask,Array.getD_eq_getD_getElem?,hy]
        have h1 : (mask y f').vs.getD y {} = {} := by simp [mask,Array.getD_eq_getD_getElem?,hy']
        rw [h0,h1]
        exact ⟨LessV.refl,by simp⟩
    · rw [mask_get_other e,mask_get_other e]
      exact h.vs z

theorem mask_got1_other {f f' : Fact} {A : VF} {x y : Nat}
    (h : Got1 x A f f') (ne : x ≠ y) :
    Got1 x A (mask y f) (mask y f') := by
  refine {h with vs := ?_}
  unfold mask
  rw [h.vs]
  apply Array.ext
  · simp
  · intro i hi hj
    simp only [Array.getElem_modify]
    by_cases hx : x < f.vs.size
    · simp only [Array.setIfInBounds,hx,dite_true,Array.size_modify] at *
      by_cases e : i = x
      · subst i; simp [Ne.symm ne]
      · simp [Ne.symm e,Array.getElem_set,Array.getElem_modify]
    · simp only [Array.setIfInBounds,hx,dite_false,Array.size_modify] at *
      simp only [Array.getElem_modify]

theorem mask_got2_other {c : Cx} {g : Call} {ρ : Env} {st : St} {v : Val} {t : Ty}
    {f f' : Fact} {x y : Nat} (h : Got2 c g ρ st x v t f f') (ne : x ≠ y) :
    Got2 c g ρ st x v t (mask y f) (mask y f') := by
  obtain ⟨mid,A,got,hfull,hsaid,hmid⟩ := h.mid
  refine ⟨mask y mid,A,mask_got1_other got ne,hfull,hsaid,?_⟩
  rcases hmid with ⟨e,rfl⟩ | ⟨ha,hf⟩
  · exact .inl ⟨by rwa [mask_get_other ne],rfl⟩
  · exact .inr ⟨mask_acted ha y,hf⟩

theorem fresh_set_other_live {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {x y : Nat} {v : Val} {G : Judge.Got}
    (h : PendingAt c g ρ st w.f y) (live : LiveBase S g k ρ st) (waiting : PendingFresh g ρ st y)
    (fit : Fits g.S false g.T v (g.S.ty k x)) (ready : ScalarReady (g.S.ty k x) v) (world : g.S.ty k x = handTy c x)
    (said : Said g ρ st v (handTy c x) G.v) (full : G.v.has = .full)
    (fresh : ρ.lookup x = none) (mine : g.mine x = true) (hx : x < w.f.vs.size) (ne : x ≠ y)
    (ok : Ok c (gets x G c w).2)
    (pendingFull : ((gets x G c w).2.f.vs.getD y {}).has = .full)
    (asideOld : Aside (newVarG g k x) ρ st (mask y w.f))
    (asideSet : Aside (newVarG g k x) (newEnv ρ st x) (newSt st v) (mask y (gets x G c w).2.f)) :
    Grown g (newVarG g k x) ∧ LiveBase S (newVarG g k x) k (newEnv ρ st x) (newSt st v) ∧
      PendingAt c (newVarG g k x) (newEnv ρ st x) (newSt st v) (gets x G c w).2.f y ∧
      PendingFresh (newVarG g k x) (newEnv ρ st x) (newSt st v) y := by
  let U := g.T.push ⟨g.S.ty k x,false,false⟩
  have le : Objs.le g.T U := Objs.le_push
  have old := grown_at le live.fine.mem h.at_ live.boundary (fun p a h => live.asked_bound h)
    (push_kinds h.at_.typ _ (by simp)) asideOld
  have bound' : NewBoundary (newVarG g k x) ρ st :=
    ⟨live.boundary.vars,live.boundary.outs,live.boundary.globs⟩
  have fit' : Fits g.S false U v (handTy c x) := world ▸ fits_le le fit
  have said' := grown_said le (world ▸ fit) said
  have got := (tri_gets_f (g := newVarG g k x) old.typ.D fit' said' full (f := w.f) (y := x)).spec w rfl ok
  have hx' : x < (mask y w.f).vs.size := by rwa [mask_size]
  have cov := fresh_gets_cov old.cov fresh hx' bound' (mask_got2_other got ne) asideSet
  have kind : U st.objs.length = ⟨g.S.ty k x,false,false⟩ := by
    rw [live.fine.mem.size]; simp [U,Objs.push]
  have slot : NewSlot c (newVarG g k x) st x v := by
    refine ⟨?_,?_,?_,?_⟩
    · change (U st.objs.length).ty = handTy c x; rw [kind,world]
    · change (U st.objs.length).node = false; rw [kind]
    · change (U st.objs.length).text = false; rw [kind]
    · intro _
      change Fits g.S false U v (U st.objs.length).ty
      rw [kind]; exact fits_le le fit
  have typ := new_typ old.typ bound' slot
  have tab := new_tab (x := x) (v := v) old.tab bound'
  obtain ⟨o,b,born,he,hb,hl,hv,ha⟩ := h.pending.node
  have hp : Pending (newEnv ρ st x) (newSt st v) y :=
    ⟨⟨o,b,born,new_var_forward fresh he,new_obj_forward hb,hl,hv,ha⟩⟩
  obtain ⟨o',born',he',base⟩ := waiting
  have wait' : PendingFresh (newVarG g k x) (newEnv ρ st x) (newSt st v) y :=
    ⟨o',born',new_var_forward fresh he',base⟩
  have grow : Grown g (newVarG g k x) := ⟨U,rfl,le⟩
  exact ⟨grow,live.grown_new_env grow (fresh_set_fine_push live.fine fit fresh) mine ready,
    ⟨⟨cov,typ,tab⟩,hp,pendingFull⟩,wait'⟩

theorem existing_set_other_live {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {x y : Nat} {v : Val} {G : Judge.Got}
    (h : PendingAt c g ρ st w.f y) (live : LiveBase S g k ρ st) (waiting : PendingFresh g ρ st y)
    (fit : Fits g.S false g.T v (g.S.ty k x)) (ready : ScalarReady (g.S.ty k x) v)
    (world : g.S.ty k x = handTy c x)
    (said : Said g ρ st v (handTy c x) G.v) (full : G.v.has = .full)
    (dest : BaseExistingSlot c g ρ st x) (mine : g.mine x = true) (ne : x ≠ y)
    (ok : Ok c (gets x G c w).2) (pendingFull : ((gets x G c w).2.f.vs.getD y {}).has = .full)
    (aside : ∀ s, Base.set st ρ x v = .ok (s,ρ) → Aside g ρ s (mask y (gets x G c w).2.f)) :
    Safe (Base.set st ρ x v) fun (s,r) =>
      r = ρ ∧ s.var r x = .ok v ∧ LiveBase S g k r s ∧ PendingAt c g r s (gets x G c w).2.f y ∧ PendingFresh g r s y := by
  obtain ⟨o,b,hl,hb,hbl⟩ := dest.place
  have hr : st.var ρ x = .ok b.val := by
    simp [St.var,Env.obj,hl,St.read,St.obj,hb,hbl,bind,Got.bind,Val.get]
  have hr0 : st.read {o := o} = .ok b.val := by
    simp [St.read,St.obj,hb,hbl,bind,Got.bind,Val.get]
  let s0 := st.loses b.val
  have same : Same st s0 := same_loses
  have hr' : s0.read {o := o} = .ok b.val := by rw [same.read]; exact hr0
  obtain ⟨s,hs⟩ := read_write_exists hr' v
  have hn : NoArenaAt s0 o := by intro i b' hb'; rw [same.objs] at hb'; exact dest.arena o hl i b' hb'
  have wr : Wr c g ρ s0 {o := o} v s {loc := .var x} (handTy c x) :=
    ⟨same.mem live.fine.mem,hs,whole_write_lasts hs hn,
     by simpa [tyAt,handTy] using (h.at_.typ.vars x o hl).1,
     world ▸ fit,variable_way hl,same.tab h.at_.tab,dest.apart,
     by intro hn; rw [(h.at_.typ.vars x o hl).2] at hn; cases hn⟩
  have he : Base.set st ρ x v = .ok (s,ρ) := by
    simp [Base.set,hl,hr,bind,Got.bind,show (st.loses b.val).write {o := o} v = .ok s from hs]
  have hread := write_root_read hs wr.lasts ⟨b,by rw [same.objs]; exact hb,hbl⟩
  have hvar : s.var ρ x = .ok v := by simp [St.var,Env.obj,hl,bind,Got.bind,hread]
  have fit' : Fits g.S false g.T v (handTy c x) := world ▸ fit
  have got := (tri_gets_f h.at_.typ.D fit' (same_said same said) full (f := w.f) (y := x)).spec w rfl ok
  have cov := gets_cov h.at_.typ.D (same.cov h.at_.cov) hl rfl wr (mask_got2_other got ne) (aside s he)
  have typ := var_root_typ (same.typ h.at_.typ) wr (live.local_bound hl) (live.var_disjoint hl mine)
  have tab := var_root_tab wr (same.tab h.at_.tab) (live.local_bound hl) (h.at_.typ.vars x o hl).2
  obtain ⟨U,le,keep⟩ := set_keeps live.fine (fits_relax fit) he
  have size : U.n = g.T.n := by
    rw [← keep.mem.size,(write_objs wr.ok).1,same.objs,live.fine.mem.size]
  have ul : Objs.le U g.T := ⟨Nat.le_of_eq size,fun o ho => (le.2 o (by rwa [← size])).symm⟩
  have live' := live.grown_same_env (Grown.refl _) (fine_le_same_size keep ul size) (set_asked_same he) (set_small he) (Settled.set_existing live.settled hl he (by rw [(live.fine.env x o hl).2.1]; exact ready)) (live.arenas.set hl he)
  obtain ⟨d,b0,born,handle,hb0,hl0,hv0,ha0⟩ := h.pending.node
  obtain ⟨d0,bb,hd,hbb,hbl,hv⟩ := var_ok ρ st handle
  have hdne : d0 ≠ o := by
    intro eq
    have eq' := wr.isVar (eq ▸ hd)
    cases eq'
    exact ne rfl
  have hbb0 : s0.objs[d0]? = some bb := by rw [same.objs]; exact hbb
  obtain ⟨bb',hbb',_,eq⟩ := (write_objs wr.ok).2 d0 bb hbb0
  have hval : bb'.val = bb.val := (eq.resolve_right (fun h => hdne h.1)).2
  have hdLive := wr.lasts d0 bb bb' hbb0 hbb'
  have handle' : s.var ρ y = .ok (.ref d [] true none born true) := by
    simp [St.var,Env.obj,hd,St.read,St.obj,hbb',hdLive.trans hbl,hval,← hv,bind,Got.bind,Val.get]
  have dne : d ≠ o := by
    intro eq
    have hn := (live.fine.mem.node d b0 hb0).mpr ha0
    rw [eq,(h.at_.typ.vars x o hl).2] at hn; cases hn
  have hb0' : s0.objs[d]? = some b0 := by rwa [same.objs]
  obtain ⟨b1,hb1,har,eq⟩ := (write_objs wr.ok).2 d b0 hb0'
  have liveb := wr.lasts d b0 b1 hb0' hb1
  have hv1 := (eq.resolve_right (fun h => dne h.1)).2
  have hp : Pending ρ s y := ⟨⟨d,b1,born,handle',hb1,liveb.trans hl0,hv1.trans hv0,by rwa [har]⟩⟩
  obtain ⟨p,pborn,he',base⟩ := waiting
  rw [handle] at he'; cases he'
  have pf : PendingFresh g ρ s y := ⟨d,born,handle',base⟩
  rw [he]
  exact ⟨rfl,hvar,live',⟨⟨cov,typ,tab⟩,hp,pendingFull⟩,pf⟩

structure AssignOtherRule (c : Cx) (g : Call) (k : Nat) (ρ : Env) (st : St)
    (w : W) (x y : Nat) (v : Val) (G : Judge.Got) : Prop where
  mine : g.mine x = true
  dest : BaseExistingSlot c g ρ st x ∨ ρ.lookup x = none ∧ x < w.f.vs.size
  oldAside : ρ.lookup x = none → Aside (newVarG g k x) ρ st (mask y w.f)
  newAside : ρ.lookup x = none → Aside (newVarG g k x) (newEnv ρ st x) (newSt st v) (mask y (gets x G c w).2.f)
  existingAside : ∀ s, Base.set st ρ x v = .ok (s,ρ) → Aside g ρ s (mask y (gets x G c w).2.f)

theorem assign_other_live {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {x y : Nat} {v : Val} {G : Judge.Got}
    (h : PendingAt c g ρ st w.f y) (live : LiveBase S g k ρ st) (waiting : PendingFresh g ρ st y)
    (fit : Fits g.S false g.T v (g.S.ty k x)) (ready : ScalarReady (g.S.ty k x) v) (world : g.S.ty k x = handTy c x)
    (said : Said g ρ st v (handTy c x) G.v) (full : G.v.has = .full)
    (rule : AssignOtherRule c g k ρ st w x y v G) (ne : x ≠ y)
    (ok : Ok c (gets x G c w).2) (pendingFull : ((gets x G c w).2.f.vs.getD y {}).has = .full) :
    Safe (Base.set st ρ x v) fun (s,r) =>
      ∃ g', Grown g g' ∧ s.var r x = .ok v ∧
        PendingAt c g' r s (gets x G c w).2.f y ∧ LiveBase S g' k r s ∧ PendingFresh g' r s y := by
  rcases rule.dest with dest | ⟨fresh,hx⟩
  · exact (existing_set_other_live h live waiting fit ready world said full dest rule.mine ne ok pendingFull rule.existingAside).map
      (fun (s,r) ⟨_,hv,hl,ha,hf⟩ => ⟨g,Grown.refl _,hv,ha,hl,hf⟩)
  · obtain ⟨grow,hl,ha,hf⟩ := fresh_set_other_live h live waiting fit ready world said full fresh rule.mine hx ne ok pendingFull
      (rule.oldAside fresh) (rule.newAside fresh)
    simp only [Base.set,fresh]
    have hv : (newSt st v).var (newEnv ρ st x) x = .ok v := by
      simp [St.var,Env.obj,St.read,St.obj,bind,Got.bind,Val.get]
    exact ⟨newVarG g k x,grow,hv,ha,hl,hf⟩

#print axioms mask_acted
#print axioms mask_got1_other
#print axioms mask_got2_other
#print axioms fresh_set_other_live
#print axioms existing_set_other_live
#print axioms assign_other_live
end Ku.Event.Revised
