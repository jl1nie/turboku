import Ku.EventPastWrites
import Ku.EventPutCapturedSet
import Ku.EventGrowAt
import Ku.EventDefSetLive
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- Real existing-slot assignment, for own and captured variables alike.
With TypCore no restriction on inserted node refs is needed.
Liveness, aliasing and the arena restriction are concrete slot evidence. -/
theorem existing_set_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env}
    {st : St} {w : W} {y : Nat} {v : Val} {G : Judge.Got} {d : List Nat}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (fit : Fits g.S false g.T v (g.S.ty k y)) (ready : ScalarReady (g.S.ty k y) v)
    (world : g.S.ty k y = handTy c y)
    (said : Said g ρ st v (handTy c y) G.v) (full : G.v.has = .full)
    (dest : BaseExistingSlot c g ρ st y)
    (ok : Ok c (gets y G c w).2)
    (aside : ∀ s, Base.set st ρ y v = .ok (s,ρ) → Aside g ρ s (gets y G c w).2.f) :
    Safe (Base.set st ρ y v) fun (s,r) =>
      r = ρ ∧ s.var r y = .ok v ∧ AtCore c g r s (gets y G c w).2.f ∧ Live S g k r s d := by
  obtain ⟨o,b,ho,hb,hl⟩ := dest.place
  have read : st.read {o := o} = .ok b.val := by simp [St.read,St.obj,hb,hl,bind,Got.bind,Val.get]
  have hr : st.var ρ y = .ok b.val := by simpa [St.var,Env.obj,ho,bind,Got.bind] using read
  let s0 := st.loses b.val
  have same : Same st s0 := same_loses
  have read' : s0.read {o := o} = .ok b.val := same.read.trans read
  obtain ⟨s,write⟩ := read_write_exists read' v
  have noArena : NoArenaAt s0 o := by
    intro i b hb
    rw [same.objs] at hb
    exact dest.arena o ho i b hb
  have tyeq : (g.T o).ty = handTy c y := (h.typ.vars y o ho).1
  have fit' : Fits g.S false g.T v (handTy c y) := world ▸ fit
  have wr : Wr c g ρ s0 {o := o} v s {loc := .var y} (handTy c y) :=
    ⟨same.mem live.fine.mem,write,whole_write_lasts write noArena,by simpa [tyAt] using tyeq,
      fit',variable_way ho,same.tab h.tab,dest.apart,by intro hnode; rw [(h.typ.vars y o ho).2] at hnode; cases hnode⟩
  have he : Base.set st ρ y v = .ok (s,ρ) := by
    simp [Base.set,ho,hr,bind,Got.bind,show (st.loses b.val).write {o := o} v = .ok s from write]
  have hb' : s0.objs[o]? = some b := by rw [same.objs]; exact hb
  have hv : s.var ρ y = .ok v := by
    simp [St.var,Env.obj,ho,bind,Got.bind,write_root_read write wr.lasts ⟨b,hb',hl⟩]
  have cov := def_store_cov (same.cov h.cov) h.typ.D ho fit' (same_said same said) full wr ok (aside s he)
  have typ := root_write_typ_core wr (h.typ.same same) rfl
  have tab := var_root_tab wr (same.tab h.tab) (live.toLiveBase.local_bound ho) (h.typ.vars y o ho).2
  have hlive := (live.same same).write_core (h.same same) ((live.same same).fine.write wr.ty (fits_relax fit') write) write
    (fun z hz _ => by rw [tyeq,← world]; exact ready)
  have moreEq := gets_more_fact ok
  have more : More g ρ s (gets y G c w).2.f := by
    by_cases old : (w.f.vs.getD y {}).has = .none
    · have hnone : b.val = .none := (h.cov.vars y o b ho hb hl).empty old
      have empty : s0.read {o := o} = .ok .none := read'.trans (congrArg Got.ok hnone)
      have keep : (gets y G c w).2.f.more = w.f.more := by rw [moreEq,getsMore,ite_eq_left old]
      exact More.write_empty_root (h.more.same same) ((live.same same).fine.mem.size.symm) empty write wr.lasts (.inl keep)
    · exact More.none (by rw [moreEq,getsMore,ite_eq_right old])
  rw [he]
  exact ⟨rfl,hv,⟨cov,typ,tab,more⟩,hlive⟩

theorem new_typ_core {c : Cx} {g : Call} {ρ : Env} {st : St} {x : Nat} {v : Val}
    (ht : TypCore c g ρ st) (slot : NewSlot c g st x v) :
    TypCore c g (newEnv ρ st x) (newSt st v) := by
  refine ⟨ht.mine,ht.inner,ht.hot,ht.D,?_,?_,?_,?_,ht.globTy,ht.text,ht.globs,ht.entry⟩
  · refine ⟨?_,?_,?_⟩
    · intro o b hb
      rcases new_obj_cases hb with ⟨_,hb0⟩ | ⟨rfl,rfl⟩
      · exact ht.typed.fits o b hb0
      · by_cases h : v = .none
        · exact .inl h
        · exact .inr (slot.fit h)
    · intro o b hb
      rcases new_obj_cases hb with ⟨_,hb0⟩ | ⟨rfl,rfl⟩
      · exact ht.typed.node o b hb0
      · simp [slot.node]
    · intro o b hb hen
      rcases new_obj_cases hb with ⟨_,hb0⟩ | ⟨rfl,rfl⟩
      · exact ht.typed.text o b hb0 hen
      · rw [slot.text] at hen; cases hen
  · intro y o hy
    by_cases eq : y = x
    · subst y
      rw [new_lookup_self] at hy
      cases hy
      exact ⟨slot.ty,slot.node⟩
    · rw [new_lookup_other eq] at hy
      exact ht.vars y o hy
  · intro n hn
    obtain ⟨b,hb,hl,hv⟩ := ht.full n hn
    exact ⟨b,new_obj_forward hb,hl,hv⟩
  · obtain ⟨b,hb,hl⟩ := ht.first
    exact ⟨b,new_obj_forward hb,hl⟩
theorem push_kinds_core {c : Cx} {g : Call} {ρ : Env} {st : St}
    (h : TypCore c g ρ st) (slot : Is_) (kind : slot.text = true → slot.node = false) :
    ∀ o, (g.T.push slot o).text = true → (g.T.push slot o).node = false := by
  intro o ht
  simp only [Objs.push] at ht ⊢
  by_cases e : o = g.T.n
  · simp only [e,ite_true] at ht ⊢
    exact kind ht
  · simp only [e,ite_false] at ht ⊢
    exact h.text o ht

theorem fresh_set_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {d : List Nat} {x : Nat} {v : Val} {G : Judge.Got}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (fit : Fits g.S false g.T v (g.S.ty k x)) (ready : ScalarReady (g.S.ty k x) v)
    (world : g.S.ty k x = handTy c x)
    (said : Said g ρ st v (handTy c x) G.v) (full : G.v.has = .full)
    (fresh : ρ.lookup x = none) (mine : g.mine x = true) (hx : x < w.f.vs.size)
    (ok : Ok c (gets x G c w).2)
    (asideOld : Aside (newVarG g k x) ρ st w.f)
    (asideSet : Aside (newVarG g k x) (newEnv ρ st x) (newSt st v) (gets x G c w).2.f) :
    Grown g (newVarG g k x) ∧ Live S (newVarG g k x) k (newEnv ρ st x) (newSt st v) (d.filter (· != x)) ∧
      AtCore c (newVarG g k x) (newEnv ρ st x) (newSt st v) (gets x G c w).2.f := by
  let U := g.T.push ⟨g.S.ty k x,false,false⟩
  have le : Objs.le g.T U := Objs.le_push
  have oldCov := grown_cov le live.fine.mem h.cov (fun p a h => live.asked_bound h) asideOld
  have oldTyp := h.typ.grow (U := U) le live.fine.mem (fun x o h => (live.fine.env x o h).1)
    (fun x d r h => Nat.lt_of_lt_of_le (live.outs_before x d r h) live.base_le)
    (Nat.le_trans live.globals_le live.base_le) (push_kinds_core h.typ _ (by simp))
  have oldTab := grown_tab le live.fine.mem h.tab
  have bound' : NewBoundary (newVarG g k x) ρ st :=
    ⟨live.toLiveBase.boundary.vars,live.toLiveBase.boundary.outs,live.toLiveBase.boundary.globs⟩
  have fit' : Fits g.S false U v (handTy c x) := world ▸ fits_le le fit
  have said' := grown_said le (world ▸ fit) said
  have cov := set_fresh_cov oldCov oldTyp.D fresh hx bound' fit' said' full ok asideSet
  simp only [Base.set,fresh] at cov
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
  have typ := new_typ_core oldTyp slot
  have tab := new_tab (x := x) (v := v) oldTab bound'
  have grow : Grown g (newVarG g k x) := ⟨U,rfl,le⟩
  have moreEq := gets_more_fact ok
  have keep : (gets x G c w).2.f.more = w.f.more ∨ (gets x G c w).2.f.more = none := by
    rw [moreEq]
    by_cases old : (w.f.vs.getD x {}).has = .none
    · left; exact if_pos old
    · right; exact if_neg old
  have root : ∀ p, w.f.more = some p → p.root ≠ .var x := by
    intro p hm eq
    obtain ⟨_,hh⟩ := h.more p hm
    obtain ⟨a,l,n,room,t,v,hp,_⟩ := hh st rfl
    simp [St.place,eq,Env.obj,fresh,bind,Got.bind] at hp
  have more := h.more.new_env grow live.fine.mem.size.symm keep root (v := v)
  exact ⟨grow,live.new_env grow (fresh_set_fine_push live.fine fit fresh) mine ready,⟨cov,typ,tab,more⟩⟩

/-- Assignment under the new boundary. The existing-slot evidence
for a mine variable comes from Live and the static dead plan; no
separate VarOutDisjoint property is needed for typing. -/
theorem assign_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {x : Nat} {v : Val} {G : Judge.Got} {d : List Nat}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (fit : Fits g.S false g.T v (g.S.ty k x)) (ready : ScalarReady (g.S.ty k x) v)
    (world : g.S.ty k x = handTy c x)
    (said : Said g ρ st v (handTy c x) G.v) (full : G.v.has = .full)
    (rule : AssignDeadRule c g k ρ st w x v G d) (ok : Ok c (gets x G c w).2) :
    Safe (Base.set st ρ x v) fun (s,r) =>
      ∃ g', Grown g g' ∧ s.var r x = .ok v ∧ AtCore c g' r s (gets x G c w).2.f ∧ Live S g' k r s d := by
  rcases rule.dest with dest | ⟨fresh,hx⟩
  · exact (existing_set_core h live fit ready world said full (dest.base live rule.mine) ok rule.existingAside).map
      (fun (s,r) ⟨_,hv,ha,hl⟩ => ⟨g,Grown.refl _,hv,ha,hl⟩)
  · obtain ⟨grow,hl,ha⟩ := fresh_set_core h live fit ready world said full fresh rule.mine hx ok
      (rule.oldAside fresh) (rule.newAside fresh)
    simp only [Base.set,fresh]
    have hv : (newSt st v).var (newEnv ρ st x) x = .ok v := by
      simp [St.var,Env.obj,St.read,St.obj,bind,Got.bind,Val.get]
    exact ⟨newVarG g k x,grow,hv,ha,hl.weaken (fun _ hm => (List.mem_filter.mp hm).1)⟩

#print axioms assign_core
#print axioms new_typ_core
#print axioms push_kinds_core
#print axioms fresh_set_core
#print axioms existing_set_core
end Ku.Event.Revised
