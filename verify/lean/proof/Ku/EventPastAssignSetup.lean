import Ku.EventPastSet
import Ku.EventArenaWrite
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1500000

/-- Dead arena rows need not disappear from the object table. It is
sufficient that the actual root overwrite has no live arena members. -/
structure BaseNoLiveSlot (c : Cx) (g : Call) (ρ : Env) (st : St) (x : Nat) : Prop where
  place : ∃ o b, ρ.lookup x = some o ∧ st.objs[o]? = some b ∧ b.live = true
  arena : ∀ o, ρ.lookup x = some o → NoLiveArenaAt st o
  apart : Apart c g ρ {loc := .var x} (turns g.S.D (handTy c x))

theorem existing_set_no_live_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env}
    {st : St} {w : W} {y : Nat} {v : Val} {G : Judge.Got} {d : List Nat}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (fit : Fits g.S false g.T v (g.S.ty k y)) (ready : ScalarReady (g.S.ty k y) v)
    (world : g.S.ty k y = handTy c y)
    (said : Said g ρ st v (handTy c y) G.v) (full : G.v.has = .full)
    (dest : BaseNoLiveSlot c g ρ st y)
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
  have noArena : NoLiveArenaAt s0 o := by
    intro i b hb ha
    rw [same.objs] at hb
    exact dest.arena o ho i b hb ha
  have tyeq : (g.T o).ty = handTy c y := (h.typ.vars y o ho).1
  have fit' : Fits g.S false g.T v (handTy c y) := world ▸ fit
  have wr : Wr c g ρ s0 {o := o} v s {loc := .var y} (handTy c y) :=
    ⟨same.mem live.fine.mem,write,whole_write_lasts_dead write noArena,by simpa [tyAt] using tyeq,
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

/-- The destination is derived from actual lookup, the fixed dead set,
and Live. H gives the absence of live arena members and the Aside
conditions; G gives Apart. No existential destination premise remains. -/
structure AssignSetup (c : Cx) (g : Call) (k : Nat) (ρ : Env) (st : St)
    (w : W) (x : Nat) (v : Val) (G : Judge.Got) (d : List Nat) : Prop where
  mine : g.mine x = true
  bound : x < w.f.vs.size
  notDead : ∀ o, ρ.lookup x = some o → x ∉ d
  arena : ∀ o, ρ.lookup x = some o → NoLiveArenaAt st o
  apart : Apart c g ρ {loc := .var x} (turns g.S.D (handTy c x))
  oldAside : ρ.lookup x = none → Aside (newVarG g k x) ρ st w.f
  newAside : ρ.lookup x = none → Aside (newVarG g k x) (newEnv ρ st x) (newSt st v) (gets x G c w).2.f
  existingAside : ∀ s, Base.set st ρ x v = .ok (s,ρ) → Aside g ρ s (gets x G c w).2.f

theorem assign_setup_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {x : Nat} {v : Val} {G : Judge.Got} {d : List Nat}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (fit : Fits g.S false g.T v (g.S.ty k x)) (ready : ScalarReady (g.S.ty k x) v)
    (world : g.S.ty k x = handTy c x)
    (said : Said g ρ st v (handTy c x) G.v) (full : G.v.has = .full)
    (rule : AssignSetup c g k ρ st w x v G d) (ok : Ok c (gets x G c w).2) :
    Safe (Base.set st ρ x v) fun (s,r) =>
      ∃ g', Grown g g' ∧ s.var r x = .ok v ∧ AtCore c g' r s (gets x G c w).2.f ∧ Live S g' k r s d := by
  cases eq : ρ.lookup x with
  | some o =>
    obtain ⟨b,hb,hl⟩ := live.alive x o rule.mine (rule.notDead o eq) eq
    have dest : BaseNoLiveSlot c g ρ st x := ⟨⟨o,b,eq,hb,hl⟩,rule.arena,rule.apart⟩
    exact (existing_set_no_live_core h live fit ready world said full dest ok rule.existingAside).map
      (fun (s,r) ⟨_,hv,ha,hl⟩ => ⟨g,Grown.refl _,hv,ha,hl⟩)
  | none =>
    obtain ⟨grow,hl,ha⟩ := fresh_set_core h live fit ready world said full eq rule.mine rule.bound ok
      (rule.oldAside eq) (rule.newAside eq)
    simp only [Base.set,eq]
    have hv : (newSt st v).var (newEnv ρ st x) x = .ok v := by
      simp [St.var,Env.obj,St.read,St.obj,bind,Got.bind,Val.get]
    exact ⟨newVarG g k x,grow,hv,ha,hl.weaken (fun _ hm => (List.mem_filter.mp hm).1)⟩

#print axioms existing_set_no_live_core
#print axioms assign_setup_core
end Ku.Event.Revised
