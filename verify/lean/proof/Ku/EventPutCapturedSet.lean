import Ku.EventPutWholeMore
import Ku.EventPutRootSuffix
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- A captured variable's slot must be live by the caller's G contract;
we do not assume that its address is after the callee's base.
The only non-node out requirement concerns newly inserted references. -/
theorem existing_capture_set_more {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env}
    {st : St} {w : W} {y : Nat} {v : Val} {G : Judge.Got} {d : List Nat}
    (h : AtMore c g ρ st w.f) (live : Live S g k ρ st d)
    (fit : Fits g.S false g.T v (g.S.ty k y)) (ready : ScalarReady (g.S.ty k y) v)
    (world : g.S.ty k y = handTy c y)
    (said : Said g ρ st v (handTy c y) G.v) (full : G.v.has = .full)
    (dest : BaseExistingSlot c g ρ st y)
    (outSafe : ∀ o u, ρ.lookup y = some o → st.read {o := o} = .ok u →
      WriteOutSafe c g (st.loses u) {o := o} v)
    (ok : Ok c (gets y G c w).2)
    (aside : ∀ s, Base.set st ρ y v = .ok (s,ρ) → Aside g ρ s (gets y G c w).2.f) :
    Safe (Base.set st ρ y v) fun (s,r) =>
      r = ρ ∧ s.var r y = .ok v ∧ AtMore c g r s (gets y G c w).2.f ∧ Live S g k r s d := by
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
  have tyeq : (g.T o).ty = handTy c y := (h.toAt.typ.vars y o ho).1
  have fit' : Fits g.S false g.T v (handTy c y) := world ▸ fit
  have wr : Wr c g ρ s0 {o := o} v s {loc := .var y} (handTy c y) :=
    ⟨same.mem live.fine.mem,write,whole_write_lasts write noArena,by simpa [tyAt] using tyeq,
      fit',variable_way ho,same.tab h.toAt.tab,dest.apart,by intro hnode; rw [(h.toAt.typ.vars y o ho).2] at hnode; cases hnode⟩
  have he : Base.set st ρ y v = .ok (s,ρ) := by
    simp [Base.set,ho,hr,bind,Got.bind,show (st.loses b.val).write {o := o} v = .ok s from write]
  have hb' : s0.objs[o]? = some b := by rw [same.objs]; exact hb
  have hv : s.var ρ y = .ok v := by
    simp [St.var,Env.obj,ho,bind,Got.bind,write_root_read write wr.lasts ⟨b,hb',hl⟩]
  have cov := def_store_cov (same.cov h.toAt.cov) h.toAt.typ.D ho fit' (same_said same said) full wr ok (aside s he)
  have typed := root_write_typed (same.typ h.toAt.typ).typed wr.mem (tyeq.symm ▸ fit') write
  have typ := root_write_typ wr (same.typ h.toAt.typ) typed rfl (outSafe o b.val ho read)
  have tab := var_root_tab wr (same.tab h.toAt.tab) (live.toLiveBase.local_bound ho) (h.toAt.typ.vars y o ho).2
  have hlive := (live.same same).write (h.toAt.same same) ((live.same same).fine.write wr.ty (fits_relax fit') write) write
    (fun z hz _ => by rw [tyeq,← world]; exact ready)
  have moreEq := gets_more_fact ok
  have more : More g ρ s (gets y G c w).2.f := by
    by_cases old : (w.f.vs.getD y {}).has = .none
    · have hnone : b.val = .none := (h.toAt.cov.vars y o b ho hb hl).empty old
      have empty : s0.read {o := o} = .ok .none := read'.trans (congrArg Got.ok hnone)
      have keep : (gets y G c w).2.f.more = w.f.more := by rw [moreEq,getsMore,ite_eq_left old]
      exact More.write_empty_root (h.more.same same) ((live.same same).fine.mem.size.symm) empty write wr.lasts (.inl keep)
    · exact More.none (by rw [moreEq,getsMore,ite_eq_right old])
  rw [he]
  exact ⟨rfl,hv,⟨⟨cov,typ,tab⟩,more⟩,hlive⟩

#print axioms existing_capture_set_more
end Ku.Event.Revised
