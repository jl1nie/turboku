import Ku.EventDef
import Ku.EventFillStep
import Ku.EventLiveAssign
import Ku.FSmall

/-! # Not used yet by `f_scoped_right`: what G, H and I need to give it what it asks for -/

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem existing_set_at_live {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {x : Nat} {v : Val} {G : Judge.Got}
    (h : At c g ρ st w.f) (live : LiveBase S g k ρ st)
    (fit : Fits g.S false g.T v (g.S.ty k x)) (ready : ScalarReady (g.S.ty k x) v)
    (world : g.S.ty k x = handTy c x)
    (said : Said g ρ st v (handTy c x) G.v) (full : G.v.has = .full)
    (dest : BaseExistingSlot c g ρ st x) (mine : g.mine x = true)
    (ok : Ok c (gets x G c w).2)
    (aside : ∀ s, Base.set st ρ x v = .ok (s,ρ) → Aside g ρ s (gets x G c w).2.f) :
    Safe (Base.set st ρ x v) fun (s,r) =>
      r = ρ ∧ s.var r x = .ok v ∧ LiveBase S g k r s ∧ At c g r s (gets x G c w).2.f := by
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
     by simpa [tyAt,handTy] using (h.typ.vars x o hl).1,
     world ▸ fit,variable_way hl,same.tab h.tab,dest.apart,
     by intro hn; rw [(h.typ.vars x o hl).2] at hn; cases hn⟩
  have he : Base.set st ρ x v = .ok (s,ρ) := by
    simp [Base.set,hl,hr,bind,Got.bind,show (st.loses b.val).write {o := o} v = .ok s from hs]
  have hread := write_root_read hs wr.lasts ⟨b,by rw [same.objs]; exact hb,hbl⟩
  have hvar : s.var ρ x = .ok v := by simp [St.var,Env.obj,hl,bind,Got.bind,hread]
  have fit' : Fits g.S false g.T v (handTy c x) := world ▸ fit
  have cov := def_store_cov (same.cov h.cov) h.typ.D hl fit'
    (same_said same said) full wr ok (aside s he)
  have typ := var_root_typ (same.typ h.typ) wr (live.local_bound hl) (live.var_disjoint hl mine)
  have tab := var_root_tab wr (same.tab h.tab) (live.local_bound hl) (h.typ.vars x o hl).2
  obtain ⟨U,le,keep⟩ := set_keeps live.fine (fits_relax fit) he
  have size : U.n = g.T.n := by
    rw [← keep.mem.size,(write_objs wr.ok).1,same.objs,live.fine.mem.size]
  have ul : Objs.le U g.T := ⟨Nat.le_of_eq size,fun o ho => (le.2 o (by rwa [← size])).symm⟩
  have live' := live.grown_same_env (Grown.refl _) (fine_le_same_size keep ul size) (set_asked_same he) (set_small he) (Settled.set_existing live.settled hl he (by rw [(live.fine.env x o hl).2.1]; exact ready)) (live.arenas.set hl he)
  rw [he]
  exact ⟨rfl,hvar,live',⟨cov,typ,tab⟩⟩

/-- The existing set case needs no live-object premise. The actual machine
write is used to transport Live even when it resets an arena. -/
theorem existing_set_at_dead {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {x : Nat} {v : Val} {G : Judge.Got} {d : List Nat}
    (h : At c g ρ st w.f) (live : Live S g k ρ st d)
    (fit : Fits g.S false g.T v (g.S.ty k x)) (ready : ScalarReady (g.S.ty k x) v) (world : g.S.ty k x = handTy c x)
    (said : Said g ρ st v (handTy c x) G.v) (full : G.v.has = .full)
    (dest : ExistingSlot c g ρ st x d) (mine : g.mine x = true)
    (ok : Ok c (gets x G c w).2)
    (aside : ∀ s, Base.set st ρ x v = .ok (s,ρ) → Aside g ρ s (gets x G c w).2.f) :
    Safe (Base.set st ρ x v) fun (s,r) =>
      r = ρ ∧ s.var r x = .ok v ∧ Live S g k r s d ∧ At c g r s (gets x G c w).2.f := by
  have old := existing_set_at_live h live.toLiveBase fit ready world said full (dest.base live mine) mine ok aside
  cases eq : Base.set st ρ x v with
  | stop => trivial
  | bad why => rw [eq] at old; exact old.elim
  | ok sr =>
    obtain ⟨s,r⟩ := sr
    rw [eq] at old
    obtain ⟨hr,hv,hl,ha⟩ := old
    subst r
    obtain ⟨o,ho⟩ := dest.bound
    have he := eq
    simp only [Base.set,ho,bind] at he
    obtain ⟨was,_,he⟩ := Got.bind_ok he
    obtain ⟨s',hs,he⟩ := Got.bind_ok he
    cases he
    have hs0 : Same st (st.loses was) := same_loses
    exact ⟨rfl,hv,(live.same hs0).write (h.same hs0) hl.fine hs (fun y hy _ => by rw [(live.fine.env x o ho).2.1]; exact ready),ha⟩

theorem assign_dead {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {x : Nat} {v : Val} {G : Judge.Got} {d : List Nat}
    (h : At c g ρ st w.f) (live : Live S g k ρ st d)
    (fit : Fits g.S false g.T v (g.S.ty k x)) (ready : ScalarReady (g.S.ty k x) v) (world : g.S.ty k x = handTy c x)
    (said : Said g ρ st v (handTy c x) G.v) (full : G.v.has = .full)
    (rule : AssignDeadRule c g k ρ st w x v G d) (ok : Ok c (gets x G c w).2) :
    Safe (Base.set st ρ x v) fun (s,r) =>
      ∃ g', Grown g g' ∧ s.var r x = .ok v ∧ At c g' r s (gets x G c w).2.f ∧ Live S g' k r s d := by
  rcases rule.dest with dest | ⟨fresh,hx⟩
  · exact (existing_set_at_dead h live fit ready world said full dest rule.mine ok rule.existingAside).map
      (fun (s,r) ⟨_,hv,hl,ha⟩ => ⟨g,Grown.refl _,hv,ha,hl⟩)
  · obtain ⟨grow,hl,ha⟩ := fresh_set_at_dead h live fit ready world said full fresh rule.mine hx ok
      (rule.oldAside fresh) (rule.newAside fresh)
    simp only [Base.set,fresh]
    have hv : (newSt st v).var (newEnv ρ st x) x = .ok v := by
      simp [St.var,Env.obj,St.read,St.obj,bind,Got.bind,Val.get]
    exact ⟨newVarG g k x,grow,hv,ha,hl⟩

end Ku.Event.Revised
