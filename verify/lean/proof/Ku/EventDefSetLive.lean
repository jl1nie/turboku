import Ku.EventLiveFillGeneral
import Ku.EventDefForm
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem grown_said {g : Call} {U : Objs} {ρ : Env} {st : St} {v : Val} {A : VF} {t : Ty}
    (le : Objs.le g.T U) (fit : Fits g.S false g.T v t) (h : Said g ρ st v t A) :
    Said {g with T := U} ρ st v t A :=
  ⟨grown_val le (fits_relax fit) h.val,h.node⟩

theorem fresh_set_at_live {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {x : Nat} {v : Val} {G : Judge.Got}
    (h : At c g ρ st w.f) (live : LiveBase S g k ρ st)
    (fit : Fits g.S false g.T v (g.S.ty k x)) (ready : ScalarReady (g.S.ty k x) v)
    (world : g.S.ty k x = handTy c x)
    (said : Said g ρ st v (handTy c x) G.v) (full : G.v.has = .full)
    (fresh : ρ.lookup x = none) (mine : g.mine x = true) (hx : x < w.f.vs.size)
    (ok : Ok c (gets x G c w).2)
    (asideOld : Aside (newVarG g k x) ρ st w.f)
    (asideSet : Aside (newVarG g k x) (newEnv ρ st x) (newSt st v) (gets x G c w).2.f) :
    Grown g (newVarG g k x) ∧ LiveBase S (newVarG g k x) k (newEnv ρ st x) (newSt st v) ∧
      At c (newVarG g k x) (newEnv ρ st x) (newSt st v) (gets x G c w).2.f := by
  let U := g.T.push ⟨g.S.ty k x,false,false⟩
  have le : Objs.le g.T U := Objs.le_push
  have old := grown_at le live.fine.mem h live.boundary (fun p a h => live.asked_bound h)
    (push_kinds h.typ _ (by simp)) asideOld
  have bound' : NewBoundary (newVarG g k x) ρ st :=
    ⟨live.boundary.vars,live.boundary.outs,live.boundary.globs⟩
  have fit' : Fits g.S false U v (handTy c x) := world ▸ fits_le le fit
  have said' := grown_said le (world ▸ fit) said
  have cov := set_fresh_cov old.cov old.typ.D fresh hx bound' fit' said' full ok asideSet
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
  have typ := new_typ old.typ bound' slot
  have tab := new_tab (x := x) (v := v) old.tab bound'
  have grow : Grown g (newVarG g k x) := ⟨U,rfl,le⟩
  exact ⟨grow,live.grown_new_env grow (fresh_set_fine_push live.fine fit fresh) mine ready,⟨cov,typ,tab⟩⟩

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

/-- I recognizes whether a name already has a live slot. The H/I
conditions for assignment are per concrete slot; table and memory
conclusions are not required in the interface. -/
structure AssignLiveRule (c : Cx) (g : Call) (k : Nat) (ρ : Env) (st : St)
    (w : W) (x : Nat) (v : Val) (G : Judge.Got) : Prop where
  mine : g.mine x = true
  dest : BaseExistingSlot c g ρ st x ∨ ρ.lookup x = none ∧ x < w.f.vs.size
  oldAside : ρ.lookup x = none → Aside (newVarG g k x) ρ st w.f
  newAside : ρ.lookup x = none → Aside (newVarG g k x) (newEnv ρ st x) (newSt st v) (gets x G c w).2.f
  existingAside : ∀ s, Base.set st ρ x v = .ok (s,ρ) → Aside g ρ s (gets x G c w).2.f

theorem assign_live {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {x : Nat} {v : Val} {G : Judge.Got}
    (h : At c g ρ st w.f) (live : LiveBase S g k ρ st)
    (fit : Fits g.S false g.T v (g.S.ty k x)) (ready : ScalarReady (g.S.ty k x) v) (world : g.S.ty k x = handTy c x)
    (said : Said g ρ st v (handTy c x) G.v) (full : G.v.has = .full)
    (rule : AssignLiveRule c g k ρ st w x v G) (ok : Ok c (gets x G c w).2) :
    Safe (Base.set st ρ x v) fun (s,r) =>
      ∃ g', Grown g g' ∧ s.var r x = .ok v ∧ At c g' r s (gets x G c w).2.f ∧ LiveBase S g' k r s := by
  rcases rule.dest with dest | ⟨fresh,hx⟩
  · exact (existing_set_at_live h live fit ready world said full dest rule.mine ok rule.existingAside).map
      (fun (s,r) ⟨_,hv,hl,ha⟩ => ⟨g,Grown.refl _,hv,ha,hl⟩)
  · obtain ⟨grow,hl,ha⟩ := fresh_set_at_live h live fit ready world said full fresh rule.mine hx ok
      (rule.oldAside fresh) (rule.newAside fresh)
    simp only [Base.set,fresh]
    have hv : (newSt st v).var (newEnv ρ st x) x = .ok v := by
      simp [St.var,Env.obj,St.read,St.obj,bind,Got.bind,Val.get]
    exact ⟨newVarG g k x,grow,hv,ha,hl⟩

theorem done_live {M : Form} {rest : Rest} {k i : Nat} {e : Ev} {g g' : Call}
    {ρ : Env} {st : St} {w mid : W}
    (grow : Grown g g') (h : At (M.cx k) g' ρ st mid.f) (live : LiveBase M.S g' k ρ st)
    (ok : Ok (M.cx k) ((cleanJ e.gone (M.cx k) mid).2))
    (clean : BaseCleanRule M.S (M.cx k) k rest g' ρ st mid e.gone)
    (after : ((cleanJ e.gone (M.cx k)) mid).2.f = (judgeAfter (M.cx k) i w).f)
    (guard : GuardRule (M.cx k) ρ e (judgeAfter (M.cx k) i w).f)
    (selected : SelectedRule (M.cx k) i w ρ e)
    (edge : BaseEdgeRule M rest k i w g ρ)
    (notTag : ∀ p, e.what ≠ .tag p) :
    Safe (doneE rest k e st ρ) fun (v,s) => M.Ret k g v s := by
  unfold doneE
  refine Safe.bind (clean h live ok) fun (_,s) _ ⟨g'',hg,ha,hl⟩ => ?_
  have ha' := after ▸ ha
  rw [on_pick notTag]
  refine Safe.bind (pick_safe ha' guard) fun (j,s') hp hs => ?_
  cases ht : e.to[j]? with
  | none => simp [goE,ht,Safe]
  | some t =>
    simp only [goE,ht]
    obtain ⟨f,hf,hf'⟩ := selected g'' s j s' t ha' hl.settled hp ht
    exact edge g'' s' t f (grow.trans hg) hf hf' (hl.same hs)

theorem event_def_literal_live {pr : Prog} {rest : Rest} {fuel k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {M : Form} {g : Call} {w : W} {n : Int}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .def_ x .same [.num (.lit n)])
    (hj : ((M.cx k).f.evs.getD i default).what = .def_ x .same [.num (.lit n)])
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : At (M.cx k) g ρ st w.f) (live : LiveBase M.S g k ρ st)
    (world : g.S.ty k x = handTy (M.cx k) x)
    (ty : (handTy (M.cx k) x).int = true) (enabled : (M.cx k).nums = true)
    (rule : AssignLiveRule (M.cx k) g k ρ st (reset w i) x (.int n) {})
    (ok : Ok (M.cx k) (gets x {} (M.cx k) (reset w i)).2)
    (numbers : ∀ s ρ', Base.set st ρ x (.int n) = .ok (s,ρ') →
      ∃ ν, Num.Holds w.f.nums ν ∧ numOf ρ' s (Num.upd ν (.var x) n) ∧
        ∀ f, fullOf (M.cx k).f.types (.var x) = some f → f.1 ≤ n ∧ n ≤ f.2)
    (okClean : Ok (M.cx k) (cleanJ e.gone (M.cx k) (defAfter (M.cx k) (gets x {} (M.cx k) (reset w i)).2 x n w.f.nums)).2)
    (clean : ∀ g' s ρ', BaseCleanRule M.S (M.cx k) k rest g' ρ' s (defAfter (M.cx k) (gets x {} (M.cx k) (reset w i)).2 x n w.f.nums) e.gone)
    (guard : ∀ ρ', GuardRule (M.cx k) ρ' e (judgeAfter (M.cx k) i w).f)
    (selected : ∀ ρ', SelectedRule (M.cx k) i w ρ' e)
    (edge : ∀ ρ', BaseEdgeRule M rest k i w g ρ') :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [def_literal_machine hf he hw]
  have fit : Fits g.S false g.T (.int n) (g.S.ty k x) := by rw [world]; exact .int (.inl ty)
  have hh := assign_live (w := reset w i) h live fit (scalar_ready_int _) world literal_said rfl rule ok
  refine Safe.bind hh fun (s,ρ') hs ⟨g',grow,value,hat,hl⟩ => ?_
  obtain ⟨ν,hν,hnum,hrange⟩ := numbers s ρ' hs
  have hnum' := Num.give_right (full := fullOf (M.cx k).f.types) (k := .var x) hν (e := .lit n) (by rfl) (by rfl) hrange
  have hflag := lit_flags_at hat value
  have hn := at_nums hflag ⟨_,hnum,hnum'⟩
  have hfact := defAfter_fact (w := (gets x {} (M.cx k) (reset w i)).2) (n := n) (known := w.f.nums) ty enabled
  exact done_live grow (hfact.symm ▸ hn) hl okClean (clean g' s ρ')
    (congrArg W.f (def_literal_after hj gone ty).symm) (guard ρ') (selected ρ') (edge ρ')
    (by intro p hp; rw [hw] at hp; cases hp)

#print axioms fresh_set_at_live
#print axioms assign_live
#print axioms event_def_literal_live
#print axioms existing_set_at_live
end Ku.Event.Revised
