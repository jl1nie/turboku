import Ku.EventPastMask
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1500000

theorem pending_alloc_typ_core {c : Cx} {g : Call} {ρ : Env} {st : St}
    (h : TypCore c g ρ st)
    (kind : (g.T st.objs.length).node = true) : TypCore c g ρ (pendingSt st) := by
  have text : (g.T st.objs.length).text = false := by
    cases e : (g.T st.objs.length).text
    · rfl
    · rw [h.text _ e] at kind; cases kind
  refine {h with typed := pending_alloc_typed h.typed kind text,full := ?_,first := ?_}
  · intro n hn
    obtain ⟨b,hb,hl,hv⟩ := h.full n hn
    exact ⟨b,pending_obj_forward hb,hl,hv⟩
  · obtain ⟨b,hb,hl⟩ := h.first
    exact ⟨b,pending_obj_forward hb,hl⟩

theorem grown_core_at {S : World} {c : Cx} {g : Call} {U : Objs} {k : Nat}
    {ρ : Env} {st : St} {f : Fact} {d : List Nat}
    (h : AtCore c g ρ st f) (live : Live S g k ρ st d)
    (le : Objs.le g.T U) (kinds : ∀ o, (U o).text = true → (U o).node = false)
    (aside : Aside {g with T := U} ρ st f) : AtCore c {g with T := U} ρ st f := by
  refine ⟨grown_cov le live.fine.mem h.cov (fun p a h => live.asked_bound h) aside,
    h.typ.grow le live.fine.mem (fun x o h => (live.fine.env x o h).1)
      (fun x d r h => Nat.lt_of_lt_of_le (live.outs_before x d r h) live.base_le)
      (Nat.le_trans live.globals_le live.base_le) kinds,
    grown_tab le live.fine.mem h.tab,?_⟩
  exact h.more.transport ⟨U,rfl,le⟩ live.fine.mem.size.symm (.inl rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)

theorem new_part_grown_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env}
    {st : St} {w : W} {t : Ty} {d : List Nat}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (asideOld : Aside (newG g t) ρ st w.f)
    (asideNew : Aside (newG g t) ρ (pendingSt st) (part .new false c w).2.f) :
    Grown g (newG g t) ∧ AtCore c (newG g t) ρ (pendingSt st) (part .new false c w).2.f ∧
      Fine (newG g t).S (newG g t).T k ρ (pendingSt st) ∧
      Fits (newG g t).S false (newG g t).T (pendingVal st) (.ref t) := by
  let U := g.T.push ⟨t,true,false⟩
  have le : Objs.le g.T U := Objs.le_push
  have grow : Grown g (newG g t) := ⟨U,rfl,le⟩
  have kind : U st.objs.length = ⟨t,true,false⟩ := by rw [live.fine.mem.size]; simp [U,Objs.push]
  have pos : st.objs.length < U.n := by rw [live.fine.mem.size]; simp [U,Objs.push]
  have old : AtCore c (newG g t) ρ st w.f := grown_core_at h live le (push_kinds_core h.typ _ (by simp)) asideOld
  have eq := (judge_new_fact (c := c) (w := w)).1
  have cov : Cov (newG g t) ρ (pendingSt st) (part .new false c w).2.f := by
    rw [eq] at asideNew ⊢
    exact pending_alloc_cov_marks old.cov ⟨live.boundary.vars,live.boundary.outs,live.boundary.globs⟩ asideNew
  have typ := pending_alloc_typ_core old.typ (by change (U st.objs.length).node = true; rw [kind])
  have tab := pending_alloc_tab old.tab (show NewBoundary (newG g t) ρ st from ⟨live.boundary.vars,live.boundary.outs,live.boundary.globs⟩)
  have more : More (newG g t) ρ (pendingSt st) (part .new false c w).2.f :=
    h.more.transport grow live.fine.mem.size.symm (.inl (by rw [eq])) (fun _ _ _ _ => rfl)
      (fun _ _ _ _ _ h => pending_read_old h) (fun _ _ _ _ _ _ h => pending_read_old h)
  have memNew : Mem g.S U (pendingSt st) := mem_push live.fine.mem (.none rfl) (by simp) (by simp) rfl
  have fineNew : Fine g.S U k ρ (pendingSt st) := ⟨memNew,live.fine.env.le le,live.fine.glob.le le,live.fine.ask.le le⟩
  exact ⟨grow,⟨cov,typ,tab,more⟩,fineNew,.shared pos (by rw [kind]) (by rw [kind])⟩

theorem fresh_set_pending_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {x o born : Nat} {G : Judge.Got}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (fit : Fits g.S false g.T (.ref o [] true none born true) (g.S.ty k x))
    (world : g.S.ty k x = handTy c x)
    (fresh : ρ.lookup x = none) (hx : x < w.f.vs.size)
    (pending : ∃ b, st.objs[o]? = some b ∧ b.live = true ∧ b.val = .none ∧ b.arena.isSome = true)
    (ok : Ok c (gets x G c w).2)
    (asideOld : Aside {g with T := g.T.push ⟨g.S.ty k x,false,false⟩} ρ st w.f)
    (asideSet : Aside {g with T := g.T.push ⟨g.S.ty k x,false,false⟩}
      (newEnv ρ st x) (newSt st (.ref o [] true none born true)) (mask x (gets x G c w).2.f)) :
    let g' := {g with T := g.T.push ⟨g.S.ty k x,false,false⟩}
    Grown g g' ∧ Fine g'.S g'.T k (newEnv ρ st x) (newSt st (.ref o [] true none born true)) ∧
      PendingCore c g' (newEnv ρ st x) (newSt st (.ref o [] true none born true)) (gets x G c w).2.f x := by
  let U := g.T.push ⟨g.S.ty k x,false,false⟩
  have le : Objs.le g.T U := Objs.le_push
  let fine := live.fine
  let bound := live.boundary
  have old := grown_core_at h live le (push_kinds_core h.typ _ (by simp)) asideOld
  have bound' : NewBoundary {g with T := U} ρ st := ⟨bound.vars,bound.outs,bound.globs⟩
  have cov := set_fresh_pending_cov old.cov fresh hx bound' rfl ok asideSet
  have kind : U st.objs.length = ⟨g.S.ty k x,false,false⟩ := by rw [fine.mem.size]; simp [U,Objs.push]
  have slot : NewSlot c {g with T := U} st x (.ref o [] true none born true) := by
    refine ⟨?_,?_,?_,?_⟩
    · change (U st.objs.length).ty = handTy c x; rw [kind,world]
    · change (U st.objs.length).node = false; rw [kind]
    · change (U st.objs.length).text = false; rw [kind]
    · intro _
      change Fits g.S false U _ (U st.objs.length).ty
      rw [kind]; exact fits_le le fit
  have typ := new_typ_core old.typ slot
  have tab := new_tab (x := x) (v := .ref o [] true none born true) old.tab bound'
  have handle : (newSt st (.ref o [] true none born true)).var (newEnv ρ st x) x =
      .ok (.ref o [] true none born true) := by
    simp [St.var,Env.obj,St.read,St.obj,bind,Got.bind,Val.get]
  obtain ⟨b,hb,hl,hv,ha⟩ := pending
  have hp : Pending (newEnv ρ st x) (newSt st (.ref o [] true none born true)) x :=
    ⟨⟨o,b,born,handle,new_obj_forward hb,hl,hv,ha⟩⟩
  have full := gets_shape_full ((tri_get_shape (c := c) (x := x) (G := G) (f := w.f)).spec w rfl ok) hx
  have grow : Grown g {g with T := U} := ⟨U,rfl,le⟩
  have keep : (mask x (gets x G c w).2.f).more = w.f.more ∨ (mask x (gets x G c w).2.f).more = none := by
    change (gets x G c w).2.f.more = _ ∨ (gets x G c w).2.f.more = _
    rw [gets_more_fact ok]
    by_cases hi : (w.f.vs.getD x {}).has = .none
    · exact .inl (if_pos hi)
    · exact .inr (if_neg hi)
  have root : ∀ p, w.f.more = some p → p.root ≠ .var x := by
    intro p hm eq
    obtain ⟨_,hh⟩ := h.more p hm
    obtain ⟨a,l,n,room,t,v,hp,_⟩ := hh st rfl
    simp [St.place,eq,Env.obj,fresh,bind,Got.bind] at hp
  have more := h.more.new_env (v := .ref o [] true none born true) grow fine.mem.size.symm keep root
  exact ⟨grow,fresh_set_fine_push fine fit fresh,⟨⟨cov,typ,tab,more⟩,hp,full⟩⟩

theorem new_tail_pending_core {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W} {x : Nat}
    (h : PendingCore c g ρ st w.f x) :
    PendingCore c g ρ st (newDefTail c x w).f x := by
  rw [new_tail_fact]
  split
  · exact ⟨⟨{h.at_.cov with flags := fun y l hl => h.at_.cov.flags y l (List.mem_filter.mp hl).1},h.at_.typ,h.at_.tab,h.at_.more⟩,h.pending,h.full⟩
  · exact ⟨⟨{h.at_.cov with size := h.at_.cov.size},h.at_.typ,h.at_.tab,h.at_.more⟩,h.pending,h.full⟩

theorem event_new_fresh_core {M : MaskForm} {pr : Prog} {rest : Rest} {fuel k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {g : Call} {w : W} {t : Ty}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .def_ x .same [.new])
    (hj : ((M.cx k).f.evs.getD i default).what = .def_ x .same [.new])
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (ty : g.S.ty k x = .ref t) (world : g.S.ty k x = handTy (M.cx k) x)
    (fresh : ρ.lookup x = none) (mine : g.mine x = true) (hx : x < w.f.vs.size)
    (aside0 : Aside (newG g t) ρ st w.f)
    (aside1 : Aside (newG g t) ρ (pendingSt st) (newPartW (M.cx k) i w).f)
    (aside2 : Aside (newVarG (newG g t) k x) ρ (pendingSt st) (newPartW (M.cx k) i w).f)
    (aside3 : Aside (newVarG (newG g t) k x)
      (newEnv ρ (pendingSt st) x) (newSt (pendingSt st) (pendingVal st))
      (mask x (newDefGets (M.cx k) x (reset w i)).f))
    (okGets : Ok (M.cx k) (newDefGets (M.cx k) x (reset w i)))
    (okClean : Ok (M.cx k) ((cleanJ e.gone (M.cx k) (newTailW (M.cx k) k i x w)).2))
    (clean : PendingCoreCleanRule M.S (M.cx k) k rest (newVarG (newG g t) k x)
      (newEnv ρ (pendingSt st) x) (newSt (pendingSt st) (pendingVal st))
      (newTailW (M.cx k) k i x w) e.gone x (M.dead k i))
    (dead : DeadEdges M.toForm k e (M.dead k i))
    (hb : e.by_ = .any) (hjb : ((M.cx k).f.evs.getD i default).by_ = .any)
    (ht : ((M.cx k).f.evs.getD i default).to = e.to)
    (ends : (judgeAfter (M.cx k) i w).ends = false)
    (plan : ∀ u ∈ e.to, M.pending k u = some x)
    (edge : MaskCoreEdgeRule M rest k i w g (newEnv ρ (pendingSt st) x)) :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  obtain ⟨grow1,at1,fine1,fit1⟩ := new_part_grown_core (w := reset w i) h live aside0 aside1
  have hx1 : x < (newPartW (M.cx k) i w).f.vs.size := by
    rw [(judge_new_fact (c := M.cx k) (w := reset w i)).1]; exact hx
  have hp : ∃ b, (pendingSt st).objs[st.objs.length]? = some b ∧ b.live = true ∧ b.val = .none ∧ b.arena.isSome = true :=
    ⟨_,pending_obj_new st,rfl,rfl,rfl⟩
  have lasts : Lasts st (pendingSt st) := by
    intro o b b' hb hb'
    rw [pending_obj_forward hb] at hb'; cases hb'; rfl
  have live1 := live.grown_same_env grow1 fine1 rfl rfl (Settled.grown_same_vars live.settled grow1 (fun y o ho => (live.fine.env y o ho).1) (fun x => pending_var_eq live.boundary x)) lasts (live.arenas.push Objs.le_push _ (.inr rfl))
  obtain ⟨grow2,fine2,at2⟩ := fresh_set_pending_core (G := newPartGot (M.cx k) i w) at1 live1
    (ty.symm ▸ fit1) world fresh hx1 hp okGets aside2 aside3
  have live2 := (live1.new_env grow2 fine2 mine (scalar_ready_ref _)).weaken (fun _ hx => (List.mem_filter.mp hx).1)
  have base : g.start ≤ st.objs.length := by rw [live.fine.mem.size]; exact live.base_le
  have pendingFresh : PendingFresh (newVarG (newG g t) k x) (newEnv ρ (pendingSt st) x)
      (newSt (pendingSt st) (pendingVal st)) x :=
    ⟨st.objs.length,st.now,by simp [St.var,Env.obj,St.read,St.obj,bind,Got.bind,Val.get,pendingVal],base⟩
  have after := new_def_after (w := w) hj gone
  rw [new_def_machine hf he hw]
  simp only [Base.set,fresh,new,Got.bind]
  exact pending_done_core_any_dead (grow1.trans grow2) (new_tail_pending_core at2) live2 pendingFresh after okClean clean dead hb hjb ht ends plan edge
    (by intro p hp; rw [hw] at hp; cases hp)


theorem existing_set_pending_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {x o born : Nat} {G : Judge.Got}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st dead)
    (fit : Fits g.S false g.T (.ref o [] true none born true) (g.S.ty k x))
    (world : g.S.ty k x = handTy c x)
    (dest : BaseExistingSlot c g ρ st x)
    (pending : ∃ b, st.objs[o]? = some b ∧ b.live = true ∧ b.val = .none ∧ b.arena.isSome = true)
    (ok : Ok c (gets x G c w).2)
    (aside : ∀ s, Base.set st ρ x (.ref o [] true none born true) = .ok (s,ρ) →
      Aside g ρ s (mask x (gets x G c w).2.f)) :
    Safe (Base.set st ρ x (.ref o [] true none born true)) fun (s,r) =>
      r = ρ ∧ s.var r x = .ok (.ref o [] true none born true) ∧ Fine g.S g.T k r s ∧ PendingCore c g r s (gets x G c w).2.f x := by
  let fine := live.fine
  obtain ⟨d,b,hl,hb,hbl⟩ := dest.place
  let v := Val.ref o [] true none born true
  have hr : st.var ρ x = .ok b.val := by
    simp [St.var,Env.obj,hl,St.read,St.obj,hb,hbl,bind,Got.bind,Val.get]
  have hr0 : st.read {o := d} = .ok b.val := by
    simp [St.read,St.obj,hb,hbl,bind,Got.bind,Val.get]
  let s0 := st.loses b.val
  have same : Same st s0 := same_loses
  have hr' : s0.read {o := d} = .ok b.val := by rw [same.read]; exact hr0
  obtain ⟨s,hs⟩ := read_write_exists hr' v
  have hn : NoArenaAt s0 d := by
    intro i b' hb'
    rw [same.objs] at hb'
    exact dest.arena d hl i b' hb'
  have wr : Wr c g ρ s0 {o := d} v s {loc := .var x} (handTy c x) :=
    ⟨same.mem fine.mem,hs,whole_write_lasts hs hn,
     by simpa [tyAt,handTy] using (h.typ.vars x d hl).1,
     world ▸ fit,variable_way hl,same.tab h.tab,dest.apart,
     by intro hn; rw [(h.typ.vars x d hl).2] at hn; cases hn⟩
  have hset : Base.set st ρ x v = .ok (s,ρ) := by
    simp [Base.set,hl,hr,bind,Got.bind,show (st.loses b.val).write {o := d} v = .ok s from hs]
  change Safe (Base.set st ρ x v) _
  rw [hset]
  have hwread := write_root_read hs wr.lasts ⟨b,by rw [same.objs]; exact hb,hbl⟩
  have hvar : s.var ρ x = .ok v := by simp [St.var,Env.obj,hl,bind,Got.bind,hwread]
  obtain ⟨mid,got,hmid⟩ := (tri_get_shape (c := c) (x := x) (G := G) (f := w.f)).spec w rfl ok |>.mid
  have cov := existing_gets_cov_mask h.typ.D (same.cov h.cov) hl rfl wr
    (mask_got1 got) (mask_val_bad rfl (show codesOf v = [] from rfl)) hmid (aside s hset)
  have typ := root_write_typ_core wr (h.typ.same same) rfl
  have tab := var_root_tab wr (same.tab h.tab) (live.local_bound hl) (h.typ.vars x d hl).2
  obtain ⟨b0,hb0,hl0,hv0,ha0⟩ := pending
  have hb0' : s0.objs[o]? = some b0 := by rwa [same.objs]
  have ne : o ≠ d := by
    intro e
    have node := (fine.mem.node o b0 hb0).mpr ha0
    rw [e,(h.typ.vars x d hl).2] at node; cases node
  obtain ⟨b1,hb1,har,hv1⟩ := (write_objs wr.ok).2 o b0 hb0'
  have alive := wr.lasts o b0 b1 hb0' hb1
  have eq : b1.val = b0.val := hv1.resolve_right (fun h => ne h.1) |>.2
  have hp : Pending ρ s x := ⟨⟨o,b1,born,hvar,hb1,alive.trans hl0,eq.trans hv0,by rwa [har]⟩⟩
  have full := gets_shape_full ((tri_get_shape (c := c) (x := x) (G := G) (f := w.f)).spec w rfl ok) (h.cov.size x d hl)
  obtain ⟨U,le,keep⟩ := set_keeps fine (fits_relax fit) hset
  have size : U.n = g.T.n := by
    rw [← keep.mem.size, (write_objs wr.ok).1,same.objs,fine.mem.size]
  have ul : Objs.le U g.T := ⟨Nat.le_of_eq size,fun o ho => (le.2 o (by rwa [← size])).symm⟩
  have moreEq := gets_more_fact ok
  have more : More g ρ s (mask x (gets x G c w).2.f) := by
    by_cases old : (w.f.vs.getD x {}).has = .none
    · have hnone : b.val = .none := (h.cov.vars x d b hl hb hbl).empty old
      have empty : s0.read {o := d} = .ok .none := hr'.trans (congrArg Got.ok hnone)
      have keep : (mask x (gets x G c w).2.f).more = w.f.more := by
        change (gets x G c w).2.f.more = _
        rw [moreEq,getsMore,ite_eq_left old]
      exact More.write_empty_root (h.more.same same) ((live.same same).fine.mem.size.symm) empty hs wr.lasts (.inl keep)
    · apply More.none
      change (gets x G c w).2.f.more = _
      rw [moreEq,getsMore,ite_eq_right old]
  exact ⟨rfl,hvar,fine_le_same_size keep ul size,⟨⟨cov,typ,tab,more⟩,hp,full⟩⟩

theorem event_new_existing_core {M : MaskForm} {pr : Prog} {rest : Rest} {fuel k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {g : Call} {w : W} {t : Ty}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .def_ x .same [.new])
    (hj : ((M.cx k).f.evs.getD i default).what = .def_ x .same [.new])
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (ty : g.S.ty k x = .ref t) (world : g.S.ty k x = handTy (M.cx k) x)
    (aside0 : Aside (newG g t) ρ st w.f)
    (aside1 : Aside (newG g t) ρ (pendingSt st) (newPartW (M.cx k) i w).f)
    (dest : ExistingSlot (M.cx k) (newG g t) ρ (pendingSt st) x (M.dead k i))
    (mine : g.mine x = true)
    (asideSet : ∀ s, Base.set (pendingSt st) ρ x (pendingVal st) = .ok (s,ρ) →
      Aside (newG g t) ρ s (mask x (newDefGets (M.cx k) x (reset w i)).f))
    (okGets : Ok (M.cx k) (newDefGets (M.cx k) x (reset w i)))
    (okClean : Ok (M.cx k) ((cleanJ e.gone (M.cx k) (newTailW (M.cx k) k i x w)).2))
    (clean : ∀ s, PendingCoreCleanRule M.S (M.cx k) k rest (newG g t) ρ s
      (newTailW (M.cx k) k i x w) e.gone x (M.dead k i))
    (dead : DeadEdges M.toForm k e (M.dead k i))
    (hb : e.by_ = .any) (hjb : ((M.cx k).f.evs.getD i default).by_ = .any)
    (ht : ((M.cx k).f.evs.getD i default).to = e.to)
    (ends : (judgeAfter (M.cx k) i w).ends = false)
    (plan : ∀ u ∈ e.to, M.pending k u = some x)
    (edge : MaskCoreEdgeRule M rest k i w g ρ) :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  obtain ⟨grow1,at1,fine1,fit1⟩ := new_part_grown_core (w := reset w i) h live aside0 aside1
  have hp : ∃ b, (pendingSt st).objs[st.objs.length]? = some b ∧ b.live = true ∧ b.val = .none ∧ b.arena.isSome = true :=
    ⟨_,pending_obj_new st,rfl,rfl,rfl⟩
  have lasts : Lasts st (pendingSt st) := by
    intro o b b' hb hb'
    rw [pending_obj_forward hb] at hb'; cases hb'; rfl
  have live1 := live.grown_same_env grow1 fine1 rfl rfl (Settled.grown_same_vars live.settled grow1 (fun y o ho => (live.fine.env y o ho).1) (fun x => pending_var_eq live.boundary x)) lasts (live.arenas.push Objs.le_push _ (.inr rfl))
  have mine' : (newG g t).mine x = true := mine
  have slot := dest.base live1 mine'

  have assign := existing_set_pending_core (G := newPartGot (M.cx k) i w) at1 live1
    (ty.symm ▸ fit1) world slot hp okGets asideSet
  have after := new_def_after (w := w) hj gone
  rw [new_def_machine hf he hw]
  refine Safe.bind assign fun (s,r) hset ⟨hr,hvar,fine2,hp⟩ => ?_
  subst r
  obtain ⟨o,b,ho,hb0,hl0⟩ := slot.place
  have hs := hset
  simp only [Base.set,ho,bind] at hs
  obtain ⟨u,_,hs⟩ := Got.bind_ok hs
  obtain ⟨s',hw',hs⟩ := Got.bind_ok hs
  cases hs
  have same : Same (pendingSt st) ((pendingSt st).loses u) := same_loses
  have live2 := (live1.same same).write_core (at1.same same) fine2 hw' (fun _ _ _ => scalar_ready_ref _)

  have base : g.start ≤ st.objs.length := by rw [live.fine.mem.size]; exact live.base_le
  have fresh : PendingFresh (newG g t) ρ s x := ⟨st.objs.length,st.now,hvar,base⟩
  exact pending_done_core_any_dead grow1 (new_tail_pending_core hp) live2 fresh after okClean (clean s) dead hb hjb ht ends plan edge
    (by intro p hp; rw [hw] at hp; cases hp)


#print axioms existing_set_pending_core
#print axioms event_new_existing_core
#print axioms pending_alloc_typ_core
#print axioms grown_core_at
#print axioms new_part_grown_core
#print axioms fresh_set_pending_core
#print axioms new_tail_pending_core
#print axioms event_new_fresh_core
end Ku.Event.Revised
