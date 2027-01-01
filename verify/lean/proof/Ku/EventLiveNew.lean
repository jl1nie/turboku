import Ku.EventNewComplete
import Ku.EventLiveState
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem pending_done_live_any {M : MaskForm} {rest : Rest} {k i x : Nat} {e : Ev}
    {g g' : Call} {ρ : Env} {st : St} {w mid : W}
    (grown : Grown g g') (h : PendingAt (M.cx k) g' ρ st mid.f x)
    (live : LiveBase M.S g' k ρ st) (fresh : PendingFresh g' ρ st x)
    (eq : judgeAfter (M.cx k) i w = (cleanJ e.gone (M.cx k) mid).2)
    (ok : Ok (M.cx k) ((cleanJ e.gone (M.cx k) mid).2))
    (clean : BasePendingCleanRule M.S (M.cx k) k rest g' ρ st mid e.gone x)
    (hb : e.by_ = .any) (hj : ((M.cx k).f.evs.getD i default).by_ = .any)
    (ht : ((M.cx k).f.evs.getD i default).to = e.to)
    (ends : (judgeAfter (M.cx k) i w).ends = false)
    (plan : ∀ t ∈ e.to, M.pending k t = some x)
    (edge : BaseMaskEdgeRule M rest k i w g ρ)
    (notTag : ∀ p, e.what ≠ .tag p) :
    Safe (doneE rest k e st ρ) fun (v,s) => M.Ret k g v s := by
  unfold doneE
  refine Safe.bind (clean h live fresh ok) fun (_,s) _ ⟨g'',gr,hp,hl,hf⟩ => ?_
  rw [on_pick notTag]
  simp only [pick,hb]
  refine Safe.bind (pickAny_safe e s) fun (j,s') _ hs => ?_
  unfold goE
  split
  · rename_i t hm
    have mem : (t,(judgeAfter (M.cx k) i w).f) ∈ (goes (M.cx k) i w).2 := by
      rw [goes_any hj ends,ht]
      exact List.mem_map.mpr ⟨t,List.mem_of_getElem? hm,rfl⟩
    refine edge g'' s' t _ (grown.trans gr) mem ?_
    rw [plan t (List.mem_of_getElem? hm),eq]
    exact ⟨hp.same hs,hl.same hs,fun _ eq => by cases eq; exact hf.same hs⟩
  · trivial

/-- H/I destination-specific conditions, without duplicating Fine,
Typ, Tab or the local/outer address bounds from LiveBase. -/
structure BaseExistingSlot (c : Cx) (g : Call) (ρ : Env) (st : St) (x : Nat) : Prop where
  place : ∃ o b, ρ.lookup x = some o ∧ st.objs[o]? = some b ∧ b.live = true
  arena : ∀ o, ρ.lookup x = some o → NoArenaAt st o
  apart : Apart c g ρ {loc := .var x} (turns g.S.D (handTy c x))

theorem event_new_fresh_live {M : MaskForm} {pr : Prog} {rest : Rest} {fuel k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {g : Call} {w : W} {t : Ty}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .def_ x .same [.new])
    (hj : ((M.cx k).f.evs.getD i default).what = .def_ x .same [.new])
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : At (M.cx k) g ρ st w.f) (live : LiveBase M.S g k ρ st)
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
    (clean : BasePendingCleanRule M.S (M.cx k) k rest (newVarG (newG g t) k x)
      (newEnv ρ (pendingSt st) x) (newSt (pendingSt st) (pendingVal st))
      (newTailW (M.cx k) k i x w) e.gone x)
    (hb : e.by_ = .any) (hjb : ((M.cx k).f.evs.getD i default).by_ = .any)
    (ht : ((M.cx k).f.evs.getD i default).to = e.to)
    (ends : (judgeAfter (M.cx k) i w).ends = false)
    (plan : ∀ u ∈ e.to, M.pending k u = some x)
    (edge : BaseMaskEdgeRule M rest k i w g (newEnv ρ (pendingSt st) x)) :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  obtain ⟨grow1,at1,fine1,fit1⟩ := new_part_grown_at (w := reset w i) h live.fine live.boundary (fun p a h => live.asked_bound h) aside0 aside1
  have hx1 : x < (newPartW (M.cx k) i w).f.vs.size := by
    rw [(judge_new_fact (c := M.cx k) (w := reset w i)).1]; exact hx
  have hp : ∃ b, (pendingSt st).objs[st.objs.length]? = some b ∧ b.live = true ∧ b.val = .none ∧ b.arena.isSome = true :=
    ⟨_,pending_obj_new st,rfl,rfl,rfl⟩
  have live1 := live.grown_same_env grow1 fine1 rfl rfl (Settled.grown_same_vars live.settled grow1 (fun y o ho => (live.fine.env y o ho).1) (fun x => pending_var_eq live.boundary x)) (live.arenas.push Objs.le_push _ (.inr rfl))
  obtain ⟨grow2,fine2,at2⟩ := fresh_set_pending_at (G := newPartGot (M.cx k) i w) at1 fine1
    (ty.symm ▸ fit1) world fresh hx1 live1.boundary (fun p a h => live1.asked_bound h) hp okGets aside2 aside3
  have live2 := live1.grown_new_env grow2 fine2 mine (scalar_ready_ref _)
  have base : g.start ≤ st.objs.length := by rw [live.fine.mem.size]; exact live.base_le
  have pendingFresh : PendingFresh (newVarG (newG g t) k x) (newEnv ρ (pendingSt st) x)
      (newSt (pendingSt st) (pendingVal st)) x :=
    ⟨st.objs.length,st.now,by simp [St.var,Env.obj,St.read,St.obj,bind,Got.bind,Val.get,pendingVal],base⟩
  have after := new_def_after (w := w) hj gone
  rw [new_def_machine hf he hw]
  simp only [Base.set,fresh,new,Got.bind]
  exact pending_done_live_any (grow1.trans grow2) (new_tail_pending at2) live2 pendingFresh after okClean clean hb hjb ht ends plan edge
    (by intro p hp; rw [hw] at hp; cases hp)

theorem event_new_existing_live {M : MaskForm} {pr : Prog} {rest : Rest} {fuel k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {g : Call} {w : W} {t : Ty}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .def_ x .same [.new])
    (hj : ((M.cx k).f.evs.getD i default).what = .def_ x .same [.new])
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : At (M.cx k) g ρ st w.f) (live : LiveBase M.S g k ρ st)
    (ty : g.S.ty k x = .ref t) (world : g.S.ty k x = handTy (M.cx k) x)
    (aside0 : Aside (newG g t) ρ st w.f)
    (aside1 : Aside (newG g t) ρ (pendingSt st) (newPartW (M.cx k) i w).f)
    (dest : BaseExistingSlot (M.cx k) (newG g t) ρ (pendingSt st) x)
    (capture : CapturedOutTypes (M.cx k) (newG g t) ρ x)
    (asideSet : ∀ s, Base.set (pendingSt st) ρ x (pendingVal st) = .ok (s,ρ) →
      Aside (newG g t) ρ s (mask x (newDefGets (M.cx k) x (reset w i)).f))
    (okGets : Ok (M.cx k) (newDefGets (M.cx k) x (reset w i)))
    (okClean : Ok (M.cx k) ((cleanJ e.gone (M.cx k) (newTailW (M.cx k) k i x w)).2))
    (clean : ∀ s, BasePendingCleanRule M.S (M.cx k) k rest (newG g t) ρ s
      (newTailW (M.cx k) k i x w) e.gone x)
    (hb : e.by_ = .any) (hjb : ((M.cx k).f.evs.getD i default).by_ = .any)
    (ht : ((M.cx k).f.evs.getD i default).to = e.to)
    (ends : (judgeAfter (M.cx k) i w).ends = false)
    (plan : ∀ u ∈ e.to, M.pending k u = some x)
    (edge : BaseMaskEdgeRule M rest k i w g ρ) :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  obtain ⟨grow1,at1,fine1,fit1⟩ := new_part_grown_at (w := reset w i) h live.fine live.boundary (fun p a h => live.asked_bound h) aside0 aside1
  have hp : ∃ b, (pendingSt st).objs[st.objs.length]? = some b ∧ b.live = true ∧ b.val = .none ∧ b.arena.isSome = true :=
    ⟨_,pending_obj_new st,rfl,rfl,rfl⟩
  have live1 := live.grown_same_env grow1 fine1 rfl rfl (Settled.grown_same_vars live.settled grow1 (fun y o ho => (live.fine.env y o ho).1) (fun x => pending_var_eq live.boundary x)) (live.arenas.push Objs.le_push _ (.inr rfl))
  have assign := existing_set_pending_at (G := newPartGot (M.cx k) i w) at1 fine1
    (ty.symm ▸ fit1) world ⟨dest.place,fine1.mem,at1.typ,at1.tab,dest.arena,dest.apart⟩ (fun _ ho => live1.local_bound ho) (live1.assignment_disjoint capture) hp okGets asideSet
  have after := new_def_after (w := w) hj gone
  rw [new_def_machine hf he hw]
  refine Safe.bind assign fun (s,r) hset ⟨hr,hvar,fine2,hp⟩ => ?_
  subst r
  obtain ⟨o,b,ho,hb0,hl0⟩ := dest.place
  have live2 := live1.grown_same_env (Grown.refl _) fine2 (set_asked_same hset) (set_small hset) (Settled.set_existing live1.settled ho hset (scalar_ready_ref _)) (live1.arenas.set ho hset)
  have base : g.start ≤ st.objs.length := by rw [live.fine.mem.size]; exact live.base_le
  have fresh : PendingFresh (newG g t) ρ s x := ⟨st.objs.length,st.now,hvar,base⟩
  exact pending_done_live_any grow1 (new_tail_pending hp) live2 fresh after okClean (clean s) hb hjb ht ends plan edge
    (by intro p hp; rw [hw] at hp; cases hp)

#print axioms pending_done_live_any
#print axioms event_new_fresh_live
#print axioms event_new_existing_live
end Ku.Event.Revised

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- Existing destinations no longer assume a live object. The lookup is
an actual binding; I validates x outside the may-dead set. -/
structure ExistingSlot (c : Cx) (g : Call) (ρ : Env) (st : St) (x : Nat) (dead : List Nat) : Prop where
  bound : ∃ o, ρ.lookup x = some o
  notDead : x ∉ dead
  arena : ∀ o, ρ.lookup x = some o → NoArenaAt st o
  apart : Apart c g ρ {loc := .var x} (turns g.S.D (handTy c x))

theorem ExistingSlot.place {S : World} (h : ExistingSlot c g ρ st x d) (live : Live S g k ρ st d)
    (mine : g.mine x = true) :
    ∃ o b, ρ.lookup x = some o ∧ st.objs[o]? = some b ∧ b.live = true := by
  obtain ⟨o,ho⟩ := h.bound
  obtain ⟨b,hb,hl⟩ := live.alive x o mine h.notDead ho
  exact ⟨o,b,ho,hb,hl⟩

theorem ExistingSlot.base {S : World} (h : ExistingSlot c g ρ st x d) (live : Live S g k ρ st d)
    (mine : g.mine x = true) :
    BaseExistingSlot c g ρ st x := ⟨h.place live mine,h.arena,h.apart⟩

#print axioms ExistingSlot.place
#print axioms ExistingSlot.base
end Ku.Event.Revised
