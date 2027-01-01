import Ku.EventDefTakePlain
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 500000

theorem pending_done_live_any_dead {M : MaskForm} {rest : Rest} {k i x : Nat} {e : Ev}
    {g g' : Call} {ρ : Env} {st : St} {w mid : W} {d : List Nat}
    (grown : Grown g g') (h : PendingAt (M.cx k) g' ρ st mid.f x)
    (live : Live M.S g' k ρ st d) (fresh : PendingFresh g' ρ st x)
    (eq : judgeAfter (M.cx k) i w = (cleanJ e.gone (M.cx k) mid).2)
    (ok : Ok (M.cx k) ((cleanJ e.gone (M.cx k) mid).2))
    (clean : PendingCleanRule M.S (M.cx k) k rest g' ρ st mid e.gone x d)
    (dead : DeadEdges M.toForm k e d)
    (hb : e.by_ = .any) (hj : ((M.cx k).f.evs.getD i default).by_ = .any)
    (ht : ((M.cx k).f.evs.getD i default).to = e.to)
    (ends : (judgeAfter (M.cx k) i w).ends = false)
    (plan : ∀ t ∈ e.to, M.pending k t = some x)
    (edge : MaskEdgeRule M rest k i w g ρ)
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
    exact ⟨hp.same hs,(hl.same hs).weaken (dead t (List.mem_of_getElem? hm)),fun _ eq => by cases eq; exact hf.same hs⟩
  · trivial

theorem event_new_fresh_live_dead {M : MaskForm} {pr : Prog} {rest : Rest} {fuel k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {g : Call} {w : W} {t : Ty}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .def_ x .same [.new])
    (hj : ((M.cx k).f.evs.getD i default).what = .def_ x .same [.new])
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : At (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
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
    (clean : PendingCleanRule M.S (M.cx k) k rest (newVarG (newG g t) k x)
      (newEnv ρ (pendingSt st) x) (newSt (pendingSt st) (pendingVal st))
      (newTailW (M.cx k) k i x w) e.gone x (M.dead k i))
    (dead : DeadEdges M.toForm k e (M.dead k i))
    (hb : e.by_ = .any) (hjb : ((M.cx k).f.evs.getD i default).by_ = .any)
    (ht : ((M.cx k).f.evs.getD i default).to = e.to)
    (ends : (judgeAfter (M.cx k) i w).ends = false)
    (plan : ∀ u ∈ e.to, M.pending k u = some x)
    (edge : MaskEdgeRule M rest k i w g (newEnv ρ (pendingSt st) x)) :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  obtain ⟨grow1,at1,fine1,fit1⟩ := new_part_grown_at (w := reset w i) h live.fine live.boundary (fun p a h => live.asked_bound h) aside0 aside1
  have hx1 : x < (newPartW (M.cx k) i w).f.vs.size := by
    rw [(judge_new_fact (c := M.cx k) (w := reset w i)).1]; exact hx
  have hp : ∃ b, (pendingSt st).objs[st.objs.length]? = some b ∧ b.live = true ∧ b.val = .none ∧ b.arena.isSome = true :=
    ⟨_,pending_obj_new st,rfl,rfl,rfl⟩
  have lasts : Lasts st (pendingSt st) := by
    intro o b b' hb hb'
    rw [pending_obj_forward hb] at hb'; cases hb'; rfl
  have live1 := live.grown_same_env grow1 fine1 rfl rfl (Settled.grown_same_vars live.settled grow1 (fun y o ho => (live.fine.env y o ho).1) (fun x => pending_var_eq live.boundary x)) lasts (live.arenas.push Objs.le_push _ (.inr rfl))
  obtain ⟨grow2,fine2,at2⟩ := fresh_set_pending_at (G := newPartGot (M.cx k) i w) at1 fine1
    (ty.symm ▸ fit1) world fresh hx1 live1.boundary (fun p a h => live1.asked_bound h) hp okGets aside2 aside3
  have live2 := (live1.new_env grow2 fine2 mine (scalar_ready_ref _)).weaken (fun _ hx => (List.mem_filter.mp hx).1)
  have base : g.start ≤ st.objs.length := by rw [live.fine.mem.size]; exact live.base_le
  have pendingFresh : PendingFresh (newVarG (newG g t) k x) (newEnv ρ (pendingSt st) x)
      (newSt (pendingSt st) (pendingVal st)) x :=
    ⟨st.objs.length,st.now,by simp [St.var,Env.obj,St.read,St.obj,bind,Got.bind,Val.get,pendingVal],base⟩
  have after := new_def_after (w := w) hj gone
  rw [new_def_machine hf he hw]
  simp only [Base.set,fresh,new,Got.bind]
  exact pending_done_live_any_dead (grow1.trans grow2) (new_tail_pending at2) live2 pendingFresh after okClean clean dead hb hjb ht ends plan edge
    (by intro p hp; rw [hw] at hp; cases hp)


#print axioms pending_done_live_any_dead
#print axioms event_new_fresh_live_dead
end Ku.Event.Revised
