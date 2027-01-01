import Ku.EventNewFreshDead
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 500000

theorem event_new_existing_live_dead {M : MaskForm} {pr : Prog} {rest : Rest} {fuel k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {g : Call} {w : W} {t : Ty}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .def_ x .same [.new])
    (hj : ((M.cx k).f.evs.getD i default).what = .def_ x .same [.new])
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : At (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (ty : g.S.ty k x = .ref t) (world : g.S.ty k x = handTy (M.cx k) x)
    (aside0 : Aside (newG g t) ρ st w.f)
    (aside1 : Aside (newG g t) ρ (pendingSt st) (newPartW (M.cx k) i w).f)
    (dest : ExistingSlot (M.cx k) (newG g t) ρ (pendingSt st) x (M.dead k i))
    (mine : g.mine x = true)
    (asideSet : ∀ s, Base.set (pendingSt st) ρ x (pendingVal st) = .ok (s,ρ) →
      Aside (newG g t) ρ s (mask x (newDefGets (M.cx k) x (reset w i)).f))
    (okGets : Ok (M.cx k) (newDefGets (M.cx k) x (reset w i)))
    (okClean : Ok (M.cx k) ((cleanJ e.gone (M.cx k) (newTailW (M.cx k) k i x w)).2))
    (clean : ∀ s, PendingCleanRule M.S (M.cx k) k rest (newG g t) ρ s
      (newTailW (M.cx k) k i x w) e.gone x (M.dead k i))
    (dead : DeadEdges M.toForm k e (M.dead k i))
    (hb : e.by_ = .any) (hjb : ((M.cx k).f.evs.getD i default).by_ = .any)
    (ht : ((M.cx k).f.evs.getD i default).to = e.to)
    (ends : (judgeAfter (M.cx k) i w).ends = false)
    (plan : ∀ u ∈ e.to, M.pending k u = some x)
    (edge : MaskEdgeRule M rest k i w g ρ) :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  obtain ⟨grow1,at1,fine1,fit1⟩ := new_part_grown_at (w := reset w i) h live.fine live.boundary (fun p a h => live.asked_bound h) aside0 aside1
  have hp : ∃ b, (pendingSt st).objs[st.objs.length]? = some b ∧ b.live = true ∧ b.val = .none ∧ b.arena.isSome = true :=
    ⟨_,pending_obj_new st,rfl,rfl,rfl⟩
  have lasts : Lasts st (pendingSt st) := by
    intro o b b' hb hb'
    rw [pending_obj_forward hb] at hb'; cases hb'; rfl
  have live1 := live.grown_same_env grow1 fine1 rfl rfl (Settled.grown_same_vars live.settled grow1 (fun y o ho => (live.fine.env y o ho).1) (fun x => pending_var_eq live.boundary x)) lasts (live.arenas.push Objs.le_push _ (.inr rfl))
  have mine' : (newG g t).mine x = true := mine
  have slot := dest.base live1 mine'

  have assign := existing_set_pending_at (G := newPartGot (M.cx k) i w) at1 fine1
    (ty.symm ▸ fit1) world ⟨slot.place,fine1.mem,at1.typ,at1.tab,slot.arena,slot.apart⟩ (fun _ ho => live1.local_bound ho) (fun _ ho => live1.var_disjoint ho mine') hp okGets asideSet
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
  have live2 := (live1.same same).write (at1.same same) fine2 hw' (fun _ _ _ => scalar_ready_ref _)

  have base : g.start ≤ st.objs.length := by rw [live.fine.mem.size]; exact live.base_le
  have fresh : PendingFresh (newG g t) ρ s x := ⟨st.objs.length,st.now,hvar,base⟩
  exact pending_done_live_any_dead grow1 (new_tail_pending hp) live2 fresh after okClean (clean s) dead hb hjb ht ends plan edge
    (by intro p hp; rw [hw] at hp; cases hp)


#print axioms event_new_existing_live_dead
end Ku.Event.Revised
