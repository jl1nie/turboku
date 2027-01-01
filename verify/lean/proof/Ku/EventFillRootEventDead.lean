import Ku.EventFillRootDead
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2000000

theorem normal_done_live_any_dead {M : MaskForm} {rest : Rest} {k i : Nat} {e : Ev}
    {g : Call} {ρ : Env} {st : St} {w mid : W} {d : List Nat}
    (h : At (M.cx k) g ρ st mid.f) (live : Live M.S g k ρ st d)
    (eq : judgeAfter (M.cx k) i w = (cleanJ e.gone (M.cx k) mid).2)
    (ok : Ok (M.cx k) ((cleanJ e.gone (M.cx k) mid).2))
    (clean : CleanRule M.S (M.cx k) k rest g ρ st mid e.gone d)
    (dead : DeadEdges M.toForm k e d)
    (hb : e.by_ = .any) (hj : ((M.cx k).f.evs.getD i default).by_ = .any)
    (ht : ((M.cx k).f.evs.getD i default).to = e.to)
    (ends : (judgeAfter (M.cx k) i w).ends = false)
    (plan : ∀ t ∈ e.to, M.pending k t = none)
    (edge : MaskEdgeRule M rest k i w g ρ)
    (notTag : ∀ p, e.what ≠ .tag p) :
    Safe (doneE rest k e st ρ) fun (v,s) => M.Ret k g v s := by
  unfold doneE
  refine Safe.bind (clean h live ok) fun (_,s) _ ⟨g',grow,hp,hl⟩ => ?_
  rw [on_pick notTag]
  simp only [pick,hb]
  refine Safe.bind (pickAny_safe e s) fun (j,s') _ hs => ?_
  unfold goE
  split
  · rename_i t hm
    have mem : (t,(judgeAfter (M.cx k) i w).f) ∈ (goes (M.cx k) i w).2 := by
      rw [goes_any hj ends,ht]
      exact List.mem_map.mpr ⟨t,List.mem_of_getElem? hm,rfl⟩
    refine edge g' s' t _ grow mem ?_
    rw [plan t (List.mem_of_getElem? hm),eq]
    exact ⟨hp.same hs,(hl.same hs).weaken (dead t (List.mem_of_getElem? hm)),by intro x e; cases e⟩
  · trivial

theorem event_fill_node_live_dead {M : MaskForm} {pr : Prog} {rest : Rest} {fuel k i x y : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {g : Call} {w : W} {t : Ty}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .fill (pendingPlace y) x)
    (hj : ((M.cx k).f.evs.getD i default).what = .fill (pendingPlace y) x)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : PendingAt (M.cx k) g ρ st w.f y) (live : Live M.S g k ρ st (M.dead k i))
    (fresh : PendingFresh g ρ st y) (ne : x ≠ y)
    (sourceFull : (w.f.vs.getD x {}).has = .full)
    (targetTy : handTy (M.cx k) y = .ref t) (sourceTy : handTy (M.cx k) x = t)
    (agree : pr.solo k x = (M.cx k).D.own (handTy (M.cx k) x))
    (move : pr.solo k x = true → MaskMoveRule (M.cx k) g ρ st (reset w i) x y)
    (okHand : Ok (M.cx k) (fillH (M.cx k) i x w).2)
    (okFind : Ok (M.cx k) (fillP (M.cx k) i x y w).2)
    (okStore : Ok (M.cx k) (fillW (M.cx k) i x y w))
    (pendingFull : ((fillH (M.cx k) i x w).2.f.vs.getD y {}).has = .full)
    (loan_mem : loan .node true ∈ ((fillP (M.cx k) i x y w).2.f.vs.getD y {}).loans)
    (asked : (fillP (M.cx k) i x y w).2.f.asked = none)
    (rely : Rely (M.cx k) g ρ)
    (apart : Apart (M.cx k) g ρ (loan .node true) (turns g.S.D t))
    (noArena : ∀ o born v s0, st.hand ρ x (pr.solo k x) = .ok (v,s0) → s0.var ρ y = .ok (.ref o [] true none born true) → NoArenaAt s0 o)
    (aside : ∀ o born v s0 s, s0.var ρ y = .ok (.ref o [] true none born true) →
      st.hand ρ x (pr.solo k x) = .ok (v,s0) → s0.write {o := o} v = .ok s →
      Aside g ρ s (mask y (fillW (M.cx k) i x y w).f))
    (okClean : Ok (M.cx k) ((cleanJ e.gone (M.cx k) (fillW (M.cx k) i x y w)).2))
    (clean : ∀ s, CleanRule M.S (M.cx k) k rest g ρ s (fillW (M.cx k) i x y w) e.gone (M.dead k i))
    (dead : DeadEdges M.toForm k e (M.dead k i))
    (hb : e.by_ = .any) (hjb : ((M.cx k).f.evs.getD i default).by_ = .any)
    (ht : ((M.cx k).f.evs.getD i default).to = e.to)
    (ends : (judgeAfter (M.cx k) i w).ends = false)
    (plan : ∀ u ∈ e.to, M.pending k u = none)
    (edge : MaskEdgeRule M rest k i w g ρ) :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  have handSafe := masked_hand_live_dead (w := reset w i) h live fresh ne sourceFull agree okHand move pendingFull
  rw [fill_machine hf he hw]
  refine Safe.bind handSafe fun (v,s0) hhand ⟨hp,live0,fresh0,said,full,fit⟩ => ?_
  obtain ⟨o,born,handle,base⟩ := fresh0
  have feq : (fillP (M.cx k) i x y w).2.f = (fillH (M.cx k) i x w).2.f :=
    (find_f (c := M.cx k) (f := (fillH (M.cx k) i x w).2.f) (p := pendingPlace y)).spec _ rfl okFind
  have hp' : PendingAt (M.cx k) g ρ s0 (fillP (M.cx k) i x y w).2.f y := feq.symm ▸ hp
  have ⟨rty,hq,kind⟩ := pending_place_judge (w := (fillH (M.cx k) i x w).2) targetTy
  have hty := handle_type hp.at_.typ targetTy handle
  have hy : y < (fillP (M.cx k) i x y w).2.f.vs.size := by
    obtain ⟨d,b,hd,hb,hl,_⟩ := var_ok ρ s0 handle
    rw [← mask_size y (fillP (M.cx k) i x y w).2.f]
    exact hp'.at_.cov.size y d hd
  have rty' : (fillP (M.cx k) i x y w).1.ty = t := rty
  rw [sourceTy,← rty'] at fit said
  rw [← rty'] at apart
  have hty' : (g.T o).ty = (fillP (M.cx k) i x y w).1.ty := hty.trans rty'.symm
  have wa : ∀ s, s0.write {o := o} v = .ok s → Aside g ρ s (mask y (fillW (M.cx k) i x y w).f) :=
    fun s hw => aside o born v s0 s handle hhand hw
  have write : Safe (s0.write {o := o} v) fun s => At (M.cx k) g ρ s (fillW (M.cx k) i x y w).f ∧ Live M.S g k ρ s (M.dead k i) := by
    exact fill_root_live_dead (c := M.cx k) (g := g) (k := k) (ρ := ρ) (st := s0)
      (w := (fillP (M.cx k) i x y w).2) (r := (fillP (M.cx k) i x y w).1)
      (p := pendingPlace y) (G := (fillH (M.cx k) i x w).1) (v := v) (x := y) (o := o) (born := born)
      hp' live0 handle base hy hty' fit said full hq kind asked rely apart (noArena o born v s0 hhand handle) okStore loan_mem wa
  change Safe ((s0.place ρ (pendingPlace y)).bind (fun (a,s) => (s.write a v).bind (fun s => doneE rest k e s ρ))) _
  rw [show s0.place ρ (pendingPlace y) = .ok (⟨o,[],none,none⟩,s0) from pending_place_machine handle]
  simp only [Got.bind]
  change Safe ((s0.write {o := o} v).bind (fun s => doneE rest k e s ρ)) _
  refine Safe.bind write fun s _ ⟨ha,hl⟩ => ?_
  exact normal_done_live_any_dead ha hl (fill_after hj gone) okClean (clean s) dead hb hjb ht ends plan edge
    (by intro p hp; rw [hw] at hp; cases hp)


#print axioms normal_done_live_any_dead
#print axioms event_fill_node_live_dead
end Ku.Event.Revised
