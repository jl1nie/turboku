import Ku.EventLiveFill
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1200000
/-- Complete local root fill for an ordinary copy source. The target
handle is read without requiring its empty node to satisfy There.
The post-state is ordinary At plus LiveBase, and the actual judge edges carry
no pending handle. -/
theorem event_fill_node_plain_live {M : MaskForm} {pr : Prog} {rest : Rest} {fuel k i x y : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {g : Call} {w : W} {t : Ty}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .fill (pendingPlace y) x)
    (hj : ((M.cx k).f.evs.getD i default).what = .fill (pendingPlace y) x)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : PendingAt (M.cx k) g ρ st w.f y) (live : LiveBase M.S g k ρ st)
    (fresh : PendingFresh g ρ st y) (ne : x ≠ y)
    (sourceFull : (w.f.vs.getD x {}).has = .full)
    (targetTy : handTy (M.cx k) y = .ref t) (sourceTy : handTy (M.cx k) x = t)
    (solo : pr.solo k x = false)
    (ho : (M.cx k).D.own (handTy (M.cx k) x) = false)
    (hv : views (M.cx k).D (handTy (M.cx k) x) = false)
    (hs : shares (M.cx k).D (handTy (M.cx k) x) = false)
    (hfn : fns (M.cx k).D (handTy (M.cx k) x) = false)
    (okHand : Ok (M.cx k) (fillH (M.cx k) i x w).2)
    (okFind : Ok (M.cx k) (fillP (M.cx k) i x y w).2)
    (okStore : Ok (M.cx k) (fillW (M.cx k) i x y w))
    (pendingFull : ((fillH (M.cx k) i x w).2.f.vs.getD y {}).has = .full)
    (loan_mem : loan .node true ∈ ((fillP (M.cx k) i x y w).2.f.vs.getD y {}).loans)
    (asked : (fillP (M.cx k) i x y w).2.f.asked = none)
    (rely : Rely (M.cx k) g ρ)
    (apart : Apart (M.cx k) g ρ (loan .node true) (turns g.S.D t))
    (noArena : ∀ o born, st.var ρ y = .ok (.ref o [] true none born true) → NoArenaAt st o)
    (aside : ∀ o born v s, st.var ρ y = .ok (.ref o [] true none born true) →
      st.hand ρ x false = .ok (v,st) → st.write {o := o} v = .ok s →
      Aside g ρ s (mask y (fillW (M.cx k) i x y w).f))
    (okClean : Ok (M.cx k) ((cleanJ e.gone (M.cx k) (fillW (M.cx k) i x y w)).2))
    (clean : ∀ s, BaseCleanRule M.S (M.cx k) k rest g ρ s (fillW (M.cx k) i x y w) e.gone)
    (hb : e.by_ = .any) (hjb : ((M.cx k).f.evs.getD i default).by_ = .any)
    (ht : ((M.cx k).f.evs.getD i default).to = e.to)
    (ends : (judgeAfter (M.cx k) i w).ends = false)
    (plan : ∀ u ∈ e.to, M.pending k u = none)
    (edge : BaseMaskEdgeRule M rest k i w g ρ) :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  obtain ⟨o,born,handle,base⟩ := fresh
  obtain ⟨v,hhand,hp,said,full,fit⟩ := masked_hand_plain_exact (w := reset w i) h ne sourceFull ho hv hs hfn okHand pendingFull
  have feq : (fillP (M.cx k) i x y w).2.f = (fillH (M.cx k) i x w).2.f :=
    (find_f (c := M.cx k) (f := (fillH (M.cx k) i x w).2.f) (p := pendingPlace y)).spec _ rfl okFind
  have hp' : PendingAt (M.cx k) g ρ st (fillP (M.cx k) i x y w).2.f y := feq.symm ▸ hp
  have ⟨rty,hq,kind⟩ := pending_place_judge (w := (fillH (M.cx k) i x w).2) targetTy
  have hty := handle_type h.at_.typ targetTy handle
  have hy : y < (fillP (M.cx k) i x y w).2.f.vs.size := by
    obtain ⟨d,b,hd,hb,hl,_⟩ := var_ok ρ st handle
    rw [← mask_size y (fillP (M.cx k) i x y w).2.f]
    exact hp'.at_.cov.size y d hd
  have rty' : (fillP (M.cx k) i x y w).1.ty = t := rty
  rw [sourceTy,← rty'] at fit said
  rw [← rty'] at apart
  have hty' : (g.T o).ty = (fillP (M.cx k) i x y w).1.ty := hty.trans rty'.symm
  have wa : ∀ s, st.write {o := o} v = .ok s → Aside g ρ s (mask y (fillW (M.cx k) i x y w).f) :=
    fun s hw => aside o born v s handle hhand hw
  have write : Safe (st.write {o := o} v) fun s => At (M.cx k) g ρ s (fillW (M.cx k) i x y w).f ∧ LiveBase M.S g k ρ s := by
    exact fill_root_live (c := M.cx k) (g := g) (k := k) (ρ := ρ) (st := st)
      (w := (fillP (M.cx k) i x y w).2) (r := (fillP (M.cx k) i x y w).1)
      (p := pendingPlace y) (G := (fillH (M.cx k) i x w).1) (v := v) (x := y) (o := o) (born := born)
      hp' live handle base hy hty' fit said full hq kind asked rely apart (noArena o born handle) okStore loan_mem wa
  rw [fill_machine hf he hw,solo,hhand]
  change Safe ((st.place ρ (pendingPlace y)).bind (fun (a,s) => (s.write a v).bind (fun s => doneE rest k e s ρ))) _
  rw [show st.place ρ (pendingPlace y) = .ok (⟨o,[],none,none⟩,st) from pending_place_machine handle]
  simp only [Got.bind]
  change Safe ((st.write {o := o} v).bind (fun s => doneE rest k e s ρ)) _
  refine Safe.bind write fun s _ ⟨ha,hl⟩ => ?_
  exact normal_done_live_any ha hl (fill_after hj gone) okClean (clean s) hb hjb ht ends plan edge
    (by intro p hp; rw [hw] at hp; cases hp)

theorem event_fill_node_copy_live {M : MaskForm} {pr : Prog} {rest : Rest} {fuel k i x y : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {g : Call} {w : W} {t : Ty}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .fill (pendingPlace y) x)
    (hj : ((M.cx k).f.evs.getD i default).what = .fill (pendingPlace y) x)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : PendingAt (M.cx k) g ρ st w.f y) (live : LiveBase M.S g k ρ st)
    (fresh : PendingFresh g ρ st y) (ne : x ≠ y)
    (sourceFull : (w.f.vs.getD x {}).has = .full)
    (targetTy : handTy (M.cx k) y = .ref t) (sourceTy : handTy (M.cx k) x = t)
    (solo : pr.solo k x = false)
    (ho : (M.cx k).D.own (handTy (M.cx k) x) = false)
    (okHand : Ok (M.cx k) (fillH (M.cx k) i x w).2)
    (okFind : Ok (M.cx k) (fillP (M.cx k) i x y w).2)
    (okStore : Ok (M.cx k) (fillW (M.cx k) i x y w))
    (pendingFull : ((fillH (M.cx k) i x w).2.f.vs.getD y {}).has = .full)
    (loan_mem : loan .node true ∈ ((fillP (M.cx k) i x y w).2.f.vs.getD y {}).loans)
    (asked : (fillP (M.cx k) i x y w).2.f.asked = none)
    (rely : Rely (M.cx k) g ρ)
    (apart : Apart (M.cx k) g ρ (loan .node true) (turns g.S.D t))
    (noArena : ∀ o born, st.var ρ y = .ok (.ref o [] true none born true) → NoArenaAt st o)
    (aside : ∀ o born v s, st.var ρ y = .ok (.ref o [] true none born true) →
      st.hand ρ x false = .ok (v,st) → st.write {o := o} v = .ok s →
      Aside g ρ s (mask y (fillW (M.cx k) i x y w).f))
    (okClean : Ok (M.cx k) ((cleanJ e.gone (M.cx k) (fillW (M.cx k) i x y w)).2))
    (clean : ∀ s, BaseCleanRule M.S (M.cx k) k rest g ρ s (fillW (M.cx k) i x y w) e.gone)
    (hb : e.by_ = .any) (hjb : ((M.cx k).f.evs.getD i default).by_ = .any)
    (ht : ((M.cx k).f.evs.getD i default).to = e.to)
    (ends : (judgeAfter (M.cx k) i w).ends = false)
    (plan : ∀ u ∈ e.to, M.pending k u = none)
    (edge : BaseMaskEdgeRule M rest k i w g ρ) :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  obtain ⟨o,born,handle,base⟩ := fresh
  obtain ⟨v,hhand,hp,said,full,fit⟩ := masked_hand_copy_exact (w := reset w i) h ne sourceFull ho okHand pendingFull
  have feq : (fillP (M.cx k) i x y w).2.f = (fillH (M.cx k) i x w).2.f :=
    (find_f (c := M.cx k) (f := (fillH (M.cx k) i x w).2.f) (p := pendingPlace y)).spec _ rfl okFind
  have hp' : PendingAt (M.cx k) g ρ st (fillP (M.cx k) i x y w).2.f y := feq.symm ▸ hp
  have ⟨rty,hq,kind⟩ := pending_place_judge (w := (fillH (M.cx k) i x w).2) targetTy
  have hty := handle_type h.at_.typ targetTy handle
  have hy : y < (fillP (M.cx k) i x y w).2.f.vs.size := by
    obtain ⟨d,b,hd,hb,hl,_⟩ := var_ok ρ st handle
    rw [← mask_size y (fillP (M.cx k) i x y w).2.f]
    exact hp'.at_.cov.size y d hd
  have rty' : (fillP (M.cx k) i x y w).1.ty = t := rty
  rw [sourceTy,← rty'] at fit said
  rw [← rty'] at apart
  have hty' : (g.T o).ty = (fillP (M.cx k) i x y w).1.ty := hty.trans rty'.symm
  have wa : ∀ s, st.write {o := o} v = .ok s → Aside g ρ s (mask y (fillW (M.cx k) i x y w).f) :=
    fun s hw => aside o born v s handle hhand hw
  have write : Safe (st.write {o := o} v) fun s => At (M.cx k) g ρ s (fillW (M.cx k) i x y w).f ∧ LiveBase M.S g k ρ s := by
    exact fill_root_live (c := M.cx k) (g := g) (k := k) (ρ := ρ) (st := st)
      (w := (fillP (M.cx k) i x y w).2) (r := (fillP (M.cx k) i x y w).1)
      (p := pendingPlace y) (G := (fillH (M.cx k) i x w).1) (v := v) (x := y) (o := o) (born := born)
      hp' live handle base hy hty' fit said full hq kind asked rely apart (noArena o born handle) okStore loan_mem wa
  rw [fill_machine hf he hw,solo,hhand]
  change Safe ((st.place ρ (pendingPlace y)).bind (fun (a,s) => (s.write a v).bind (fun s => doneE rest k e s ρ))) _
  rw [show st.place ρ (pendingPlace y) = .ok (⟨o,[],none,none⟩,st) from pending_place_machine handle]
  simp only [Got.bind]
  change Safe ((st.write {o := o} v).bind (fun s => doneE rest k e s ρ)) _
  refine Safe.bind write fun s _ ⟨ha,hl⟩ => ?_
  exact normal_done_live_any ha hl (fill_after hj gone) okClean (clean s) hb hjb ht ends plan edge
    (by intro p hp; rw [hw] at hp; cases hp)

#print axioms event_fill_node_copy_live
#print axioms event_fill_node_plain_live
end Ku.Event.Revised
