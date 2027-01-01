import Ku.EventPastMaskedHand
import Ku.EventPastFillNested
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2000000

theorem unmask_filled_core {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact} {x o born : Nat} {v : Val}
    (h : AtCore c g ρ st (mask x f))
    (handle : st.var ρ x = .ok (.ref o [] true none born true))
    (node : (g.T o).node = true)
    (has : (f.vs.getD x {}).has = .full)
    (loan_mem : loan .node true ∈ (f.vs.getD x {}).loans)
    (read : st.read {o := o} = .ok v) (full : v ≠ .none)
    (children : ∀ r ∈ refs v, There st r) : AtCore c g ρ st f := by
  have here := filled_there (born := born) read full children
  have val := filled_handle_val (ρ := ρ) node has loan_mem here
  obtain ⟨dest,b,hd,hb,hl,hv⟩ := var_ok ρ st handle
  refine ⟨unmask_cov h.cov (fun _ => ⟨dest,b,hd,hb,hl⟩) ?_,h.typ,h.tab,h.more⟩
  intro dest' b' hd' hb' hl'
  rw [hd] at hd'; cases hd'
  rw [hb] at hb'; cases hb'
  rw [← hv]; exact val

theorem fill_node_unmask_core {c : Cx} {g : Call} {ρ : Env} {st st' : St}
    {w : W} {r : Found} {p : Place} {G : Ku.Judge.Got}
    {v : Val} {q : Loan} {x o born : Nat}
    (hc : PendingCore c g ρ st w.f x) (hsize : x < w.f.vs.size)
    (handle : st.var ρ x = .ok (.ref o [] true none born true))
    (hD : g.S.D = c.D) (wr : Wr c g ρ st {o := o} v st' q r.ty)
    (rely : Rely c g ρ) (hq : q ∈ r.at_) (node : q.loc = .node)
    (kind : (g.T o).node = true)
    (hs : Said g ρ st v r.ty G.v) (hfull : G.v.has = .full)
    (free : Ku.Event.FillFree c r.at_ (turns g.S.D r.ty) w.f)
    (freeV : Free c q (turns g.S.D r.ty) G.v.loans)
    (ok : Ok c ((Ku.Event.fillStores r G p c) w).2)
    (aside : Aside g ρ st' (mask x ((Ku.Event.fillStores r G p c) w).2.f))
    (typ : TypCore c g ρ st') (tab : Tab c g ρ st')
    (more : More g ρ st' (mask x ((Ku.Event.fillStores r G p c) w).2.f))
    (loan_mem : loan .node true ∈ (w.f.vs.getD x {}).loans) :
    AtCore c g ρ st' ((Ku.Event.fillStores r G p c) w).2.f := by
  obtain ⟨o',b,born',he,hb,hl,_,_⟩ := hc.pending.node
  rw [handle] at he
  cases he
  have cov := masked_fill_write hc.at_.cov hsize hD wr rely hq node hs hfull free freeV ok aside
  obtain ⟨store,_⟩ := (Ku.Event.fill_store_tri (c := c) (r := r) (got := G) (p := p) (f := w.f)).spec w rfl ok
  have read := Ku.Event.write_root_read wr.ok wr.lasts ⟨b,hb,hl⟩
  have nonempty := hs.val.full hfull
  have newHandle := node_write_handle wr node handle
  have children : ∀ r ∈ refs v, There st' r := by
    intro r hr
    obtain ⟨there,firm⟩ := wr.node kind r hr
    exact wr.there there (reft_of (refs_sees wr.new hr)) (safe_plain firm.2)
  exact unmask_filled_core ⟨cov,typ,tab,more⟩ newHandle kind
    ((store.vs x).1.trans hc.full) ((store.vs x).2.1 _ loan_mem) read nonempty children

theorem fill_root_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {r : Found} {p : Place} {G : Judge.Got}
    {v : Val} {x o born : Nat}
    (h : PendingCore c g ρ st w.f x) (live : Live S g k ρ st dead)
    (handle : st.var ρ x = .ok (.ref o [] true none born true))
    (base : g.start ≤ o) (hsize : x < w.f.vs.size)
    (ty : (g.T o).ty = r.ty)
    (fit : Fits g.S false g.T v r.ty)
    (said : Said g ρ st v r.ty G.v) (full : G.v.has = .full)
    (hq : loan .node true ∈ r.at_)
    (kindLoans : ∀ q ∈ r.at_, q.loc = .node ∨ q.loc = .raw)
    (asked : w.f.asked = none)
    (rely : Rely c g ρ) (apart : Apart c g ρ (loan .node true) (turns g.S.D r.ty))
    (noArena : NoArenaAt st o)
    (ok : Ok c (fillStores r G p c w).2)
    (loan_mem : loan .node true ∈ (w.f.vs.getD x {}).loans)
    (aside : ∀ s, st.write {o := o} v = .ok s →
      Aside g ρ s (mask x (fillStores r G p c w).2.f)) :
    Safe (st.write {o := o} v) fun s =>
      AtCore c g ρ s (fillStores r G p c w).2.f ∧ Live S g k ρ s dead := by
  obtain ⟨o',b,born',eq,hb,hl,hv,ha⟩ := h.pending.node
  rw [handle] at eq; cases eq
  have kind : (g.T o).node = true := (live.fine.mem.node o b hb).mpr ha
  have read : st.read {o := o} = .ok .none := by
    simp [St.read,St.obj,hb,hl,hv,bind,Got.bind,Val.get]
  obtain ⟨s,write⟩ := read_write_exists read v
  have way : Way g ρ (loan .node true) false o [] := (root_tells (ρ := ρ) (born := born) kind).1
  obtain ⟨store,kept⟩ := (fill_store_tri (c := c) (r := r) (got := G) (p := p) (f := w.f)).spec w rfl ok
  obtain ⟨fitted,hhas⟩ := said_fit h.at_.typ.D fit said
  have lay_ := lay (a := {o := o}) rely way (fitted.val.good (.inl (hhas.trans full))) (kept _ hq)
  have wr : Wr c g ρ st {o := o} v s (loan .node true) r.ty :=
    ⟨live.fine.mem,write,whole_write_lasts write noArena,by simpa [tyAt] using ty,fit,way,h.at_.tab,apart,
      lay_.node h.at_.tab⟩
  have free : Free c (loan .node true) (turns g.S.D r.ty) G.v.loans := by
    intro l hl eq ns nr; rw [eq] at ns; exact (ns trivial).elim
  have typ := root_write_typ_core wr h.at_.typ rfl
  have tab := node_root_tab wr h.at_.tab kind h.at_.typ.globs rely fitted (hhas.trans full) (kept _ hq)
  have keep : (mask x (fillStores r G p c w).2.f).more = (mask x w.f).more :=
    fill_stores_more ok
  have more := More.write_empty_root h.at_.more live.fine.mem.size.symm read write wr.lasts (.inl keep)
  have cov := fill_node_unmask_core h hsize handle h.at_.typ.D wr rely hq rfl kind said full
    (node_fill_free kindLoans asked) free ok (aside s write) typ tab more loan_mem
  have fine' := live.fine.write wr.ty (fits_relax fit) write
  have live' := live.write_core h.at_ fine' write (fun y ho _ _ => by have hn := (h.at_.typ.vars y o ho).2; rw [kind] at hn; cases hn)
  rw [write]
  exact ⟨cov,live'⟩

theorem handle_type_core {c : Cx} {g : Call} {ρ : Env} {st : St} {x o born : Nat} {t : Ty}
    (h : TypCore c g ρ st) (ty : handTy c x = .ref t)
    (handle : st.var ρ x = .ok (.ref o [] true none born true)) :
    (g.T o).ty = t := by
  obtain ⟨d,b,hd,hb,hl,hv⟩ := var_ok ρ st handle
  have hfit := h.typed.fits d b hb
  change c.f.types.getD x .void = .ref t at ty
  rw [← hv,(h.vars x d hd).1,ty] at hfit
  rcases hfit with he | hfit
  · cases he
  · cases hfit with
    | shared _ ht _ => exact ht

theorem normal_done_core_any_dead {M : MaskForm} {rest : Rest} {k i : Nat} {e : Ev}
    {g : Call} {ρ : Env} {st : St} {w mid : W} {d : List Nat}
    (h : AtCore (M.cx k) g ρ st mid.f) (live : Live M.S g k ρ st d)
    (eq : judgeAfter (M.cx k) i w = (cleanJ e.gone (M.cx k) mid).2)
    (ok : Ok (M.cx k) ((cleanJ e.gone (M.cx k) mid).2))
    (clean : CoreCleanRule M.S (M.cx k) k rest g ρ st mid e.gone d)
    (dead : DeadEdges M.toForm k e d)
    (hb : e.by_ = .any) (hj : ((M.cx k).f.evs.getD i default).by_ = .any)
    (ht : ((M.cx k).f.evs.getD i default).to = e.to)
    (ends : (judgeAfter (M.cx k) i w).ends = false)
    (plan : ∀ t ∈ e.to, M.pending k t = none)
    (edge : MaskCoreEdgeRule M rest k i w g ρ)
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

theorem event_fill_node_core {M : MaskForm} {pr : Prog} {rest : Rest} {fuel k i x y : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {g : Call} {w : W} {t : Ty}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .fill (pendingPlace y) x)
    (hj : ((M.cx k).f.evs.getD i default).what = .fill (pendingPlace y) x)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : PendingCore (M.cx k) g ρ st w.f y) (live : Live M.S g k ρ st (M.dead k i))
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
    (clean : ∀ s, CoreCleanRule M.S (M.cx k) k rest g ρ s (fillW (M.cx k) i x y w) e.gone (M.dead k i))
    (dead : DeadEdges M.toForm k e (M.dead k i))
    (hb : e.by_ = .any) (hjb : ((M.cx k).f.evs.getD i default).by_ = .any)
    (ht : ((M.cx k).f.evs.getD i default).to = e.to)
    (ends : (judgeAfter (M.cx k) i w).ends = false)
    (plan : ∀ u ∈ e.to, M.pending k u = none)
    (edge : MaskCoreEdgeRule M rest k i w g ρ) :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  have handSafe := masked_hand_live_core (w := reset w i) h live fresh ne sourceFull agree okHand move pendingFull
  rw [fill_machine hf he hw]
  refine Safe.bind handSafe fun (v,s0) hhand ⟨hp,live0,fresh0,said,full,fit⟩ => ?_
  obtain ⟨o,born,handle,base⟩ := fresh0
  have feq : (fillP (M.cx k) i x y w).2.f = (fillH (M.cx k) i x w).2.f :=
    (find_f (c := M.cx k) (f := (fillH (M.cx k) i x w).2.f) (p := pendingPlace y)).spec _ rfl okFind
  have hp' : PendingCore (M.cx k) g ρ s0 (fillP (M.cx k) i x y w).2.f y := feq.symm ▸ hp
  have ⟨rty,hq,kind⟩ := pending_place_judge (w := (fillH (M.cx k) i x w).2) targetTy
  have hty := handle_type_core hp.at_.typ targetTy handle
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
  have write : Safe (s0.write {o := o} v) fun s => AtCore (M.cx k) g ρ s (fillW (M.cx k) i x y w).f ∧ Live M.S g k ρ s (M.dead k i) := by
    exact fill_root_core (c := M.cx k) (g := g) (k := k) (ρ := ρ) (st := s0)
      (w := (fillP (M.cx k) i x y w).2) (r := (fillP (M.cx k) i x y w).1)
      (p := pendingPlace y) (G := (fillH (M.cx k) i x w).1) (v := v) (x := y) (o := o) (born := born)
      hp' live0 handle base hy hty' fit said full hq kind asked rely apart (noArena o born v s0 hhand handle) okStore loan_mem wa
  change Safe ((s0.place ρ (pendingPlace y)).bind (fun (a,s) => (s.write a v).bind (fun s => doneE rest k e s ρ))) _
  rw [show s0.place ρ (pendingPlace y) = .ok (⟨o,[],none,none⟩,s0) from pending_place_machine handle]
  simp only [Got.bind]
  change Safe ((s0.write {o := o} v).bind (fun s => doneE rest k e s ρ)) _
  refine Safe.bind write fun s _ ⟨ha,hl⟩ => ?_
  exact normal_done_core_any_dead ha hl (fill_after hj gone) okClean (clean s) dead hb hjb ht ends plan edge
    (by intro p hp; rw [hw] at hp; cases hp)


#print axioms unmask_filled_core
#print axioms fill_node_unmask_core
#print axioms fill_root_core
#print axioms handle_type_core
#print axioms normal_done_core_any_dead
#print axioms event_fill_node_core
end Ku.Event.Revised
