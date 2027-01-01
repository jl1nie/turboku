import Ku.EventPastHand
import Ku.EventPastLook
import Ku.EventPastSet
import Ku.EventPastFillSwap
import Ku.EventSwapWholeLive
import Ku.EventInLocDeferred
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2000000

theorem swap_read_prefix_core {P : Place → Prop} {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {d : List Nat} {w : W} {p : Place} {t : Ty}
    (at_ : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (hT : ThereCoreFor c g ρ P) (hP : P p) (ty : ReadType c g ρ p t false)
    (ok : Ok c (there p false c w).2) :
    Safe (readP st ρ p) fun (a,s,v) =>
      Same st s ∧ AtCore c g ρ s (there p false c w).2.f ∧ Live S g k ρ s d ∧
      Found' g ρ s a (there p false c w).1 t false ∧
      s.read a = .ok v ∧ v ≠ .none ∧ a.s = none ∧
      tyAt g.S.D (g.T a.o).ty a.way = some t ∧ Fits g.S false g.T v t := by
  obtain ⟨hr, hp, hi⟩ := ty
  obtain ⟨hc, hfind⟩ := (hT at_.tab at_.typ hr hp hi hP).spec w at_.cov ok
  have hm := (tri_there_more (c := c) (m := w.f.more) (p := p)).spec w rfl ok
  unfold readP
  rcases hfind with hstop | ⟨a,s,hs,hp,hfound⟩
  · simp [hstop,bind,Base.Got.bind,Safe]
  · rcases hfound with found | ⟨bad,_⟩
    · obtain ⟨v,hv,hn,hf⟩ := found.here
      have ha : a.s = none := by
        cases h : a.s <;> simp_all
      rw [ha] at hf
      simp only [hp,bind,Base.Got.bind,hv]
      refine ⟨hs,⟨hs.cov hc,at_.typ.same hs,hs.tab at_.tab,?_⟩,live.same hs,found,hv,hn,ha,hf.1,hf.2⟩
      intro q hq
      exact (at_.more.same hs) q (hm.symm.trans hq)
    · cases bad

def SwapGatherReady (g : Call) (ρ : Env) (st : St) (f : Fact)
    (r : Found) (a : Base.At) (v : Val) : Prop :=
  ∀ q ∈ r.at_, Way g ρ q false a.o a.way → ∀ k ∈ refs v, OutRenewReady st f q.loc k

theorem swap_gather_before_reset {g : Call} {ρ : Env} {st : St} {f : Fact}
    {r : Found} {a : Base.At} {v : Val} (old : f.old = false) :
    SwapGatherReady g ρ st f r a v :=
  fun _ _ _ _ _ => out_ready_before_reset old

theorem tri_swap_gather_core {c : Cx} {g : Call} {ρ : Env} {st : St} {v : Val}
    {a : Base.At} {r : Found} {t : Ty} {f : Fact}
    (at_ : AtCore c g ρ st f)
    (found : Found' g ρ st a r t false)
    (read : st.read a = .ok v) (ready : SwapGatherReady g ρ st f r a v) :
    Tri c (fun w => w.f = f) (gatherJ r.at_ ([],[])) fun b w =>
      w.f = f ∧ RefCovered g ρ st v b.1 := by
  obtain ⟨q,hq,way⟩ := found.loan
  unfold St.read at read
  obtain ⟨obj,ho,hv⟩ := Got.bind_ok read
  have hobj : st.objs[a.o]? = some obj ∧ obj.live = true := by
    unfold St.obj at ho
    split at ho
    · rename_i b hb
      split at ho
      · rename_i hl
        cases ho
        exact ⟨hb,hl⟩
      · cases ho
    · cases ho
  refine tri_gather_refs hq ?_
  refine (tri_inLoc_deferred at_.typ at_.tab at_.cov ⟨q,rfl,way⟩ hobj.1 hobj.2 hv (found.good obj hobj.1)).post fun res w h => ⟨h.1,?_⟩
  intro k hk
  obtain ⟨l,hl,ht,here⟩ := h.2 k hk
  exact ⟨l,hl,ht,here (ready q hq way k hk)⟩

theorem swapWas_other_said_core {c : Cx} {g : Call} {ρ : Env} {st : St}
    {v : Val} {a : Base.At} {r : Found} {t : Ty} {w : W}
    (at_ : AtCore c g ρ st w.f)
    (found : Found' g ρ st a r t false)
    (hr : st.read a = .ok v) (hn : v ≠ .none)
    (hf : Fits g.S false g.T v t)
    (codes : SwapOldCodes g ρ st v (gatherJ r.at_ ([],[]) c w).1)
    (ready : SwapGatherReady g ρ st w.f r a v)
    (ok : Ok c (swapWasOtherJ r c w).2) :
    (swapWasOtherJ r c w).2.f = w.f ∧
      Said g ρ st v t (swapWasOtherJ r c w).1.v ∧
      (swapWasOtherJ r c w).1.v.has = .full := by
  let b := gatherJ r.at_ ([],[]) c w
  have he : swapWasOtherJ r c w =
      (fitG c.D r.ty (swapWasRaw c r b.1 ((ages r.via c b.2).1)), b.2) := rfl
  rw [he] at ok ⊢
  obtain ⟨hfact,hrefs⟩ := (tri_swap_gather_core at_ found hr ready).spec w rfl ok
  have hraw := swapWas_raw_said (r := r) (young := (ages r.via c b.2).1) at_.typ.D hn hrefs codes
  have ht := found.ty
  rw [ht] at hraw ⊢
  obtain ⟨hs,hfull⟩ := said_fit at_.typ.D hf hraw
  exact ⟨hfact,hs,hfull⟩

def SwapCoreMarkRule (c : Cx) (g : Call) (ρ : Env) (st : St) (w : W)
    (old : Nat) (r : Found) (G was : Judge.Got) (u : Val) : Prop :=
  AtCore c g ρ st w.f → w.f.more = none → Said g ρ st u r.ty was.v →
    Ok c (swapMarksJ old r G c w).2 →
    AtCore c g ρ st (swapMarksJ old r G c w).2.f ∧
      (swapMarksJ old r G c w).2.f.more = none ∧ Said g ρ st u r.ty was.v

theorem swap_core_mark_rule_plain {c : Cx} {g : Call} {ρ : Env} {st : St}
    {w : W} {old : Nat} {r : Found} {G was : Judge.Got} {u : Val}
    (h : marky c.D r.ty = false) :
    SwapCoreMarkRule c g ρ st w old r G was u := by
  intro at_ hn said _
  rw [swap_marks_plain h]
  exact ⟨at_,hn,said⟩

theorem swap_other_after_read_core {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {d : List Nat} {a : Base.At} {r : Found}
    {t : Ty} {v u : Val} {q : Loan} {G was : Judge.Got} {w : W} {old : Nat}
    (at_ : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (read : st.read a = .ok u) (hn : u ≠ .none)
    (ty : tyAt g.S.D (g.T a.o).ty a.way = some t)
    (ht : r.ty = t) (fit : Fits g.S false g.T v t)
    (oldfit : Fits g.S false g.T u t) (oldsaid : Said g ρ st u t was.v)
    (oldfull : was.v.has = .full)
    (way : Way g ρ q false a.o a.way) (hq : q ∈ r.at_)
    (apart : Apart c g ρ q (turns g.S.D t))
    (node : (g.T a.o).node = true → ∀ r ∈ refs v, There st r ∧ Firm g r)
    (rely : Rely c g ρ) (said : Said g ρ st v t G.v) (full : G.v.has = .full)
    (noArena : a.way = [] → NoArenaAt st a.o)
    (ready : a.way = [] → ∀ x, ρ.lookup x = some a.o → ScalarReady (g.T a.o).ty v)
    (okW : Ok c (swapWritten c r G was w))
    (okS : Ok c (swapStored c r G was w))
    (okM : Ok c (swapMarked c r G was w old))
    (okB : Ok c (swapBound c r G was w old))
    (aside : ∀ s, st.write a v = .ok s → Aside g ρ s (swapStored c r G was w).f)
    (mark : ∀ s, st.write a v = .ok s →
      SwapCoreMarkRule c g ρ s (swapStored c r G was w) old r G was u)
    (oldTy : g.S.ty k old = t)
    (oldWorld : g.S.ty k old = handTy c old)
    (oldReady : ScalarReady (g.S.ty k old) u)
    (assign : ∀ s, st.write a v = .ok s →
      AssignDeadRule c g k ρ s (swapMarked c r G was w old) old u was d) :
    Safe (do let s ← st.write a v; Base.set s ρ old u) fun (s,ρ') =>
      ∃ g', Grown g g' ∧ s.var ρ' old = .ok u ∧
        AtCore c g' ρ' s (swapBound c r G was w old).f ∧ Live S g' k ρ' s d := by
  have step : ∃ s, st.write a v = .ok s ∧ AtCore c g ρ s (swapStored c r G was w).f ∧
      Live S g k ρ s d ∧ Said g ρ s u t was.v := by
    by_cases root : a.way = []
    · exact swap_root_write_core at_ live read root hn (noArena root) (ready root)
        ty ht fit oldfit oldsaid way hq apart node rely said full okW okS aside
    · exact swap_nested_write_core at_ live read root ty ht fit oldfit oldsaid way hq apart node rely said full okW okS aside
  obtain ⟨s,hw,after,hl,hs⟩ := step
  have hm : (swapStored c r G was w).f.more = none := by
    have ne : r.at_ ≠ [] := by intro h; rw [h] at hq; cases hq
    have eq : swapStored c r G was w = putStoresW c r G {} (swapWritten c r G was w) := by
      unfold swapStored putStoresW; rw [swap_stores_eq]
    rw [eq] at okS ⊢
    rw [put_stores_more okS]
    exact swap_writes_more_none ne okW
  obtain ⟨am,more,carried⟩ := mark s hw after hm (ht.symm ▸ hs) okM
  simp only [hw,bind,Got.bind]
  exact assign_core am hl (oldTy.symm ▸ oldfit) oldReady oldWorld
    ((oldTy.symm.trans oldWorld) ▸ (ht ▸ carried)) oldfull (assign s hw) okB

structure SwapOtherCoreSide (c : Cx) (g : Call) (k : Nat) (ρ : Env) (st : St)
    (a : Base.At) (r : Found) (t : Ty) (d : List Nat) (w : W)
    (G was : Judge.Got) (old : Nat) (v u : Val) : Prop where
  apart : ∀ q ∈ r.at_, Apart c g ρ q (turns g.S.D t)
  node : (g.T a.o).node = true → ∀ r ∈ refs v, There st r ∧ Firm g r
  rely : Rely c g ρ
  noArena : a.way = [] → NoArenaAt st a.o
  ready : a.way = [] → ∀ x, ρ.lookup x = some a.o → ScalarReady (g.T a.o).ty v
  aside : ∀ s, st.write a v = .ok s → Aside g ρ s (swapStored c r G was w).f
  mark : ∀ s, st.write a v = .ok s → SwapCoreMarkRule c g ρ s (swapStored c r G was w) old r G was u
  oldTy : g.S.ty k old = t
  oldWorld : g.S.ty k old = handTy c old
  oldReady : ScalarReady (g.S.ty k old) u
  assign : ∀ s, st.write a v = .ok s →
    AssignDeadRule c g k ρ s (swapMarked c r G was w old) old u was d

theorem swap_other_event_core {P : Place → Prop} {pr : Prog} {rest : Rest} {fuel k i x old : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {M : Form} {g : Call} {w : W} {p : Place} {t : Ty}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .swap old p x)
    (fresh : e.anew = false)
    (hj : ((M.cx k).f.evs.getD i default).what = .swap old p x)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (agree : pr.solo k x = (M.cx k).D.own (handTy (M.cx k) x))
    (move : pr.solo k x = true → HandMoveRule (M.cx k) g ρ st (reset w i) x)
    (okHand : Ok (M.cx k) (swapHandW (M.cx k) (reset w i) x).2)
    (other : swapWhole (M.cx k) p = none)
    (arena : arenaTy (M.cx k).D (swapThereW (M.cx k) (reset w i) x p).1.ty = false)
    (sameTy : handTy (M.cx k) x = t)
    (hT : ThereCoreFor (M.cx k) g ρ P) (hP : P p)
    (typeRead : ReadType (M.cx k) g ρ p t false)
    (okThere : Ok (M.cx k) (swapThereW (M.cx k) (reset w i) x p).2)
    (okWas : Ok (M.cx k) (swapWasW (M.cx k) (reset w i) x p).2)
    (codes : ∀ a s0 s v u, st.hand ρ x (pr.solo k x) = .ok (v,s0) → readP s0 ρ p = .ok (a,s,u) → Found' g ρ s a (swapThereW (M.cx k) (reset w i) x p).1 t false →
      s.read a = .ok u →
      SwapOldCodes g ρ s u
        (gatherJ (swapThereW (M.cx k) (reset w i) x p).1.at_ ([],[]) (M.cx k)
          (swapThereW (M.cx k) (reset w i) x p).2).1)
    (gatherReady : ∀ a s0 s v u, st.hand ρ x (pr.solo k x) = .ok (v,s0) → readP s0 ρ p = .ok (a,s,u) → Found' g ρ s a (swapThereW (M.cx k) (reset w i) x p).1 t false →
      s.read a = .ok u → SwapGatherReady g ρ s (swapThereW (M.cx k) (reset w i) x p).2.f
        (swapThereW (M.cx k) (reset w i) x p).1 a u)
    (okWrite : Ok (M.cx k) (swapWritten (M.cx k) (swapThereW (M.cx k) (reset w i) x p).1
      (swapHandW (M.cx k) (reset w i) x).1 (swapWasW (M.cx k) (reset w i) x p).1 (swapWasW (M.cx k) (reset w i) x p).2))
    (okStore : Ok (M.cx k) (swapStored (M.cx k) (swapThereW (M.cx k) (reset w i) x p).1
      (swapHandW (M.cx k) (reset w i) x).1 (swapWasW (M.cx k) (reset w i) x p).1 (swapWasW (M.cx k) (reset w i) x p).2))
    (okMark : Ok (M.cx k) (swapMarked (M.cx k) (swapThereW (M.cx k) (reset w i) x p).1
      (swapHandW (M.cx k) (reset w i) x).1 (swapWasW (M.cx k) (reset w i) x p).1 (swapWasW (M.cx k) (reset w i) x p).2 old))
    (okBind : Ok (M.cx k) (swapMidW (M.cx k) (reset w i) old x p))
    (side : ∀ a s0 s v u, st.hand ρ x (pr.solo k x) = .ok (v,s0) → readP s0 ρ p = .ok (a,s,u) →
      s.read a = .ok u → Found' g ρ s a (swapThereW (M.cx k) (reset w i) x p).1 t false →
      AtCore (M.cx k) g ρ s (swapWasW (M.cx k) (reset w i) x p).2.f →
      Live M.S g k ρ s (M.dead k i) →
      Said g ρ s v t (swapHandW (M.cx k) (reset w i) x).1.v → Fits g.S false g.T v t →
      Said g ρ s u t (swapWasW (M.cx k) (reset w i) x p).1.v → Fits g.S false g.T u t →
      SwapOtherCoreSide (M.cx k) g k ρ s a (swapThereW (M.cx k) (reset w i) x p).1 t
        (M.dead k i) (swapWasW (M.cx k) (reset w i) x p).2
        (swapHandW (M.cx k) (reset w i) x).1 (swapWasW (M.cx k) (reset w i) x p).1 old v u)
    (okClean : Ok (M.cx k) (cleanJ e.gone (M.cx k) (swapMidW (M.cx k) (reset w i) old x p)).2)
    (clean : ∀ g' r s, Grown g g' →
      AtCore (M.cx k) g' r s (swapMidW (M.cx k) (reset w i) old x p).f →
      Live M.S g' k r s (M.dead k i) →
      CoreCleanRule M.S (M.cx k) k rest g' r s (swapMidW (M.cx k) (reset w i) old x p) e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : ∀ r, CoreGuardRule (M.cx k) r e (judgeAfter (M.cx k) i w).f)
    (selected : ∀ r, CoreSelectedRule (M.cx k) i w r e)
    (edge : ∀ r, CoreEdgeRule M rest k i w g r) :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [Ku.Event.swap_machine hf he hw fresh]
  refine Safe.bind (hand_live_core (w := reset w i) h live agree okHand move) fun (v,s) hh hs => ?_
  obtain ⟨hat,hlive,hsaid,hfull,hfit,hne⟩ := hs
  dsimp only
  rw [swap_machine_read]
  let c := M.cx k
  let r := swapThereW c (reset w i) x p
  let G := (swapHandW c (reset w i) x).1
  let was := swapWasW c (reset w i) x p
  refine Safe.bind (swap_read_prefix_core hat hlive hT hP typeRead okThere) fun (a,s',u) hr ⟨same,hat',hlive',found,read,hnone,atNone,ty,oldfit⟩ => ?_
  have nb : u.isNone = false := by cases u <;> simp_all [Val.isNone]
  simp only [nb,Bool.false_eq_true,ite_false]
  obtain ⟨feq,oldsaid,oldfull⟩ := swapWas_other_said_core hat' found read hnone oldfit (codes a s s' v u hh hr found read) (gatherReady a s s' v u hh hr found read) okWas
  have hat'' : AtCore c g ρ s' was.2.f := feq.symm ▸ hat'
  let ss := side a s s' v u hh hr read found hat'' hlive' (sameTy ▸ Ku.Event.same_said same hsaid) (sameTy ▸ hfit) oldsaid oldfit
  obtain ⟨q,hq,way⟩ := found.loan
  have wr := swap_other_after_read_core hat'' hlive' read hnone ty found.ty (sameTy ▸ hfit) oldfit oldsaid oldfull way hq
    (ss.apart q hq) ss.node ss.rely (sameTy ▸ Ku.Event.same_said same hsaid) hfull
    ss.noArena ss.ready okWrite okStore okMark okBind ss.aside ss.mark ss.oldTy ss.oldWorld ss.oldReady ss.assign
  refine Safe.bind wr fun (s'',r') he ⟨g',grow,val,after,hl⟩ => ?_
  have eq := swap_after_other hj gone other arena
  exact done_core_live_dead grow after hl okClean (clean g' r' s'' grow after hl)
    (congrArg W.f eq).symm dead (guard r') (selected r') (edge r')
    (by intro q hbad; rw [hw] at hbad; cases hbad)

#print axioms swap_core_mark_rule_plain
#print axioms swap_other_event_core
#print axioms swap_read_prefix_core
#print axioms swap_gather_before_reset
#print axioms tri_swap_gather_core
#print axioms swapWas_other_said_core
#print axioms swap_other_after_read_core
end Ku.Event.Revised
