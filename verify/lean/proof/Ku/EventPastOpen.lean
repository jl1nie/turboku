import Ku.EventPastSet
import Ku.EventNumCore
import Ku.EventOpenSingleLive
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2000000

theorem open_named_num_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {p q : Place} {a : Base.At} {lo hi : Int} {d : List Nat} {t dest : Ty}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (known : OpenKnownRead g ρ st p a q (there q true c w).1 t)
    (numTy : t.int = true) (destTy : dest.int = true ∨ dest = .bool ∨ dest = .void)
    (ok : Ok c (part (.num (.cut lo hi (.at_ q))) true c w).2) :
    Safe (Part.make st ρ (some (p,a)) (.num (.cut lo hi (.at_ q)))) fun (v,s) =>
      AtCore c g ρ s (part (.num (.cut lo hi (.at_ q))) true c w).2.f ∧ Live S g k ρ s d ∧
      Said g ρ s v dest ({} : Judge.Got).v ∧ Fits g.S false g.T v dest ∧ ∃ n, v = .int n := by
  have fact : (part (.num (.cut lo hi (.at_ q))) true c w).2 = (there q true c w).2 := by
    unfold part
    simp [discard,Functor.mapConst,StateT.map,bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure]
    cases there q true c w <;> rfl
  obtain ⟨hc,hm⟩ := (tri_open_there (m := w.f.more) (p := q) (c := c)).spec w ⟨h.cov,rfl⟩ (fact ▸ ok)
  unfold OpenKnownRead at known
  rcases known with stop | ⟨b,s,same,find,hf⟩
  · simp [Part.make,stop,bind,Got.bind,Safe]
  · rcases hf with found | ⟨bad,_⟩
    · obtain ⟨v,hr,hn,hfit⟩ := found.here
      have hs : b.s = none := by cases e : b.s <;> simp_all
      rw [hs] at hfit
      rcases int_fits hfit.2 numTy with hv | ⟨n,hv⟩
      · subst v
        simp only [Part.make,find,hr,bind,Got.bind,St.num]
        have sa : Same st ((s.any).2.saw b) := same.trans ((same_any (st := s)).trans same_saw)
        rw [fact]
        exact ⟨⟨sa.cov hc,h.typ.same sa,sa.tab h.tab,fun q hq => h.more.same sa q (hm.symm.trans hq)⟩,
          live.same sa,⟨⟨by simp,by simp,by simp [refs],by simp [codesOf],by simp [refs]⟩,by simp [refs]⟩,.int destTy,_,rfl⟩
      · subst v
        simp only [Part.make,find,hr,bind,Got.bind,St.num]
        have sa : Same st (s.saw b) := same.trans same_saw
        rw [fact]
        exact ⟨⟨sa.cov hc,h.typ.same sa,sa.tab h.tab,fun q hq => h.more.same sa q (hm.symm.trans hq)⟩,
          live.same sa,⟨⟨by simp,by simp,by simp [refs],by simp [codesOf],by simp [refs]⟩,by simp [refs]⟩,.int destTy,_,rfl⟩
    · cases bad

theorem open_start_ready_uncached_core {P : Place → Prop} {pr : Prog} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {w : W} {p : Place} {t : Ty} {b : Bool}
    (h : AtCore c g ρ st w.f)
    (hT : ThereCoreFor c g ρ P) (hP : P p) (ty : ReadType c g ρ p t b) (ok : Ok c (there p false c w).2)
    (uncached : knownE st p = none) :
    OpenStartReady pr g k ρ st p (there p false c w).1 t b := by
  obtain ⟨hr,hp,hi⟩ := ty
  obtain ⟨_,found⟩ := (hT h.tab h.typ hr hp hi hP).spec w h.cov ok
  unfold OpenStartReady
  rw [uncached]
  change st.place ρ p = .stop ∨ _
  rcases found with stop | ⟨a,s,same,place,fnd⟩
  · exact .inl stop
  · exact .inr ⟨a,s,same,place,fnd,open_right_place place⟩

theorem open_start_core_live {P : Place → Prop} {S : World} {pr : Prog} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {w : W} {p : Place} {t : Ty} {b : Bool} {d : List Nat}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (hT : ThereCoreFor c g ρ P) (hP : P p) (ty : ReadType c g ρ p t b) (ok : Ok c (there p false c w).2)
    (ready : OpenStartReady pr g k ρ st p (there p false c w).1 t b) :
    Safe (st.find ρ (knownE st p) p) fun (a,s) =>
      AtCore c g ρ s (there p false c w).2.f ∧ Live S g k ρ s d ∧
      FoundZ g ρ s a (there p false c w).1 t b ∧ St.right pr ρ k p a = .ok () := by
  obtain ⟨hr,hp,hi⟩ := ty
  obtain ⟨hc,_⟩ := (hT h.tab h.typ hr hp hi hP).spec w h.cov ok
  have hm := (tri_there_more (m := w.f.more) (c := c) (p := p)).spec w rfl ok
  rcases ready with stop | ⟨a,s,same,place,fnd,right⟩
  · rw [stop]; trivial
  · rw [place]
    exact ⟨⟨same.cov hc,h.typ.same same,same.tab h.tab,
      fun q hq => h.more.same same q (hm.symm.trans hq)⟩,live.same same,fnd,right⟩

theorem event_open_single_num_core {P : Place → Prop} {M : Form} {pr : Prog} {rest : Rest} {n k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {g : Call} {w : W}
    {p q : Place} {lo hi : Int} {t source : Ty} {b : Bool}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .open_ p [(x,.num (.cut lo hi (.at_ q)))] false)
    (hj : ((M.cx k).f.evs.getD i default).what = .open_ p [(x,.num (.cut lo hi (.at_ q)))] false)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (world : g.S.ty k x = handTy (M.cx k) x)
    (scalar : (g.S.ty k x).int = true ∨ g.S.ty k x = .bool)
    (plain : marky (M.cx k).D ((M.cx k).f.types.getD x .void) = false)
    (hT : ThereCoreFor (M.cx k) g ρ P) (hP : P p) (type : ReadType (M.cx k) g ρ p t b)
    (okThere : Ok (M.cx k) (there p false (M.cx k) (reset w i)).2)
    (start : OpenStartReady pr g k ρ st p (there p false (M.cx k) (reset w i)).1 t b)
    (known : ∀ a s, st.find ρ (knownE st p) p = .ok (a,s) →
      OpenKnownRead g ρ s p a q (there q true (M.cx k) (there p false (M.cx k) (reset w i)).2).1 source)
    (numTy : source.int = true)
    (okPart : Ok (M.cx k) (openSinglePart (M.cx k) (reset w i) p (.num (.cut lo hi (.at_ q)))).2)
    (assign : ∀ a s v s', st.find ρ (knownE st p) p = .ok (a,s) →
      (Part.num (.cut lo hi (.at_ q))).make s ρ (some (p,a)) = .ok (v,s') →
      AssignDeadRule (M.cx k) g k ρ s' (openSinglePart (M.cx k) (reset w i) p (.num (.cut lo hi (.at_ q)))).2
        x v {} (M.dead k i))
    (okGets : Ok (M.cx k) (openSingleStored (M.cx k) (reset w i) p x (.num (.cut lo hi (.at_ q)))))
    (okClean : Ok (M.cx k) (cleanJ e.gone (M.cx k) (openSingleStored (M.cx k) (reset w i) p x (.num (.cut lo hi (.at_ q))))).2)
    (clean : ∀ g' s ρ', CoreCleanRule M.S (M.cx k) k rest g' ρ' s
      (openSingleStored (M.cx k) (reset w i) p x (.num (.cut lo hi (.at_ q)))) e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : ∀ ρ', CoreGuardRule (M.cx k) ρ' e (judgeAfter (M.cx k) i w).f)
    (selected : ∀ ρ', CoreSelectedRule (M.cx k) i w ρ' e)
    (edge : ∀ ρ', CoreEdgeRule M rest k i w g ρ') :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [open_single_num_machine hf he hw]
  refine Safe.bind (open_start_core_live (w := reset w i) h live hT hP type okThere start)
    fun (a,s) hp ⟨ha,hl,_,right⟩ => ?_
  change Safe (do St.right pr ρ k p a; let (v,s') ← (Part.num (.cut lo hi (.at_ q))).make s ρ (some (p,a)); let (s'',r) ← Base.set s' ρ x v; doneE rest k e s'' r) _
  rw [right]
  change Safe (((Part.num (.cut lo hi (.at_ q))).make s ρ (some (p,a))).bind fun (v,s') =>
    (Base.set s' ρ x v).bind fun (s'',r) => doneE rest k e s'' r) _
  have ht : (handTy (M.cx k) x).int = true ∨ handTy (M.cx k) x = .bool := world ▸ scalar
  have hpart := open_named_num_core (lo := lo) (hi := hi) ha hl (known a s hp) numTy
    (Or.imp_right Or.inl ht) okPart
  refine Safe.bind hpart fun (v,s') hmk ⟨ha',hl',said,fit,⟨z,hz⟩⟩ => ?_
  have stored : openSingleStored (M.cx k) (reset w i) p x (.num (.cut lo hi (.at_ q))) =
      (gets x {} (M.cx k) (openSinglePart (M.cx k) (reset w i) p (.num (.cut lo hi (.at_ q)))).2).2 := by
    unfold openSingleStored openSinglePart
    dsimp only
    rw [open_num_got]
  have ready : ScalarReady (g.S.ty k x) v := hz.symm ▸ scalar_ready_int _
  have hs := assign_core ha' hl' (world.symm ▸ fit) ready world said rfl
    (assign a s v s' hp hmk) (stored ▸ okGets)
  refine Safe.bind hs fun (s'',ρ') _ ⟨g',hg,_,hat,hlt⟩ => ?_
  have after := open_single_judge (w := w) (e := e) hj gone plain rfl
  exact done_core_live_dead (w := w) (i := i) (mid := openSingleStored (M.cx k) (reset w i) p x (.num (.cut lo hi (.at_ q))))
    hg (congrArg W.f stored.symm ▸ hat) hlt okClean (clean g' s'' ρ')
    (congrArg W.f after.symm) dead (guard ρ') (selected ρ') (edge ρ')
    (by intro r hr; rw [hw] at hr; cases hr)

#print axioms open_named_num_core
#print axioms open_start_ready_uncached_core
#print axioms open_start_core_live
#print axioms event_open_single_num_core
end Ku.Event.Revised
