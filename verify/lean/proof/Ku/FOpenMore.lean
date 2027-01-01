import Ku.EventDefLend
import Ku.EventDefTakePlain
import Ku.EventFindCore
import Ku.EventLendCoreExact
import Ku.EventOpenCached
import Ku.EventOpenHead
import Ku.EventOpenReadFact
import Ku.EventPastDefLendSlice
import Ku.EventPastOpenCached
import Ku.FChangeMore
import Ku.FOpenTaken

/-! # What G, H and I need for the parts that an `open_` gives names to

One lemma for each: a number, a copy, a part that is taken out, and one that is lent. Each asks where the part is (`OpenKnownRead`):
for a field of a variable, or of its variant, that is shown here from what the judge knows. -/

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 3000000

def rootFound (c : Cx) (r : Root) : Found :=
  { at_ := [{loc := rootLoc r, w := true}], ty := rootTy c r, via := [rootLoc r] }

theorem open_num_got (c : Cx) (w : W) (q : Place) (lo hi : Int) :
    (part (.num (.cut lo hi (.at_ q))) true c w).1 = {} := by
  unfold part
  simp [discard,Functor.mapConst,StateT.map,bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure]
  cases there q true c w <;> rfl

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

/-- Exact cached source, with the metadata gather only for the actual
successful read. Its loan correspondence remains the E/G obligation,
as for a projected copy outside an open. -/
def OpenCopyMetaReady (c : Cx) (g : Call) (ρ : Env) (st : St)
    (p q : Place) (a : Base.At) (w : W) : Prop :=
  ∀ b s v, st.find ρ (some (p,a)) q = .ok (b,s) → s.read b = .ok v →
    let r := (there q true c w).1
    let w' := (there q true c w).2
    SwapGatherReady g ρ s w'.f r b v ∧
      SwapOldCodes g ρ s v (gatherJ r.at_ ([],[]) c w').1

theorem open_start_ready_uncached_core {pr : Prog} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {w : W} {p : Place} {t : Ty} {b : Bool}
    (h : AtCore c g ρ st w.f)
    (hP : FindReady c g ρ st w.f p) (ty : ReadType c g ρ p t b) (ok : Ok c (there p false c w).2)
    (uncached : knownE st p = none) :
    OpenStartReady pr g k ρ st p (there p false c w).1 t b := by
  obtain ⟨hr,hp,hi⟩ := ty
  obtain ⟨_,found⟩ := there_ready h.tab h.typ hr hp hi hP h.cov ok
  unfold OpenStartReady
  rw [uncached]
  change st.place ρ p = .stop ∨ _
  rcases found with stop | ⟨a,s,same,place,fnd⟩
  · exact .inl stop
  · exact .inr ⟨a,s,same,place,fnd,open_right_place place⟩

/-- The actual unprojected root has exactly the canonical Found. -/
theorem root_there_found {c : Cx} {r : Root} {w : W}
    (ok : Ok c (there ⟨r,[]⟩ false c w).2) :
    (there ⟨r,[]⟩ false c w).1 = rootFound c r := by
  have j : Tri c (fun w' => w'.f = w.f) (there ⟨r,[]⟩ false)
      fun r' _ => r' = rootFound c r := by
    unfold there
    have hf : Tri c (fun w' => w'.f = w.f) (find ⟨r,[]⟩ false)
        fun r' z => z.f = w.f ∧ r' = rootFound c r := by
      unfold find
      refine by_seq begun_f fun _ => by_read ?_
      simp only [stepsOn]
      refine by_pure ?_
      exact by_seq (forM_touch.post fun _ _ h => h.1) fun _ => tri_pure fun _ h => ⟨h,rfl⟩
    refine tri_bind hf fun r' => ?_
    have tail : Tri c (fun _ => True) (r'.at_.forM fun l => do usableAt l.loc; act l .read r'.by_)
        fun _ _ => True := reads_f (F := fun _ => True) fun _ _ _ _ => trivial
    have tail0 : Tri c (fun _ => True)
        ((r'.at_.forM fun l => do usableAt l.loc; act l .read r'.by_) >>= fun _ => pure r')
        (fun _ _ => True) := by_seq tail fun _ => tri_pure fun _ _ => trivial
    exact (tri_pull (P := fun _ => True) (p := r' = rootFound c r) tail0
      (fun h => by_seq tail fun _ => tri_pure fun _ _ => h)).pre fun _ h => ⟨trivial,h.2⟩
  exact j.spec w rfl ok

theorem tri_find_cached_root_step_core {c : Cx} {g : Call} {ρ : Env} {st : St}
    {a : Base.At} {f : Fact} {r : Root} {s : Step} {u : Ty}
    (ht : TypCore c g ρ st) (hb : Tab c g ρ st) (hc : Cov g ρ st f)
    (root : Found' g ρ st a (rootFound c r) (rootTy c r) false)
    (noTo : s ≠ .to) (hs : stepTy g.S.D (rootTy c r, false) s = some (u,false))
    (hi : ∀ i, s = .elem i → okIdx c i)
    (hk : ∀ i n, s = .in_ i n none → ∃ l, st.read a = .ok (.alt i l)) :
    Tri c (fun w => w.f = f) (find ⟨r,[s]⟩ true)
      fun r' w => w.f = f ∧ OpenKnownRead g ρ st ⟨r,[]⟩ a ⟨r,[s]⟩ r' u := by
  unfold find
  refine by_seq begun_f fun _ => by_read ?_
  change Tri c (fun w => w.f = f)
    (stepsOn ⟨r,[s]⟩ true 0 (rootFound c r) [s] >>= fun r' =>
      (r'.at_.forM fun l => touch l.loc) >>= fun _ => pure r')
    _
  have hstep : Tri c (fun w => w.f = f) (stepsOn ⟨r,[s]⟩ true 0 (rootFound c r) [s])
      fun r' w => w.f = f ∧ Both g ρ st a s r' u false := by
    simp only [stepsOn]
    exact tri_bind (step_on_no_to ht hb hc root hs hi noTo (fun i n he _ => hk i n he)) fun r' =>
      tri_pure fun _ h => h
  refine tri_bind hstep fun r' => ?_
  refine tri_bind (Q := fun _ w => w.f = f ∧ OpenKnownRead g ρ st ⟨r,[]⟩ a ⟨r,[s]⟩ r' u)
    (tri_pull (Q0 := fun _ w => w.f = f) (forM_touch.post fun _ _ h => h.1) fun h =>
      forM_touch.post fun _ _ h' => ⟨h'.1,?_⟩) fun _ =>
      tri_pure fun _ h => h
  unfold OpenKnownRead
  rw [cached_root_find]
  rcases h.resolve_left (fun ⟨l,h1,h2⟩ => h2 (ht.hot _ (h'.2 l h1))) [] with stop | ⟨a',st',same,eq,hf⟩
  · exact Or.inl stop
  · exact Or.inr ⟨a',st',same,eq,hf⟩

theorem open_known_root_step_core {c : Cx} {g : Call} {ρ : Env} {st : St}
    {a : Base.At} {w : W} {r : Root} {s : Step} {u : Ty}
    (h : AtCore c g ρ st w.f)
    (root : Found' g ρ st a (rootFound c r) (rootTy c r) false)
    (noTo : s ≠ .to) (hs : stepTy g.S.D (rootTy c r,false) s = some (u,false))
    (hi : ∀ i, s = .elem i → okIdx c i)
    (hk : ∀ i n, s = .in_ i n none → ∃ l, st.read a = .ok (.alt i l))
    (ok : Ok c (there ⟨r,[s]⟩ true c w).2) :
    OpenKnownRead g ρ st ⟨r,[]⟩ a ⟨r,[s]⟩ (there ⟨r,[s]⟩ true c w).1 u := by
  have j : Tri c (fun w' => w'.f = w.f) (there ⟨r,[s]⟩ true)
      fun r' _ => OpenKnownRead g ρ st ⟨r,[]⟩ a ⟨r,[s]⟩ r' u := by
    unfold there
    refine tri_bind (tri_find_cached_root_step_core h.typ h.tab h.cov root noTo hs hi hk) fun r' => ?_
    have tail : Tri c (fun _ => True) (r'.at_.forM fun l => do usableAt l.loc; act l .read r'.by_)
        fun _ _ => True := reads_f (F := fun _ => True) fun _ _ _ _ => trivial
    have tail0 : Tri c (fun _ => True)
        ((r'.at_.forM fun l => do usableAt l.loc; act l .read r'.by_) >>= fun _ => pure r')
        (fun _ _ => True) := by_seq tail fun _ => tri_pure fun _ _ => trivial
    exact (tri_pull (P := fun _ => True) (p := OpenKnownRead g ρ st ⟨r,[]⟩ a ⟨r,[s]⟩ r' u) tail0
      (fun h => by_seq tail fun _ => tri_pure fun _ _ => h)).pre fun _ h => ⟨trivial,h.2⟩
  exact j.spec w rfl ok

/-- For a named variant field of a cached unprojected root, the tag
premise of E is derived from the actual singleton Asked fact. -/
theorem open_known_root_variant_core {c : Cx} {g : Call} {ρ : Env} {st : St}
    {a : Base.At} {w : W} {r : Root} {i n : Nat} {v : List Loc} {u : Ty}
    (h : AtCore c g ρ st w.f)
    (root : Found' g ρ st a (rootFound c r) (rootTy c r) false)
    (hs : stepTy g.S.D (rootTy c r,false) (.in_ i n none) = some (u,false))
    (fact : w.f.asked = some (⟨r,[]⟩,[i],v))
    (cache : st.asked = some (⟨r,[]⟩,a))
    (ok : Ok c (there ⟨r,[.in_ i n none]⟩ true c w).2) :
    OpenKnownRead g ρ st ⟨r,[]⟩ a ⟨r,[.in_ i n none]⟩
      (there ⟨r,[.in_ i n none]⟩ true c w).1 u := by
  refine open_known_root_step_core h root (by simp) hs (by simp) ?_ ok
  intro j m eq
  cases eq
  exact cached_single_tag_core h fact cache

/-- A root-shaped cached question agrees with the actual root read.
No equality between the cache and its read is assumed. -/
theorem open_start_ready_cached_root_core {pr : Prog} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {w : W} {r : Root} {a : Base.At} {tags : List Nat} {t : Ty}
    (h : AtCore c g ρ st w.f)
    (ty : ReadType c g ρ ⟨r,[]⟩ t false)
    (ok : Ok c (there ⟨r,[]⟩ false c w).2)
    (fact : w.f.asked = some (⟨r,[]⟩,tags,[rootLoc r]))
    (cache : st.asked = some (⟨r,[]⟩,a))
    (shape : a.way = [] ∧ a.s = none ∧ a.since = none) :
    OpenStartReady pr g k ρ st ⟨r,[]⟩ (there ⟨r,[]⟩ false c w).1 t false := by
  have obj := cached_root_object_core h fact cache
  have place : st.place ρ ⟨r,[]⟩ = .ok (a,st) := by
    obtain ⟨o,way,s,since⟩ := a
    obtain ⟨rfl,rfl,rfl⟩ := shape
    cases r with
    | var x => simp [St.place,Env.obj,obj,St.at_,bind,Got.bind]
    | glob n =>
      change o = n at obj
      subst n
      rfl
  have known : st.find ρ (knownE st ⟨r,[]⟩) ⟨r,[]⟩ = .ok (a,st) := by
    simp [knownE,cache,St.find,St.at_]
  obtain ⟨hr,hp,hi⟩ := ty
  obtain ⟨_,found⟩ := (tri_there_no_to h.tab h.typ hr hp (by simp) hi).spec w h.cov ok
  rcases found with stop | ⟨a',s,same,read,fnd⟩
  · rw [place] at stop
    cases stop
  · rw [place] at read
    cases read
    exact Or.inr ⟨a,st,same,known,fnd,open_right_place place⟩

/-- The address of a variable that has a value, wherever it was found. -/
theorem open_found_var {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact} {y : Nat} {a : Base.At}
    (h : AtCore c g ρ st f) (full : (f.vs.getD y {}).has = .full) (at_ : ρ.lookup y = some a.o)
    (way : a.way = []) (slice : a.s = none) : Found' g ρ st a (rootFound c (.var y)) (rootTy c (.var y)) false := by
  obtain ⟨o,way',s,since⟩ := a
  subst way slice
  obtain ⟨o',b,h1,h2,h3⟩ := h.cov.there y full
  have eo : o' = o := Option.some.inj (h1.symm.trans at_)
  subst eo
  have hn := (h.cov.vars y o' b h1 h2 h3).full full
  obtain ⟨h5,h6⟩ := h.typ.vars y o' h1
  refine ⟨⟨b.val,by simp [St.read,St.obj,h2,h3,bind,Got.bind,Val.get],hn,congrArg some h5,?_⟩,rfl,rfl,
    ⟨_,List.mem_singleton.mpr rfl,⟨o',[],false,none,0,false⟩,_,[],⟨h1,rfl,rfl⟩,rfl,rfl,by simp,⟨_,rfl,rfl⟩,?_⟩,?_⟩
  · rcases h.typ.typed.fits o' b h2 with e | e
    · exact absurd e hn
    · rw [h5] at e; exact e
  · show ([] : List S) = endOf _ _ _; cases (g.T o').ty <;> simp [endOf]
  · intro b1 hb1 hn; have := (h.typ.typed.node _ _ hb1).mpr hn; rw [h6] at this; simp at this

/-- The same as `open_known_root_step_core`, for what is lent. -/
theorem open_known_find_step_core {c : Cx} {g : Call} {ρ : Env} {st : St}
    {a : Base.At} {w : W} {r : Root} {s : Step} {u : Ty}
    (h : AtCore c g ρ st w.f)
    (root : Found' g ρ st a (rootFound c r) (rootTy c r) false)
    (noTo : s ≠ .to) (hs : stepTy g.S.D (rootTy c r,false) s = some (u,false))
    (hi : ∀ i, s = .elem i → okIdx c i)
    (hk : ∀ i n, s = .in_ i n none → ∃ l, st.read a = .ok (.alt i l))
    (ok : Ok c (find ⟨r,[s]⟩ true c w).2) :
    FindsFrom g ρ st (some (⟨r,[]⟩,a)) ⟨r,[s]⟩ (find ⟨r,[s]⟩ true c w).1 u false :=
  ((tri_find_cached_root_step_core h.typ h.tab h.cov root noTo hs hi hk).spec w rfl ok).2

theorem open_part_num_rule {S : World} {c : Cx} {g : Call} {k : Nat} {d : List Nat} {ρ : Env} {st : St}
    {w : W} {p q : Place} {a : Base.At} {lo hi : Int} {t dest : Ty}
    (known : OpenKnownRead g ρ st p a q (there q true c w).1 t)
    (numTy : t.int = true) (destTy : dest.int = true ∨ dest = .bool) :
    OpenPartRule S c g k d ρ st p a (.num (.cut lo hi (.at_ q))) dest w := by
  intro h live _ ok
  refine (open_named_num_core (lo := lo) (hi := hi) h live known numTy (destTy.imp_right .inl) ok).map fun (v,s) ⟨ha,hl,hs,hf,n,hn⟩ => ?_
  rw [open_num_got]
  exact ⟨ha,hl,hs,hf,hn ▸ scalar_ready_int _,rfl⟩

/-- What a part that is no whole variable is, when it is named: nothing is asked of its owner when it is taken out. -/
theorem take_named_eval {c : Cx} {w : W} {p : Place} {mv : Bool} {t : Ty}
    (ht : (there p true c w).1.ty = t) (nonwhole : p.way ≠ []) (own : mv = true ∨ c.D.own t = false) :
    let r := (there p true c w).1
    let w' := (there p true c w).2
    (take p mv true c w).2 = (if (views c.D t || shares c.D t || fns c.D t) then (swapWasOtherJ r c w').2 else w') ∧
      (take p mv true c w).1.v = (if (views c.D t || shares c.D t || fns c.D t) then (swapWasOtherJ r c w').1.v else {has := .full}) := by
  obtain ⟨root,way⟩ := p
  obtain ⟨z,tl,rfl⟩ : ∃ z tl, way = z :: tl := by cases way <;> simp_all
  have e1 : (c.D.own t && !mv) = false := by rcases own with h | h <;> simp [h]
  unfold take swapWasOtherJ gatherJ gatherStep swapWasRaw swapWasLoans isOwned ofD
  simp only [bind,ReaderT.bind,StateT.bind,read,readThe,MonadReaderOf.read,ReaderT.read,
    pure,StateT.pure]
  generalize he : there ⟨root,z::tl⟩ true c w = result at ht ⊢
  obtain ⟨r,s⟩ := result
  dsimp only at ht ⊢
  subst ht
  by_cases need : (views c.D r.ty || shares c.D r.ty || fns c.D r.ty) = true
  · simp only [need,ite_true]
    cases mv <;> cases root <;> by_cases h : shares c.D r.ty = true <;> by_cases o : c.D.own r.ty = true <;> first | (simp [o] at own; done) | skip
    all_goals
      simp [Gathered,h,o,fit,fitG,ages,bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure,read,readThe,MonadReaderOf.read,ReaderT.read,get,getThe,MonadStateOf.get,StateT.get,liftM,monadLift,MonadLift.monadLift]
    all_goals
      (generalize hg : (forIn r.at_ (([] : List Loan),([] : List Nat)) (fun a b => ReaderT.bind (inLoc a.loc) fun q => ReaderT.pure (ForInStep.yield (un b.1 q.1,un b.2 q.2)))) c s = ge; generalize hg2 : (forIn r.at_ (([],[]) : Gathered) (fun a b => ReaderT.bind (inLoc a.loc) fun q => ReaderT.pure (ForInStep.yield (un b.1 q.1,un b.2 q.2)))) c s = ge2; have z : ge = ge2 := hg.symm.trans hg2; subst ge2; cases ge; constructor <;> rfl)
  · have need' : (views c.D r.ty || shares c.D r.ty || fns c.D r.ty) = false := by simpa using need
    simp only [need',ite_false,Bool.false_eq_true]
    cases mv <;> cases root <;> by_cases o : c.D.own r.ty = true <;> first | (simp [o] at own; done) | skip
    all_goals
      simp only [Bool.or_eq_false_iff] at need'
      obtain ⟨⟨n1,n2⟩,n3⟩ := need'
      simp [o,n1,n2,n3,fit,fitG,ages,bind,ReaderT.bind,StateT.bind,read,readThe,MonadReaderOf.read,ReaderT.read,pure,ReaderT.pure,StateT.pure,un]
      rw [show (get : J W) c s = (s,s) from rfl]
      exact ⟨rfl,rfl⟩

/-- A part that is not the whole of a variable: what it may lead to is said where it lies (G, where its type may lead somewhere). -/
theorem open_taken_rule {S : World} {c : Cx} {g : Call} {k : Nat} {d : List Nat} {ρ : Env} {st : St}
    {w : W} {p q : Place} {a : Base.At} {mv : Bool} {t : Ty}
    (known : OpenKnownRead g ρ st p a q (there q true c w).1 t)
    (nonwhole : q.way ≠ []) (own : mv = true ∨ c.D.own t = false)
    (okThere : Ok c (there q true c w).2)
    (ready : (views c.D t || shares c.D t || fns c.D t) = true → OpenCopyMetaReady c g ρ st p q a w)
    (scalar : ∀ v, Fits g.S false g.T v t → ScalarReady t v) :
    OpenTakenRule S c g k d ρ st p a q mv t w := by
  intro h live ok
  obtain ⟨cv,more⟩ := (tri_open_there (m := w.f.more) (p := q) (c := c)).spec w ⟨h.cov,rfl⟩ okThere
  rcases known with stop | ⟨b,s,same,find,fnd⟩
  · rw [stop]; trivial
  rw [find]
  have found := fnd.resolve_right (by simp)
  obtain ⟨v,read,nonnull,hfit⟩ := found.here
  have bare : b.s = none := by cases e : b.s <;> simp_all
  rw [bare] at hfit
  have fit : Fits g.S false g.T v t := hfit.2
  have cv' : AtCore c g ρ s (there q true c w).2.f :=
    ⟨same.cov cv,h.typ.same same,same.tab h.tab,fun p hp => (h.more.same same) p (more.symm.trans hp)⟩
  obtain ⟨state,hmeta⟩ := take_named_eval (mv := mv) found.ty nonwhole own
  have partEq : part (.take q mv) true = take q mv true := rfl
  rw [partEq] at ok
  refine ⟨same,v,read,nonnull,?_⟩
  rw [partEq,state,hmeta]
  rw [state] at ok
  by_cases need : (views c.D t || shares c.D t || fns c.D t) = true
  · obtain ⟨gather,codes⟩ := ready need b s v find read
    simp only [need,ite_true] at ok ⊢
    obtain ⟨fact,said,full⟩ := swapWas_other_said_core cv' found read nonnull fit codes gather ok
    exact ⟨fact.symm ▸ cv',said,fit,scalar v fit,full⟩
  · have need' : (views c.D t || shares c.D t || fns c.D t) = false := by simpa using need
    simp only [need',ite_false,Bool.false_eq_true]
    simp only [Bool.or_eq_false_iff] at need'
    exact ⟨cv',plain_take_said fit nonnull (by rw [h.typ.D]; exact need'.1.1) (by rw [h.typ.D]; exact need'.1.2) (by rw [h.typ.D]; exact need'.2),
      fit,scalar v fit,trivial⟩

/-- A number among parts that are taken out. -/
theorem open_taken_num_rule {S : World} {c : Cx} {g : Call} {k : Nat} {d : List Nat} {ρ : Env} {st : St}
    {w : W} {p q : Place} {a : Base.At} {lo hi : Int} {t dest : Ty}
    (known : OpenKnownRead g ρ st p a q (there q true c w).1 t)
    (numTy : t.int = true) (destTy : dest.int = true ∨ dest = .bool) :
    OpenTakenNum S c g k d ρ st p a q lo hi dest w := by
  intro h live ok
  refine ⟨destTy,?_⟩
  have fact : (part (.num (.cut lo hi (.at_ q))) true c w).2 = (there q true c w).2 := by
    unfold part
    simp [discard,Functor.mapConst,StateT.map,bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure]
    cases there q true c w <;> rfl
  obtain ⟨hc,hm⟩ := (tri_open_there (m := w.f.more) (p := q) (c := c)).spec w ⟨h.cov,rfl⟩ (fact ▸ ok)
  rcases known with stop | ⟨b,s,same,find,hf⟩
  · rw [stop]; trivial
  rw [find]
  obtain ⟨v,hr,_,hfit⟩ := (hf.resolve_right (by simp)).here
  have hs : b.s = none := by cases e : b.s <;> simp_all
  rw [hs] at hfit
  have lies : s.read b = .ok .junk ∨ ∃ n, s.read b = .ok (.int n) := by
    rcases int_fits hfit.2 numTy with e | ⟨n,e⟩
    · exact .inl (e ▸ hr)
    · exact .inr ⟨n,e ▸ hr⟩
  refine ⟨same,lies,?_⟩
  rw [fact]
  exact ⟨same.cov hc,h.typ.same same,same.tab h.tab,fun q hq => h.more.same same q (hm.symm.trans hq)⟩

/-- A copy: what has one owner is none. -/
theorem open_part_copy_rule {S : World} {c : Cx} {g : Call} {k : Nat} {d : List Nat} {ρ : Env} {st : St}
    {w : W} {p q : Place} {a : Base.At} {t : Ty}
    (own : c.D.own t = false) (rule : OpenTakenRule S c g k d ρ st p a q false t w) :
    OpenPartRule S c g k d ρ st p a (.take q false) t w := by
  intro h live _ ok
  have r := rule h live ok
  cases find : st.find ρ (some (p,a)) q with
  | stop => simp [Part.make,find,bind,Got.bind,Safe]
  | bad _ => rw [find] at r; exact r.elim
  | ok bs =>
    obtain ⟨b,s⟩ := bs
    rw [find] at r
    obtain ⟨same,v,read,nonnull,ha,said,fit,scalar,full⟩ := r
    have owned := plain_no_owned fit (by rw [h.typ.D]; exact own)
    have made : Part.make st ρ (some (p,a)) (.take q false) = .ok (v,s.saw b) := by
      simp only [Part.make,find,read,bind,Got.bind]
      cases v <;> simp_all
    rw [made]
    exact ⟨ha.same same_saw,live.same (same.trans same_saw),Ku.Event.same_said same_saw said,fit,scalar,full⟩

theorem open_lend_one_safe {c : Cx} {g : Call} {ρ : Env} {st : St} {K : Option (Place × Base.At)}
    {p : Place} {r : Found} {t : Ty} {b wr : Bool} (ht : TypCore c g ρ st) (find : FindsFrom g ρ st K p r t b) :
    Safe (Part.make st ρ K (.lend p wr .one)) fun _ => True := by
  rcases find with stop | ⟨a,s,hs,hp,fnd⟩
  · simp [Part.make,stop,bind,Got.bind,Safe]
  · obtain ⟨v,hv⟩ := found_read_core (ht.same hs) fnd
    simp [Part.make,hp,hv,bind,Got.bind,Safe]

/-- What is lent: it leads to the part. `as`: to one thing, or as a slice to what is in it. -/
theorem open_part_lend_rule {S : World} {c : Cx} {g : Call} {k : Nat} {d : List Nat} {ρ : Env} {st : St}
    {w : W} {p q : Place} {a : Base.At} {wr b : Bool} {as : View} {u t : Ty}
    (known : FindsFrom g ρ st (some (p,a)) q (find q true c w).1 u b)
    (see : Seeable as b u)
    (shape : Shape.part g.S k t (.lend q wr as) = true) (view : views g.S.D t = true) (scalar : t.int = false ∧ t ≠ .bool)
    (numbers : ∃ ν, numOf ρ st ν ∧ Num.Holds (part (.lend q wr as) true c w).2.f.nums ν) :
    OpenPartRule S c g k d ρ st p a (.lend q wr as) t w := by
  intro h live ask ok
  have jEq : part (.lend q wr as) true = (find q true >>= lendCoreSuffix q wr as) := rfl
  rw [jEq] at ok numbers ⊢
  have tail := tri_lend_suffix_core (c := c) (f := w.f) (p := q) (w := wr) (as := as) (r := (find q true c w).1)
  have okTail : Ok c (lendCoreSuffix q wr as (find q true c w).1 c (find q true c w).2).2 := ok
  have hf := (find_f (c := c) (f := w.f) (p := q) (names := true)).spec w rfl (tail.mono _ okTail)
  obtain ⟨lent,firm,hfull,_,loans⟩ := tail.spec _ hf okTail
  have cov := lent.cov h.cov numbers
  have hm : (lendCoreSuffix q wr as (find q true c w).1 c (find q true c w).2).2.f.more = w.f.more ∨
      (lendCoreSuffix q wr as (find q true c w).1 c (find q true c w).2).2.f.more = none :=
    (tri_lend_more_named (c := c) (m := w.f.more) (p := q) (wr := wr) (as := as)).spec w (.inl rfl) ok
  have safe : Safe (Part.make st ρ (some (p,a)) (.lend q wr as)) fun _ => True := by
    rcases see with rfl | ⟨kind,n,u',see⟩
    · exact open_lend_one_safe h.typ known
    · exact lend_slice_from_safe h.typ known kind ⟨n,u',see⟩
  cases made : Part.make st ρ (some (p,a)) (.lend q wr as) with
  | stop => trivial
  | bad why => rw [made] at safe; exact safe.elim
  | ok vs =>
    obtain ⟨v,s⟩ := vs
    obtain ⟨same,hn,val⟩ := lend_val_from h.typ known see firm hfull loans made
    obtain ⟨U,le,mem,_,fit⟩ := part_keeps live.fine.mem live.fine.env live.fine.glob ask shape made
    have size : U.n = g.T.n := by rw [← mem.size,same.objs,live.fine.mem.size]
    have ul : Objs.le U g.T := ⟨by omega,fun n hn => (le.2 n (by rwa [← size])).symm⟩
    have ref : ∃ o way wr sl born node, v = .ref o way wr sl born node := by
      unfold Part.make at made
      obtain ⟨⟨a,s'⟩,ha,made⟩ := Got.bind_ok made
      obtain ⟨u,hu,made⟩ := Got.bind_ok made
      rcases see with rfl | ⟨(rfl | rfl),_⟩
      · cases made; exact ⟨_,_,_,_,_,_,rfl⟩
      · obtain ⟨sl,hs,made⟩ := Got.bind_ok made; cases made; exact ⟨_,_,_,_,_,_,rfl⟩
      · obtain ⟨sl,hs,made⟩ := Got.bind_ok made; cases made; exact ⟨_,_,_,_,_,_,rfl⟩
    have fit' : Fits g.S false g.T v t := by
      obtain ⟨_,_,_,_,_,_,rfl⟩ := ref
      exact ref_fit_strict (fits_le ul fit)
    have said : Said g ρ st v t (lendCoreSuffix q wr as (find q true c w).1 c (find q true c w).2).1.v :=
      ⟨val,by intro _ hv; rw [view] at hv; cases hv⟩
    have more : More g ρ st (lendCoreSuffix q wr as (find q true c w).1 c (find q true c w).2).2.f := by
      intro z hz
      rcases hm with e | e
      · exact h.more z (e.symm.trans hz)
      · rw [e] at hz; cases hz
    have sr : ScalarReady t v := by
      intro hi _
      rcases hi with hi | hi
      · rw [scalar.1] at hi; cases hi
      · exact scalar.2 hi
    exact ⟨⟨same.cov cov,h.typ.same same,same.tab h.tab,more.same same⟩,live.same same,Ku.Event.same_said same said,fit',sr,hfull⟩

end Ku.Event.Revised
