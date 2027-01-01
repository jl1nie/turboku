import Ku.EventPastDefTakeMeta
import Ku.EventPastOpenCached
import Ku.EventAssignGrow
import Ku.EventNicheMatch
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 3000000

theorem take_copy_gather_names_eq {c : Cx} {w : W} {p : Place} {names : Bool}
    (nonwhole : ∀ x, p ≠ ⟨.var x,[]⟩)
    (noOwn : c.D.own (there p names c w).1.ty = false)
    (metaReady : (views c.D (there p names c w).1.ty || shares c.D (there p names c w).1.ty || fns c.D (there p names c w).1.ty) = true) :
    let r := (there p names c w).1
    let w' := (there p names c w).2
    (take p false names c w).2 = (swapWasOtherJ r c w').2 ∧
      (take p false names c w).1.v = (swapWasOtherJ r c w').1.v := by
  unfold take swapWasOtherJ gatherJ gatherStep swapWasRaw swapWasLoans isOwned ofD
  simp only [bind,ReaderT.bind,StateT.bind,read,readThe,MonadReaderOf.read,ReaderT.read,
    pure,ReaderT.pure,StateT.pure]
  generalize he : there p names c w = result at noOwn metaReady ⊢
  obtain ⟨r,s⟩ := result
  dsimp only at noOwn metaReady ⊢
  simp only [metaReady,ite_true,noOwn,Bool.false_eq_true,Bool.false_and,ite_false,
    bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure]
  cases p with
  | mk root way =>
    cases root with
    | var x => cases way with
      | nil => exact (nonwhole x rfl).elim
      | cons a tl =>
        by_cases h : shares c.D r.ty = true <;> simp [Gathered,h,noOwn,fit,fitG,ages,bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure,read,readThe,MonadReaderOf.read,ReaderT.read,get,getThe,MonadStateOf.get,StateT.get,liftM,monadLift,MonadLift.monadLift] <;> (generalize hg : (forIn r.at_ (([] : List Loan),([] : List Nat)) (fun a b => ReaderT.bind (inLoc a.loc) fun q => ReaderT.pure (ForInStep.yield (un b.1 q.1,un b.2 q.2)))) c s = ge; generalize hg2 : (forIn r.at_ (([],[]) : Gathered) (fun a b => ReaderT.bind (inLoc a.loc) fun q => ReaderT.pure (ForInStep.yield (un b.1 q.1,un b.2 q.2)))) c s = ge2; have z : ge = ge2 := hg.symm.trans hg2; subst ge2; cases ge; constructor <;> rfl)
    | glob x =>
      cases way <;> by_cases h : shares c.D r.ty = true <;> simp [Gathered,h,noOwn,fit,fitG,ages,bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure,read,readThe,MonadReaderOf.read,ReaderT.read,get,getThe,MonadStateOf.get,StateT.get,liftM,monadLift,MonadLift.monadLift] <;> (generalize hg : (forIn r.at_ (([] : List Loan),([] : List Nat)) (fun a b => ReaderT.bind (inLoc a.loc) fun q => ReaderT.pure (ForInStep.yield (un b.1 q.1,un b.2 q.2)))) c s = ge; generalize hg2 : (forIn r.at_ (([],[]) : Gathered) (fun a b => ReaderT.bind (inLoc a.loc) fun q => ReaderT.pure (ForInStep.yield (un b.1 q.1,un b.2 q.2)))) c s = ge2; have z : ge = ge2 := hg.symm.trans hg2; subst ge2; cases ge; constructor <;> rfl)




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

/-- Active niche open takes a real copy of the selected enum field.
No nullable Shared is introduced, and no second root lookup/coin is
performed. The actual Judge names=true gather retains the value's
Said metadata. -/
theorem open_named_copy_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {p q : Place} {a : Base.At} {d : List Nat} {t : Ty}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (known : OpenKnownRead g ρ st p a q (there q true c w).1 t)
    (nonwhole : ∀ x, q ≠ ⟨.var x,[]⟩)
    (noOwn : c.D.own t = false)
    (metaReady : (views c.D t || shares c.D t || fns c.D t) = true)
    (ready : OpenCopyMetaReady c g ρ st p q a w)
    (okThere : Ok c (there q true c w).2)
    (ok : Ok c (part (.take q false) true c w).2) :
    Safe (Part.make st ρ (some (p,a)) (.take q false)) fun (v,s) =>
      AtCore c g ρ s (part (.take q false) true c w).2.f ∧ Live S g k ρ s d ∧
      Said g ρ s v t (part (.take q false) true c w).1.v ∧
      Fits g.S false g.T v t ∧ (part (.take q false) true c w).1.v.has = .full := by
  obtain ⟨cv,more⟩ := (tri_open_there (m := w.f.more) (p := q) (c := c)).spec w ⟨h.cov,rfl⟩ okThere
  rcases known with stop | ⟨b,s,same,find,fnd⟩
  · simp [Part.make,stop,bind,Got.bind,Safe]
  · rcases fnd with found | ⟨bad,_⟩
    · obtain ⟨v,read,nonnull,hfit⟩ := found.here
      have bare : b.s = none := by cases e : b.s <;> simp_all
      rw [bare] at hfit
      have fit : Fits g.S false g.T v t := hfit.2
      have cv' : AtCore c g ρ s (there q true c w).2.f :=
        ⟨same.cov cv,h.typ.same same,same.tab h.tab,fun p hp => (h.more.same same) p (more.symm.trans hp)⟩
      obtain ⟨gather,codes⟩ := ready b s v find read
      have ht : (there q true c w).1.ty = t := found.ty
      obtain ⟨state,hmeta⟩ := take_copy_gather_names_eq nonwhole (ht.symm ▸ noOwn) (ht.symm ▸ metaReady)
      have partEq : part (.take q false) true = take q false true := rfl
      rw [partEq,state] at ok
      obtain ⟨fact,said,full⟩ := swapWas_other_said_core cv' found read nonnull fit codes gather ok
      have own := plain_no_owned fit (by rw [h.typ.D]; exact noOwn)
      have made : Part.make st ρ (some (p,a)) (.take q false) = .ok (v,s.saw b) := by
        simp only [Part.make,find,read,bind,Got.bind]
        cases v <;> simp_all
      rw [made,partEq,state,hmeta]
      have sameAll : Same st (s.saw b) := same.trans same_saw
      have hc : AtCore c g ρ s (swapWasOtherJ (there q true c w).1 c (there q true c w).2).2.f := fact.symm ▸ cv'
      exact ⟨hc.same same_saw,live.same sameAll,Ku.Event.same_said same_saw said,fit,full⟩
    · cases bad

theorem open_single_copy_machine {pr : Prog} {rest : Rest} {n k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {p q : Place}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .open_ p [(x,.take q false)] false) :
    step pr rest n (.ev k i ρ) st = (do
      let (a,s) ← st.find ρ (knownE st p) p
      St.right pr ρ k p a
      let (v,s) ← (Part.take q false).make s ρ (some (p,a))
      let (s,r) ← Base.set s ρ x v
      doneE rest k e s r) := by
  rw [open_machine hf he hw]
  have spent : pr.spent k p [(x,.take q false)] false = false := by
    cases p with | mk root way => cases root <;> cases way <;> simp [Prog.spent]
  simp only [spent,Bool.false_eq_true,ite_false,List.foldlM_cons,List.foldlM_nil,openE,bind,Got.bind,pure]
  cases hfind : st.find ρ (knownE st p) p with
  | stop => rfl
  | bad why => rfl
  | ok pair =>
    obtain ⟨a,s⟩ := pair
    simp only [Prod.fst,Prod.snd]
    cases hright : St.right pr ρ k p a with
    | stop => rfl
    | bad why => rfl
    | ok u =>
      cases hpart : (Part.take q false).make s ρ (some (p,a)) with
      | stop => rfl
      | bad why => rfl
      | ok pair =>
        obtain ⟨v,s⟩ := pair
        simp only [Prod.fst,Prod.snd]
        cases hset : Base.set s ρ x v <;> rfl


theorem cached_append_find (st : St) (ρ : Env) (p : Place) (a : Base.At) (s : Step) :
    st.find ρ (some (p,a)) {p with way := p.way ++ [s]} = st.at_ ρ false a [s] := by
  simp [St.find]

theorem cached_append_singleton_variant {c : Cx} {g : Call} {ρ : Env} {st : St}
    {w : W} {p : Place} {a : Base.At} {tag : Nat} {ls : List Loc}
    (h : AtCore c g ρ st w.f) (fact : w.f.asked = some (p,[tag],ls))
    (cache : st.asked = some (p,a)) :
    ∃ l, st.read a = .ok (.alt tag l) ∧
      st.find ρ (some (p,a)) {p with way := p.way ++ [.in_ tag 0 none]} =
        st.at_ ρ false a [.in_ tag 0 none] := by
  obtain ⟨l,read⟩ := cached_single_tag_core h fact cache
  exact ⟨l,read,cached_append_find _ _ _ _ _⟩

#print axioms open_single_copy_machine
#print axioms cached_append_find
#print axioms cached_append_singleton_variant
#print axioms take_copy_gather_names_eq
#print axioms open_named_copy_core
end Ku.Event.Revised
