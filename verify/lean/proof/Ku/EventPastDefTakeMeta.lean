import Ku.EventPastDefTakePlain
import Ku.EventPastSwapOther
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2500000

/-- A projected non-owner copy with metadata runs the same actual
inLoc gathering loop as the non-whole swap read. The fields of Got
used by the fact may be different, so equate only W and v. -/
theorem take_copy_gather_eq {c : Cx} {w : W} {p : Place}
    (nonwhole : ∀ x, p ≠ ⟨.var x,[]⟩)
    (noOwn : c.D.own (there p false c w).1.ty = false)
    (metaReady : (views c.D (there p false c w).1.ty || shares c.D (there p false c w).1.ty || fns c.D (there p false c w).1.ty) = true) :
    let r := (there p false c w).1
    let w' := (there p false c w).2
    (take p false false c w).2 = (swapWasOtherJ r c w').2 ∧
      (take p false false c w).1.v = (swapWasOtherJ r c w').1.v := by
  unfold take swapWasOtherJ gatherJ gatherStep swapWasRaw swapWasLoans isOwned ofD
  simp only [bind,ReaderT.bind,StateT.bind,read,readThe,MonadReaderOf.read,ReaderT.read,
    pure,ReaderT.pure,StateT.pure]
  generalize he : there p false c w = result at noOwn metaReady ⊢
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


/-- A selected projected read carries precisely the conditions needed
by E's real metadata gather. G/I may derive this from the concrete
source/loan path (in particular OutRenewReady before a reset). -/
def TakeMetaReady (c : Cx) (g : Call) (ρ : Env) (st : St) (p : Place) (w : W) : Prop :=
  ∀ a s v, readP st ρ p = .ok (a,s,v) →
    let r := (there p false c w).1
    let w' := (there p false c w).2
    SwapGatherReady g ρ s w'.f r a v ∧ SwapOldCodes g ρ s v (gatherJ r.at_ ([],[]) c w').1

theorem part_take_meta_core {P : Place → Prop} {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {w : W} {d : List Nat} {p : Place} {t : Ty}
    {l : List (Val × Ty × VF)} {extra ptr : Bool}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d) (carry : Carried g ρ st l)
    (hT : ThereCoreFor c g ρ P) (hp : P p) (type : ReadType c g ρ p t false)
    (nonwhole : ∀ x, p ≠ ⟨.var x,[]⟩) (noOwn : c.D.own t = false)
    (metaReady : (views c.D t || shares c.D t || fns c.D t) = true)
    (ready : TakeMetaReady c g ρ st p w)
    (okThere : Ok c (there p false c w).2) (ok : Ok c (defPartJ extra ptr (.take p false) c w).2) :
    Safe ((Part.take p false).make st ρ none) fun (v,s) =>
      AtCore c g ρ s (defPartJ extra ptr (.take p false) c w).2.f ∧ Live S g k ρ s d ∧
        Carried g ρ s (l ++ [(v,t,(defPartJ extra ptr (.take p false) c w).1.v)]) := by
  obtain ⟨root,ty,idx⟩ := type
  obtain ⟨cv,hfind⟩ := (hT h.tab h.typ root ty idx hp).spec w h.cov okThere
  have more := (tri_there_more (c := c) (p := p) (m := w.f.more)).spec w rfl okThere
  rcases hfind with stop | ⟨a,s,same,place,fnd⟩
  · simp [Part.make,St.find,stop,bind,Got.bind,Safe]
  · rcases fnd with found | ⟨bad,_⟩
    · obtain ⟨v,read,nonnull,hfit⟩ := found.here
      have bare : a.s = none := by cases e : a.s <;> simp_all
      rw [bare] at hfit
      have fit : Fits g.S false g.T v t := hfit.2
      have cv' : AtCore c g ρ s (there p false c w).2.f := ⟨same.cov cv,h.typ.same same,same.tab h.tab,fun p hp => (h.more.same same) p (more.symm.trans hp)⟩
      have actual : readP st ρ p = .ok (a,s,v) := by simp [readP,place,read,bind,Got.bind,pure]
      obtain ⟨gather,codes⟩ := ready a s v actual
      have ht : (there p false c w).1.ty = t := found.ty
      obtain ⟨state,hmeta⟩ := take_copy_gather_eq nonwhole (ht.symm ▸ noOwn) (ht.symm ▸ metaReady)
      have defEq : defPartJ extra ptr (.take p false) = take p false false := rfl
      rw [defEq,state] at ok
      obtain ⟨fact,said,full⟩ := swapWas_other_said_core cv' found read nonnull fit codes gather ok
      have own := plain_no_owned fit (by rw [h.typ.D]; exact noOwn)
      rw [part_take_copy_machine place read nonnull (by simp [own]),defEq,state,hmeta]
      have sameAll : Same st (s.saw a) := same.trans same_saw
      have hc : AtCore c g ρ s (swapWasOtherJ (there p false c w).1 c (there p false c w).2).2.f := fact.symm ▸ cv'
      exact ⟨hc.same same_saw,live.same sameAll,carried_append (carry.same sameAll) fit (Ku.Event.same_said same_saw said) full⟩
    · cases bad

theorem dead_core_part_take_meta_rule {P : Place → Prop} {S : World} {c : Cx} {k : Nat} {ρ : Env} {w : W} {d : List Nat}
    {p : Place} {t : Ty} {extra ptr : Bool} {prior : List Judge.Got}
    (hP : P p)
    (types : ∀ g st, AtCore c g ρ st w.f → Live S g k ρ st d → ThereCoreFor c g ρ P ∧ ReadType c g ρ p t false ∧ TakeMetaReady c g ρ st p w)
    (nonwhole : ∀ x, p ≠ ⟨.var x,[]⟩) (noOwn : c.D.own t = false)
    (metaReady : (views c.D t || shares c.D t || fns c.D t) = true)
    (okThere : Ok c (there p false c w).2) :
    DeadCorePartRule S c k extra ptr ρ (.take p false) t d w prior := by
  intro g st l plan h live carry ok
  obtain ⟨hT,ty,ready⟩ := types g st h live
  exact (part_take_meta_core h live carry hT hP ty nonwhole noOwn metaReady ready okThere ok).map fun (v,s) ⟨ha,hl,hc⟩ =>
    ⟨g,Grown.refl _,ha,hl,hc⟩

#print axioms take_copy_gather_eq
#print axioms part_take_meta_core
#print axioms dead_core_part_take_meta_rule
end Ku.Event.Revised
