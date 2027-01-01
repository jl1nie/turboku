import Ku.EventPastSwapOther
import Ku.EventRead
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

end Ku.Event.Revised
