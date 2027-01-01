import Ku.EventTypeKeep
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem judge_new_fact {c : Cx} {w : W} :
    let w' := (part .new false c w).2
    w'.f = {w.f with marks := w'.f.marks} ∧
    (part .new false c w).1.v = {has := .full,loans := [loan .node true]} := by
  constructor <;> rfl

theorem new_part_at {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    (h : At c g ρ st w.f) (bound : NewBoundary g ρ st)
    (kind : (g.T st.objs.length).node = true) (oldRefs : OldRefBounds st)
    (aside : Aside g ρ (pendingSt st) (part .new false c w).2.f) :
    At c g ρ (pendingSt st) (part .new false c w).2.f := by
  have eq := (judge_new_fact (c := c) (w := w)).1
  -- Mark updates from the actual Judge classes call are carried by Aside.
  have hcov : Cov g ρ (pendingSt st) (part .new false c w).2.f := by
    rw [eq] at aside ⊢
    exact pending_alloc_cov_marks h.cov bound aside
  exact ⟨hcov,pending_alloc_typ h.typ bound kind oldRefs,pending_alloc_tab h.tab bound⟩

end Ku.Event.Revised

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def newDefTail (c : Cx) (x : Nat) (w : W) : W :=
  ((do
      if x < c.f.names.size then says x none else upd fun f => {f with lit := none} : J Unit) c w).2

def newDefGets (c : Cx) (x : Nat) (w : W) : W :=
  (gets x (part .new false c w).1 c (part .new false c w).2).2

theorem new_def_after {c : Cx} {i : Nat} {w : W} {e : Ev} {x : Nat}
    (hj : (c.f.evs.getD i default).what = .def_ x .same [.new])
    (gone : c.f.gone.map (·.getD i []) = some e.gone) :
    judgeAfter c i w = (cleanJ e.gone c (newDefTail c x (newDefGets c x (reset w i)))).2 := by
  unfold judgeAfter newDefTail newDefGets reset
  rw [gone]
  unfold Ku.Judge.does
  rw [hj]
  simp [List.mapM_cons,allMarks,Ku.Judge.ty,bind,ReaderT.bind,StateT.bind,read,readThe,get,getThe,
    modify,modifyGet,MonadStateOf.get,MonadReaderOf.read,liftM,monadLift,MonadLift.monadLift,pure,cleanJ]
  dsimp [ReaderT.run,StateT.run,ReaderT.bind,StateT.bind,ReaderT.pure,StateT.pure,pure,bind,StateT.get]
  have read_eq : ∀ z, (ReaderT.read : J Cx) c z = (c,z) := fun _ => rfl
  simp only [read_eq]
  generalize hg : part .new false c {w with gone := [],ends := false,now := i} = res
  obtain ⟨a,z⟩ := res
  simp only [List.foldl_nil]
  generalize hg' : gets x a c z = res'
  obtain ⟨b,z'⟩ := res'
  by_cases hx : x < c.f.names.size
  all_goals simp only [hx,ite_true,ite_false,ReaderT.bind,StateT.bind,ReaderT.pure,StateT.pure,pure,bind]
  all_goals try rfl
  all_goals split <;> rfl

theorem new_def_machine {pr : Prog} {rest : Rest} {fuel k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .def_ x .same [.new]) :
    step pr rest fuel (.ev k i ρ) st =
      (Base.set (pendingSt st) ρ x (pendingVal st)).bind
        (fun (s,r) => doneE rest k e s r) := by
  rw [step_ev hf he]
  simp only [evE,hw,makes,Part.make,built,bind,Got.bind,pendingSt,pendingVal]

#print axioms judge_new_fact
#print axioms new_part_at
#print axioms new_def_after
#print axioms new_def_machine
end Ku.Event.Revised
