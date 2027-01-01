import Ku.EventReached
namespace Ku.Cover
open Ku.Base Ku.Judge
set_option autoImplicit true
set_option maxHeartbeats 1000000

/-- The actual argument list checked while the named closure runs.
Its own value is excluded, and the pre-existing held values stay held. -/
def meanwhileEnter (args : List Judge.Got) (j : Nat) (w : W) : W :=
  { w with gives := w.gives ++ [(j, [])], held := w.held ++ (args.filter fun b => !b.v.codes.contains j).map (·.v), running := some j }

def meanwhileRun (c : Cx) (args : List Judge.Got) (to : List Loan) (j : Nat) (w : W) : W :=
  let ran := (calls j [] false to c (meanwhileEnter args j w)).2
  let restored : W := { ran with held := w.held, running := .none }
  if (c.t.sums.getD j {}).mark.isSome then
    { restored with f := { restored.f with marks := restored.f.marks.eraseP (·.var == 1000000) } }
  else restored

/-- No abstraction of the call itself is used: this is the actual
state returned by Judge.meanwhile. The call is run with meanwhileEnter. -/
theorem meanwhile_run_eq (c : Cx) (args : List Judge.Got) (to : List Loan) (j : Nat) (w : W) :
    (meanwhile args to j c w).2 = meanwhileRun c args to j w := by
  unfold meanwhile meanwhileRun
  simp only [bind,ReaderT.bind,StateT.bind,read,readThe,MonadReaderOf.read,ReaderT.read,get,getThe,MonadStateOf.get,StateT.get,modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,liftM,monadLift,MonadLift.monadLift,pure,ReaderT.pure,StateT.pure,discard,Functor.mapConst,Functor.map,StateT.map,Function.const,upd]
  dsimp [StateT.map,StateT.modifyGet,ReaderT.pure,StateT.pure]
  generalize he : calls j [] false to c (meanwhileEnter args j w) = ran
  unfold meanwhileEnter at he
  rw [he]
  cases ran
  by_cases h : (c.t.sums.getD j {}).mark.isSome = true <;> simp only [h,ite_true,ite_false,StateT.modifyGet,ReaderT.pure,StateT.pure] <;> rfl

theorem meanwhile_has_held {args : List Judge.Got} {j : Nat} {w : W} {v : VF}
    (hv : v ∈ w.held) : v ∈ (meanwhileEnter args j w).held := by
  exact List.mem_append_left _ hv

theorem meanwhile_has_arg {args : List Judge.Got} {j : Nat} {w : W} {a : Judge.Got}
    (ha : a ∈ args) (notOwn : j ∉ a.v.codes) : a.v ∈ (meanwhileEnter args j w).held := by
  apply List.mem_append_right
  apply List.mem_map.mpr
  exact ⟨a,List.mem_filter.mpr ⟨ha,by simpa using notOwn⟩,rfl⟩

/-- The temporary protection of arguments lasts through the calls
computation, and the enclosing held list is restored on return. -/
theorem meanwhile_restores (c : Cx) (args : List Judge.Got) (to : List Loan) (j : Nat) (w : W) :
    (meanwhile args to j c w).2.held = w.held := by
  rw [meanwhile_run_eq]
  unfold meanwhileRun
  split <;> rfl

/-- Restoring the held list and removing the temporary result mark do
not hide a rejected call. The accepted actual call is the one from the
state carrying the additional arguments. -/
theorem meanwhile_call_ok {c : Cx} {args : List Judge.Got} {to : List Loan} {j : Nat} {w : W}
    (ok : Ok c (meanwhile args to j c w).2) :
    Ok c (calls j [] false to c (meanwhileEnter args j w)).2 := by
  rw [meanwhile_run_eq] at ok
  unfold meanwhileRun at ok
  split at ok <;> exact ok

/-- At any actual holders check whose held list still contains the
entry arguments, success establishes the checked reachability property
for each of the other arguments. G must propagate the list through calls. -/
theorem meanwhile_arg_checked {c : Cx} {args : List Judge.Got} {j : Nat} {w s : W}
    {a : Judge.Got} {q : Loan} {how : Hit}
    (arg : a ∈ args) (notOwn : j ∉ a.v.codes)
    (kept : ∀ v ∈ (meanwhileEnter args j w).held, v ∈ s.held)
    (ok : Ok c (holders q how c s).2) : HolderChecked c s q how a.v := by
  have h := (tri_holders_checked (c := c) (q := q) (how := how) (P := fun t => t = s)).spec s rfl ok
  have mem := kept a.v (meanwhile_has_arg arg notOwn)
  have hmem : a.v ∈ (holders q how c s).2.held := by rw [h.1]; exact mem
  have checked := h.2 a.v hmem
  rw [h.1] at checked
  exact checked

#print axioms meanwhile_arg_checked
#print axioms meanwhile_run_eq
#print axioms meanwhile_has_held
#print axioms meanwhile_has_arg
#print axioms meanwhile_restores
#print axioms meanwhile_call_ok
end Ku.Cover
