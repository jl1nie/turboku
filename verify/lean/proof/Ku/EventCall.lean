import Ku.EventDef
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem call_machine {pr : Prog} {rest : Rest} {n k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {f : Who} {args : List Nat}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .call x f args) :
    step pr rest n (.ev k i ρ) st = (do
      let (l, s) ← args.foldlM (argE (pr.solo k) ρ) (([] : List Val), st)
      let (j, vars) ← whoE s ρ f
      let (v, s) ← rest (.call j l vars) s
      let (s, r) ← Base.set s ρ x v
      doneE rest k e s r) := by
  rw [step_ev hf he]
  simp only [evE, hw]

theorem who_direct {st : St} {ρ : Env} {j : Nat} :
    whoE st ρ (.fn j) = .ok (j, []) := rfl

theorem who_value {st : St} {ρ : Env} {x j : Nat} {vars : List (Nat × Nat)}
    (h : st.var ρ x = .ok (.code j vars)) :
    whoE st ρ (.val x) = .ok (j, vars) := by
  simp [whoE, h, bind, Got.bind]

#print axioms call_machine
#print axioms who_direct
#print axioms who_value
end Ku.Event
