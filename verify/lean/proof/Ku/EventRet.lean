import Ku.EventEnd
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem ret_machine {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {x : Option Nat}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .ret x) :
    step pr rest n (.ev k i ρ) st = (do
      let (v, s) ← match x with | some x => st.hand ρ x (pr.solo k x) | _ => .ok (.int 0, st)
      let (_, s) ← rest (.vars e.gone ρ) s
      .ok (v, ρ.ends s fn.mine)) := by
  rw [step_ev hf he]
  simp only [evE, hw, hf, Option.elim]
  rfl

/-- No returned variable: no value needs to be moved out before cleanup. -/
theorem ret_none_machine {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .ret none) :
    step pr rest n (.ev k i ρ) st = (do
      let (_, s) ← rest (.vars e.gone ρ) st
      .ok (.int 0, ρ.ends s fn.mine)) := by
  rw [ret_machine hf he hw]
  rfl

#print axioms ret_machine
#print axioms ret_none_machine
end Ku.Event
