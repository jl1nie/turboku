import Ku.EventTag
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem open_machine {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {p : Place}
    {names : List (Nat × Part)} {apart : Bool}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .open_ p names apart) :
    step pr rest n (.ev k i ρ) st = (do
      let (a, s) ← st.find ρ (knownE st p) p
      St.right pr ρ k p a
      let (s, r) ← names.foldlM (openE p a) (s, ρ)
      let s ← if pr.spent k p names apart then s.spend a else if apart then apartE s a else .ok s
      doneE rest k e s r) := by
  rw [step_ev hf he]
  simp only [evE, hw]

/-- A known discriminant address avoids reevaluating the place. -/
theorem open_known {st : St} {ρ : Env} {p : Place} {a : Base.At}
    (h : st.asked = some (p,a)) :
    st.find ρ (knownE st p) p = .ok (a,st) := by
  simp [knownE, h, St.find, St.at_]

#print axioms open_machine
#print axioms open_known
end Ku.Event
