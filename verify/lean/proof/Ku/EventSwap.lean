import Ku.Kept
import Ku.Lend
import Ku.NumLink
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-! F, swap: the old value must be present before either write. -/

theorem swap_machine_anew {pr : Prog} {rest : Rest} {n k i old x : Nat}
    {f : Fun} {e : Ev} {p : Place} {ρ : Env} {st : St}
    (hf : pr.funs[k]? = some f) (he : f.evs[i]? = some e)
    (hw : e.what = .swap old p x) :
    step pr rest n (.ev k i ρ) st = (do
      let (v, s) ← st.hand ρ x (pr.solo k x)
      let (a, s) ← s.place ρ p
      let was ← s.read a
      if was.isNone then .bad .empty
      let (s, r) ← Base.set (← s.writeAnew e.anew a v) ρ old was
      doneE rest k e s r) := by
  rw [step_ev hf he]
  simp only [evE, hw]

end Ku.Event
