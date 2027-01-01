import Ku.Kept
import Ku.Lend
import Ku.NumLink
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-! F, put: the exact machine order and the covariance proof of the write suffix. -/

theorem put_machine_anew {pr : Prog} {rest : Rest} {n k i x : Nat}
    {f : Fun} {e : Ev} {p : Place} {ρ : Env} {st : St}
    (hf : pr.funs[k]? = some f) (he : f.evs[i]? = some e)
    (hw : e.what = .put p x) :
    step pr rest n (.ev k i ρ) st = (do
      let (v, s) ← st.hand ρ x (pr.solo k x)
      s.kept pr ρ k p
      let (_, s) ← rest (.vars e.gone ρ) s
      let (a, s) ← s.place ρ p true
      let was := match s.read a with | .ok w => w | _ => .none
      onE rest k e (← (s.loses was).writeAnew e.anew a v) ρ) := by
  rw [step_ev hf he]
  simp only [evE, hw]
  rfl

end Ku.Event
