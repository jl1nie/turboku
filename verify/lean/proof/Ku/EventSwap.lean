import Ku.EventPut
/-! F, swap: the old value must be present before either write. -/
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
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

theorem swap_machine {pr : Prog} {rest : Rest} {n k i old x : Nat}
    {f : Fun} {e : Ev} {p : Place} {ρ : Env} {st : St}
    (hf : pr.funs[k]? = some f) (he : f.evs[i]? = some e)
    (hw : e.what = .swap old p x)
    (fresh : e.anew = false) :
    step pr rest n (.ev k i ρ) st = (do
      let (v, s) ← st.hand ρ x (pr.solo k x)
      let (a, s) ← s.place ρ p
      let was ← s.read a
      if was.isNone then .bad .empty
      let (s, r) ← Base.set (← s.write a v) ρ old was
      doneE rest k e s r) := by
  rw [step_ev hf he]
  simp only [evE, hw, fresh, writeAnew_no]

/-- The old value of swap comes from the same place as the judge found.
For a non-bare place, Found' contains precisely the needed successful read
and non-none fact (not just a successful address calculation). -/
theorem swap_old {g : Call} {ρ : Env} {st : St} {a : Base.At}
    {r : Found} {t : Ty} (h : Found' g ρ st a r t false) :
    ∃ v, st.read a = .ok v ∧ v.isNone = false := by
  obtain ⟨v, hr, hn, _⟩ := h.here
  refine ⟨v, hr, ?_⟩
  cases v <;> simp_all [Val.isNone]

#print axioms swap_machine
#print axioms swap_old
end Ku.Event
