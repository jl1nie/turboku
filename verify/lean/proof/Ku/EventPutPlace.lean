import Ku.EventPutNestedSuffix
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000

/-- For a path whose last selector is not an element, the put-only
widening of list bounds never takes effect. Earlier indices may include
any/near/var; both executions make the same choice. -/
theorem at_more_same_non_elem {ρ : Env} {st : St} {a : Base.At} {w : List Step}
    (last : ∀ i, w.getLast? ≠ some (.elem i)) :
    st.at_ ρ true a w = st.at_ ρ false a w := by
  induction w generalizing st a with
  | nil => rfl
  | cons x w ih =>
    have tail : ∀ i, w.getLast? ≠ some (.elem i) := by
      intro i hi
      apply last i
      cases w <;> simp_all
    cases x with
    | part j => exact ih tail
    | in_ j k raw => exact ih tail
    | to =>
      simp only [St.at_,bind]
      cases h : st.read a <;> simp only [Got.bind]
      rename_i v
      cases v <;> try rfl
      exact ih tail
    | elem i =>
      have hn : w.isEmpty = false := by
        cases w with
        | nil => exact (last i rfl).elim
        | cons => rfl
      cases i <;> simp only [St.at_,hn,Bool.and_false,Bool.false_eq_true,ite_false,ih tail]

theorem place_more_same_non_elem {ρ : Env} {st : St} {p : Place}
    (last : ∀ i, p.way.getLast? ≠ some (.elem i)) :
    st.place ρ p true = st.place ρ p false := by
  unfold St.place
  cases p.root with
  | glob o => exact at_more_same_non_elem last
  | var x =>
    simp only [bind]
    cases e : ρ.obj x <;> simp only [Got.bind]
    exact at_more_same_non_elem last

#print axioms at_more_same_non_elem
#print axioms place_more_same_non_elem
end Ku.Event.Revised
