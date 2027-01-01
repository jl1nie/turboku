import Ku.EventPutPlace
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000

/-- With a nonempty suffix, the put flag is visible only in that suffix.
This is valid even for random prefix indices. -/
theorem at_put_append {st : St} {ρ : Env} {a : Base.At} {w r : List Step}
    (nonempty : r ≠ []) :
    st.at_ ρ true a (w ++ r) =
      (st.at_ ρ false a w).bind (fun (a,s) => s.at_ ρ true a r) := by
  induction w generalizing st a with
  | nil => rfl
  | cons x w ih =>
    have hn : (w ++ r).isEmpty = false := by
      cases w with
      | nil => cases r <;> simp_all
      | cons => rfl
    have branch : ∀ {cond : Prop} [Decidable cond] {a' : Base.At} {sure : Bool} {s : St},
        (if cond then s.at_ ρ true a' (w ++ r) else if sure then .bad .outside else .stop) =
        (if cond then s.at_ ρ false a' w else if sure then .bad .outside else .stop).bind
          (fun (a,s) => s.at_ ρ true a r) := by
      intro cond _ a' sure s
      by_cases hc : cond
      · rw [ite_eq_left hc,ite_eq_left hc]; exact ih
      · rw [ite_eq_right hc,ite_eq_right hc]; cases sure <;> rfl
    have last : ∀ {cond : Prop} [Decidable cond] {a' : Base.At} {s : St},
        (if cond then s.at_ ρ true a' (w ++ r) else .stop) =
        (if cond then s.at_ ρ false a' w else .stop).bind (fun (a,s) => s.at_ ρ true a r) :=
      by intro cond inst a0 s0; exact branch (sure := false)
    cases x with
    | part j => exact ih
    | in_ j k raw => exact ih
    | to =>
      simp only [List.cons_append,St.at_,bind]
      cases h : st.read a <;> simp only [Got.bind]
      rename_i v
      cases v <;> try rfl
      exact ih
    | elem i =>
      cases i with
      | near =>
        simp only [List.cons_append,St.at_,bind]
        split
        · cases h : st.read {o := a.o,way := a.way.dropLast} <;> simp only [Got.bind]
          rename_i v
          cases hc : count v <;> simp only [Got.bind]
          split
          · rfl
          · exact ih
        · exact ih
      | var x sure =>
        simp only [List.cons_append,St.at_,bind,hn,Bool.and_false,Bool.false_and,Bool.false_eq_true,ite_false]
        cases h : st.read a <;> simp only [Got.bind]
        rename_i v
        cases hs : a.s
        all_goals try (cases hc : count v <;> try rfl)
        all_goals try dsimp only
        all_goals cases hvar : st.var ρ x <;> try rfl
        all_goals try dsimp only
        all_goals
          rename_i v'
          cases hnum : st.num v' <;> try rfl
          try dsimp only
          exact branch
      | any =>
        simp only [List.cons_append,St.at_,bind,hn,Bool.and_false,Bool.false_and,Bool.false_eq_true,ite_false]
        cases h : st.read a <;> simp only [Got.bind]
        rename_i v
        cases hs : a.s
        all_goals try (cases hc : count v <;> try rfl)
        all_goals try dsimp only
        all_goals split <;> try rfl
        all_goals first | rfl | exact ih | (split <;> first | rfl | exact ih)
      | _ =>
        all_goals
          simp only [List.cons_append,St.at_,bind,hn,Bool.and_false,Bool.false_and,Bool.false_eq_true,ite_false]
          cases h : st.read a <;> simp only [Got.bind]
          rename_i v
          cases hs : a.s
        all_goals try (cases hc : count v <;> try rfl)
        all_goals try dsimp only
        all_goals try exact branch
        all_goals try (cases v <;> try dsimp only <;> try rfl <;> exact last)
        all_goals exact last

theorem place_put_append {st : St} {ρ : Env} {p : Place} {r : List Step} (nonempty : r ≠ []) :
    st.place ρ {p with way := p.way ++ r} true =
      (st.place ρ p false).bind (fun (a,s) => s.at_ ρ true a r) := by
  cases p with
  | mk root way =>
    cases root with
    | glob o => exact at_put_append nonempty
    | var x =>
      simp only [St.place,bind]
      cases h : ρ.obj x <;> simp only [Got.bind]
      exact at_put_append nonempty

#print axioms at_put_append
#print axioms place_put_append
end Ku.Event.Revised
