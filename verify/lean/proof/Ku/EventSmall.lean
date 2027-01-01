import Ku.Runs
import Ku.Steps
namespace Ku.Event.Revised
open Ku.Base Ku.Cover
set_option autoImplicit true

theorem write_small {st s : St} (h : st.write a v = .ok s) : s.small = st.small := by
  simp only [St.write,bind] at h
  obtain ⟨_,_,h⟩ := Got.bind_ok h
  obtain ⟨_,_,h⟩ := Got.bind_ok h
  cases h
  rfl

theorem ends_small (st : St) (ρ : Env) (l : List Nat) : (ρ.ends st l).small = st.small := by
  unfold Env.ends
  have go (l : List Nat) (s : St) :
      (l.foldl (fun st o => match st.objs[o]? with
        | some b => if b.live then st.loses b.val else st
        | none => st) s).small = s.small := by
    induction l generalizing s with
    | nil => rfl
    | cons a l ih =>
      simp only [List.foldl_cons,ih]
      split
      · split
        · exact same_loses.small
        · rfl
      · rfl
  exact go _ _

end Ku.Event.Revised
