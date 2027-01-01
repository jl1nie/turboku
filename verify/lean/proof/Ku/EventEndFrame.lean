import Ku.EventEnds
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- This operation only changes live bits, not values, locations or arenas. -/
theorem ends_back {ρ : Env} {st : St} {l : List Nat} {i : Nat} {b' : Obj}
    (h : (ρ.ends st l).objs[i]? = some b') :
    ∃ b, st.objs[i]? = some b ∧ b'.arena = b.arena ∧ b'.val = b.val ∧
      (b'.live = true → b.live = true) := by
  rw [(ends_same_kill st ρ l).objs] at h
  simp only [endKill,St.kill,List.getElem?_mapIdx] at h
  cases hb : st.objs[i]? with
  | none => simp [hb] at h
  | some b =>
    simp only [hb,Option.map_some,Option.some.injEq] at h
    split at h <;> cases h
    · exact ⟨b,rfl,rfl,rfl,by simp⟩
    · exact ⟨_,rfl,rfl,rfl,id⟩

theorem ends_keep {ρ : Env} {st : St} {l : List Nat} {i : Nat}
    (h : i ∉ l.filterMap (fun x => ρ.lookup x)) :
    (ρ.ends st l).objs[i]? = st.objs[i]? := by
  rw [(ends_same_kill st ρ l).objs]
  have hh : (l.filterMap (fun x => ρ.lookup x)).contains i = false := by simpa using h
  simp only [endKill,St.kill,List.getElem?_mapIdx,hh,Bool.false_eq_true,ite_false]
  cases st.objs[i]? <;> rfl

end Ku.Event.Revised
