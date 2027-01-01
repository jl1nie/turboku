import Ku.EventPutElement

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem put_elem_same {st : St} {ρ : Env} {a : Base.At} {i : Idx} {v : Val}
    (read : st.read a = .ok v) (plain : a.s.isSome = true ∨ ∀ l n, v ≠ .list l n) :
    st.at_ ρ true a [.elem i] = st.at_ ρ false a [.elem i] := by
  rcases plain with hs | hv
  · cases h : a.s with
    | none => simp [h] at hs
    | some s => cases i <;> simp only [St.at_,read,h,bind,Got.bind]
  · cases v <;> first | exact (hv _ _ rfl).elim | (cases h : a.s <;> cases i <;> simp only [St.at_,read,h,bind,Got.bind])

/-- The last ordinary element of any well-typed array/list/slice.
For a non-bare list the more flag permits one more slot, which is
handled explicitly. Bare and array cases use the existing E lemma. -/
theorem put_elem_here {S : World} {T : Objs} {st : St} {ρ : Env} {a : Base.At}
    {i : Idx} {t u : Ty} {bare : Bool}
    (h : Here S T st a t bare)
    (ty : stepTy S.D (t,bare) (.elem i) = some (u,false))
    (hi : IdxOk st ρ i) (notNear : i ≠ .near) :
    Safe (st.at_ ρ true a [.elem i]) fun (b,s) =>
      Same st s ∧ ∃ k, b = {a with way := a.way ++ [.idx k],s := Option.none} ∧
        tyAt S.D (T b.o).ty b.way = some u ∧ ∃ v, s.read b = .ok v := by
  have fromOld (eq : st.at_ ρ true a [.elem i] = st.at_ ρ false a [.elem i]) :
      Safe (st.at_ ρ true a [.elem i]) fun (b,s) =>
      Same st s ∧ ∃ k, b = {a with way := a.way ++ [.idx k],s := Option.none} ∧
        tyAt S.D (T b.o).ty b.way = some u ∧ ∃ v, s.read b = .ok v := by
    have old := goes_elem (r := []) h ty hi notNear
    rw [eq]
    rcases old with stop | ⟨b,s,hs,he,⟨k,hk⟩,here⟩
    · rw [stop]; trivial
    · rw [he]; change _ ∧ _
      exact ⟨hs,k,hk,here_ty here,by obtain ⟨v,h,_,_⟩ := here; exact ⟨v,h⟩⟩
  obtain ⟨v,hr,notnone,hfit⟩ := h
  cases bare with
  | true =>
    apply fromOld (put_elem_same hr (.inl ?_))
    cases ha : a.s <;> simp_all
  | false =>
    have ht : ∃ n, t = .arr n u ∨ t = .list n u := by
      cases t <;> cases i <;> simp_all [stepTy,IdxOk]
    obtain ⟨n,rfl | rfl⟩ := ht
    all_goals cases he : a.s
    all_goals rw [he] at hfit
    all_goals try contradiction
    · cases hfit.2 with
      | arr _ _ => exact fromOld (put_elem_same hr (.inr (by simp)))
      | none e => cases e
      | int h => rcases h with h | h | h <;> simp [Ty.int] at h
      | junk h => rcases h with h | h | h <;> simp [Ty.int] at h
      | code h => rcases h with h | h <;> cases h
    · cases hfit.2 with
      | list _ _ _ =>
        exact (put_list_elem hr he hfit.1 hi notNear).map fun (b,s) ⟨hs,k,hk,_,ht,hread⟩ => ⟨hs,k,hk,ht,hread⟩
      | none e => cases e
      | int h => rcases h with h | h | h <;> simp [Ty.int] at h
      | junk h => rcases h with h | h | h <;> simp [Ty.int] at h
      | code h => rcases h with h | h <;> cases h

#print axioms put_elem_same
#print axioms put_elem_here
end Ku.Event.Revised
