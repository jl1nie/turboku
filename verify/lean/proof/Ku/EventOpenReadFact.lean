import Ku.Kept
import Ku.Lend
import Ku.NumLink
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem tri_touch_fact_now {c : Cx} {l : Loc} {f : Fact} {now : Nat} :
    Tri c (fun w => w.f = f ∧ w.now = now) (touch l) fun _ w => w.f = f ∧ w.now = now := by
  unfold touch
  refine by_mineB (by_cloB (tri_ite (fun _ => ?_) fun _ => tri_pure fun _ h => h))
  exact tri_tell (fun s => ⟨fun _ h => mem_un.mpr (.inl h), fun _ h => h,
    fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => by first | exact h | exact mem_un.mpr (.inl h) | cases h⟩) fun _ h _ => h

theorem tri_act_read_exact {c : Cx} {a : Loan} {by_ : List Nat} {f : Fact} {now : Nat} :
    Tri c (fun w => w.f = f ∧ w.now = now) (act a .read by_)
      fun _ w => w.f = c.actOn now a .read by_ true f ∧ w.now = now := by
  unfold act
  refine by_seq ((tri_told' (F := fun w => w.f = f ∧ w.now = now) fun _ _ h => h).post fun _ _ h => h.1) fun _ => ?_
  refine by_seq (tri_passed_frame fun _ _ h => h) fun _ => by_read (by_get fun w0 => ?_)
  refine tri_bind (Q := fun _ w => w.f = c.actOn now a .read by_ true f ∧ w.now = now)
    (tri_upd fun w hw => ?_) fun _ => ?_
  · obtain ⟨rfl,hf,hn⟩ := hw
    exact ⟨by simp [hf,hn],hn⟩
  · exact tri_ite (fun _ => tri_holders) fun _ => tri_pure fun _ h => h

theorem tri_usableAt_any {c : Cx} {l : Loc} {P : W → Prop} :
    Tri c P (usableAt l) fun _ w => P w := by
  unfold usableAt
  split
  · exact tri_usable.post fun _ _ h => h.1
  · exact tri_pure fun _ h => h

end Ku.Event.Revised
