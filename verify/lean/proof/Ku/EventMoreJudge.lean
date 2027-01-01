import Ku.EventMoreStore
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem tri_read_more {c : Cx} {m : Option Place} {q : Loan}
    {by_ : List Nat} {busy : Option (List Loc)} :
    Tri c (fun w => w.f.more = m) (act q .read by_ busy) fun _ w => w.f.more = m := by
  apply (tri_act (c := c) (a := q) (how := .read) (by_ := by_) (busy := busy) (F := fun f => f.more = m) (G := fun f => f.more = m))
  intro now f h
  cases hb : busy.all (·.contains q.loc) <;> simpa [Cx.actOn,hb] using h

theorem tri_there_more {c : Cx} {m : Option Place} {p : Place} :
    Tri c (fun w => w.f.more = m) (there p) fun _ w => w.f.more = m := by
  have findMore : Tri c (fun w => w.f.more = m) (find p false) fun _ w => w.f.more = m := by
    exact tri_fix (F := fun f => f.more = m) (find_f (f := default)) fun f h =>
      find_f.post (fun _ w hw => by rwa [hw])
  unfold there
  refine by_seq findMore fun r => ?_
  refine by_seq ((tri_forM (c := c) (P := fun w => w.f.more = m) (Z := fun _ => True) (l := r.at_)
    (fun q _ => by_seq (usableAt_f (F := fun f => f.more = m)) fun _ => (tri_read_more (m := m) (q := q) (by_ := r.by_)).post fun _ _ h => ⟨h,trivial⟩)).post fun _ _ h => h.1) fun _ => ?_
  exact tri_pure fun _ h => h

theorem tri_num_more {c : Cx} {m : Option Place} {e : NumE} :
    Tri c (fun w => w.f.more = m) (num e) fun _ w => w.f.more = m := by
  induction e with
  | any => exact tri_pure fun _ h => h
  | lit => exact tri_pure fun _ h => h
  | at_ p => exact by_seq tri_there_more fun _ => tri_pure fun _ h => h
  | len p => exact by_seq tri_there_more fun _ => tri_pure fun _ h => h
  | bin op a b iha ihb => exact by_seq iha fun _ => ihb
  | cut lo hi a ih => exact ih

/-- Writes at one or more judge loans clear the recorded pending slot.
The loop is precisely the one used for change. -/
theorem tri_write_more_none {c : Cx} {q : Loan} {by_ : List Nat} {P : W → Prop} :
    Tri c P (act q .value by_) fun _ w => w.f.more = none := by
  have h : Tri c (fun _ => True) (act q .value by_) fun _ w => w.f.more = none :=
    tri_act (c := c) (a := q) (how := .value) (by_ := by_) (F := fun _ => True) (G := fun f => f.more = none) fun _ _ _ => by simp [Cx.actOn]
  exact h.pre fun _ _ => trivial

theorem change_read_more {c : Cx} {w : W} {p : Place} {n : NumE}
    (okFind : Ok c (changeFind c w p).2) (okNum : Ok c (changeNum c w p n)) :
    (changeNum c w p n).f.more = w.f.more := by
  have hf := (tri_there_more (m := w.f.more) (c := c) (p := p)).spec w rfl okFind
  exact (tri_num_more (m := w.f.more) (c := c) (e := n)).spec (changeFind c w p).2 hf okNum

theorem change_allowed {c : Cx} {p : Place} {n : NumE} {r : Found} {w : W}
    (ok : Ok c (changeGuard c p n r c w).2) : changeAllowed c p n r w = true := by
  cases h : changeAllowed c p n r w
  · rw [change_guard_run,h] at ok
    simp only [Bool.not_false,ite_true] at ok
    exact ((tri_err (c := c) (P := fun _ => True) (Q := fun _ _ => False)
      (s := "R1 more in the list than were put there")).spec w trivial ok).elim
  · rfl

#print axioms tri_there_more
#print axioms tri_num_more
#print axioms tri_write_more_none
#print axioms change_read_more
#print axioms change_allowed
end Ku.Event.Revised

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem tri_writes_more_none {c : Cx} {r : Found} (nonempty : r.at_ ≠ []) :
    Tri c (fun _ => True) (changeWrites r) fun _ w => w.f.more = none := by
  unfold changeWrites
  generalize h : r.at_ = L at nonempty ⊢
  cases L with
  | nil => contradiction
  | cons q tail =>
    simp only [List.forIn_cons]
    refine tri_bind (Q := fun v w => w.f.more = none ∧ v = .yield PUnit.unit)
      (tri_bind (tri_write_more_none (c := c) (q := q) (by_ := r.by_) (P := fun _ => True))
        fun _ => tri_pure fun _ h => ⟨h,rfl⟩) fun v => ?_
    cases v with
    | done a => exact tri_pure fun _ h => h.1
    | yield a =>
      have t : Tri c (fun w => w.f.more = none)
        (forIn tail a fun q _ => do act q (.of []) r.by_; pure (.yield PUnit.unit))
        fun _ w => w.f.more = none := by
        apply (tri_for (I := fun (_ : PUnit) w => w.f.more = none))
        intro q _ u
        exact tri_bind (tri_write_more_none (c := c) (q := q) (by_ := r.by_) (P := fun w => w.f.more = none)) fun _ =>
          tri_pure fun _ h => h
      exact t.pre fun _ h => h.1

theorem change_writes_none {c : Cx} {w : W} {p : Place} {n : NumE}
    (nonempty : (changeFind c w p).1.at_ ≠ [])
    (ok : Ok c (changeW c w p n)) : (changeW c w p n).f.more = none :=
  (tri_writes_more_none (c := c) nonempty).spec (changeMid c w p n) trivial ok

#print axioms tri_writes_more_none
#print axioms change_writes_none
end Ku.Event.Revised

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem change_allowed_cases {c : Cx} {p : Place} {n : NumE} {r : Found} {w : W}
    (ty : r.ty = .list room t) (ok : changeAllowed c p n r w = true) :
    c.D.numbers Defs.deep t = true ∨ n = .lit 0 ∨
    (∃ k : Int, 0 ≤ k ∧ n = .bin 1 (.len p) (.lit k)) ∨
      n = .bin 0 (.len p) (.lit 1) ∧ w.f.more = some p := by
  unfold changeAllowed at ok
  rw [ty] at ok
  simp only [Bool.or_eq_true] at ok
  rcases ok with h | h
  · exact .inl h
  · right
    split at h
    · exact .inl rfl
    · simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
      obtain ⟨rfl,hk⟩ := h
      exact .inr (.inl ⟨_,hk,rfl⟩)
    · simp only [Bool.and_eq_true,beq_iff_eq] at h
      obtain ⟨rfl,hm⟩ := h
      exact .inr (.inr ⟨rfl,hm⟩)
    · cases h

#print axioms change_allowed_cases
end Ku.Event.Revised
