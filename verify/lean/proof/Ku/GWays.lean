import Ku.GEntry
/-! # G 10: ways that go on

A way of the callee begins where a way of the caller ends (`Loan.then_`). -/
namespace Ku.G
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- One way, and then another one. A slice shows some of the elements: what goes on from there begins with one of them. -/
theorem along_join (h : Along D b t l s) (hs : b = true → ∃ i r, s2 = .idx i :: r) (ht : tyAt D t s = some v)
    (h2 : if b = true then ∃ e, tySel D v (.idx 0) = some e ∧ Along D b2 (.arr 0 e) l2 s2 else Along D b2 v l2 s2) : Along D b2 t (S.join l l2) (s ++ s2) := by
  induction s generalizing t l with
  | nil =>
    simp only [tyAt, Option.some.injEq] at ht; subst ht
    simp only [Along] at h
    cases b with
    | false =>
      have : endOf D false t = [] := by cases t <;> simp [endOf]
      rw [h, this]; simpa [S.join] using h2
    | true =>
      obtain ⟨i, r, rfl⟩ := hs rfl
      simp only [ite_true] at h2
      obtain ⟨e, h3, h4⟩ := h2
      cases l2 with
      | nil => simp [Along] at h4
      | cons x l2 =>
        obtain ⟨g1, u, g2, g3⟩ := h4
        have g1 : x = .elem := by cases x <;> exact g1
        subst g1
        have g2 : u = e := by simp only [tySel, Option.some.injEq] at g2; exact g2.symm
        subst g2
        rw [h]
        cases t <;> simp only [tySel, reduceCtorEq, Option.some.injEq] at h3
        · subst h3
          simp only [endOf, S.join, List.nil_append]
          exact ⟨rfl, _, rfl, g3⟩
        · subst h3
          simp only [endOf, Bool.true_and]
          split
          · rename_i hn
            simp only [S.join, List.nil_append]
            exact ⟨by simp only [Stp, cellOf]; simp at hn; simp [hn], _, rfl, g3⟩
          · rename_i hn
            simp only [S.join, List.nil_append]
            exact ⟨by simp only [Stp, cellOf]; simp at hn; simp [hn], _, rfl, g3⟩
  | cons y s ih =>
    cases l with
    | nil => simp [Along] at h
    | cons a w =>
      obtain ⟨g1, u, g2, g3⟩ := h
      have hj : S.join (a :: w) l2 = a :: S.join w l2 := by
        have : a ≠ .run := by rintro rfl; cases y <;> (try cases t) <;> simp [Stp, cellOf] at g1 <;> (try split at g1) <;> simp at g1
        rw [S.join]; intros; exact this (by assumption)
      rw [hj]
      have ht : tyAt D u s = some v := by simpa [tyAt, g2] using ht
      exact ⟨g1, u, g2, ih g3 ht⟩
/-- The end of a slice is the first step into one of its elements. -/
theorem along_fix (h : Along D b t q ra) (hr : b = true → ∃ i r, rest = .idx i :: r) :
    ∃ q' ra' rest', Along D false t q' ra' ∧ ra ++ rest = ra' ++ rest' ∧ q'.length = q.length ∧ ∀ y, meets y q' = meets y q := by
  induction ra generalizing t q with
  | nil =>
    simp only [Along] at h
    rcases endOf_two (D := D) (b := b) (t := t) with e | e
    · refine ⟨[], [], rest, ?_, rfl, by rw [h, e], fun y => by rw [h, e]⟩
      cases t <;> simp [Along, endOf]
    · rw [e] at h
      cases b with
      | false => cases t <;> simp [endOf] at e
      | true =>
        obtain ⟨i, r, rfl⟩ := hr rfl
        cases t <;> simp only [endOf, reduceCtorEq, Bool.true_and] at e
        rename_i n u
        split at e
        · rename_i hn
          refine ⟨[.cell], [.idx i], r, ⟨by simp only [Stp, cellOf]; simp at hn; simp [hn], u, rfl, ?_⟩, rfl, by rw [h]; rfl, fun y => ?_⟩
          · cases u <;> simp [Along, endOf]
          · rw [h]; cases y with
            | nil => rfl
            | cons a y => cases a <;> cases y <;> rfl
        · simp at e
  | cons z ra ih =>
    cases q with
    | nil => simp [Along] at h
    | cons a q =>
      obtain ⟨g1, u, g2, g3⟩ := h
      obtain ⟨q', ra', rest', h1, h2, h3, h4⟩ := ih g3
      refine ⟨a :: q', z :: ra', rest', ⟨g1, u, g2, h1⟩, by rw [List.cons_append, h2]; rfl, by simp [h3], fun y => ?_⟩
      cases y with
      | nil => rfl
      | cons b y => cases a <;> cases b <;> simp only [meets, h4]
theorem meets_comm : ∀ a b : List S, meets a b = meets b a
  | [], [] => rfl
  | [], _ :: _ => by simp [meets]
  | a :: _, [] => by cases a <;> simp [meets]
  | a :: l, b :: k => by
    have ih := meets_comm l k
    cases a <;> cases b <;> simp only [meets, ih]
    · rw [Bool.beq_comm]
    · rename_i e t a' e' u b'
      rw [Bool.beq_comm (a := a'), show (t != u) = (u != t) by unfold bne; rw [Bool.beq_comm]]
/-- What goes through the end of a way goes through each point before it, and there more lies ahead. -/
theorem und_up (h : Und (w0 ++ rest) K rb) (hk : K = k1 ++ rb) (ht : tyAt D t k1 = some tw) (hm : m ∈ marksOf D tw rb) :
    ∃ k1' rb' tw', Und w0 K rb' ∧ K = k1' ++ rb' ∧ tyAt D t k1' = some tw' ∧ m ∈ marksOf D tw' rb' := by
  induction w0 generalizing K k1 t with
  | nil => exact ⟨[], K, t, .nil, rfl, rfl, by rw [hk, marks_app ht]; exact List.mem_append.mpr (.inr hm)⟩
  | cons s w0 ih =>
    have hlen := und_len h hk
    cases h with
    | cons hp h =>
      rename_i s' K
      cases k1 with
      | nil => simp at hlen
      | cons z k1 =>
        injection hk with e1 e2; subst e1
        simp only [tyAt] at ht
        cases ht1 : tySel D t s' with
        | none => rw [ht1] at ht; simp at ht
        | some u =>
          rw [ht1] at ht
          obtain ⟨k1', rb', tw', g1, g2, g3, g4⟩ := ih h e2 ht
          exact ⟨s' :: k1', rb', tw', .cons hp g1, by rw [g2]; rfl, by simp [tyAt, ht1]; exact g3, g4⟩
theorem und_pre (h : Und (w0 ++ rest) K rb) : ∃ rb', Und w0 K rb' := by
  induction w0 generalizing K with
  | nil => exact ⟨K, .nil⟩
  | cons s w0 ih => cases h with | cons hp h => obtain ⟨r, h1⟩ := ih h; exact ⟨r, .cons hp h1⟩
#print axioms along_fix
end Ku.G
