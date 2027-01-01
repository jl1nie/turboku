import Ku.GBack
/-! # G 19: the references of a value, and where they are in it -/
namespace Ku.Cover
open Ku.Base
set_option autoImplicit true

theorem refs_parts {v : Val} (h : parts v ≠ []) : refs v = refsL (parts v) := by
  cases v <;> first | rfl | exact absurd rfl h
mutual
theorem refAt_of : ∀ (v : Val) {r : Ref}, r ∈ refs v → ∃ p : List (Nat × Nat), RefAt v p r
  | .tup l, r, h => by
    obtain ⟨n, u, p, h1, h2⟩ := refAtL_of l (r := r) (by simpa only [refs] using h)
    exact ⟨(0, n) :: p, have ⟨z, g1, g2⟩ := h2; ⟨z, by simp only [down, parts, tagOf, ite_true, h1]; exact g1, g2⟩⟩
  | .alt t l, r, h => by
    obtain ⟨n, u, p, h1, h2⟩ := refAtL_of l (r := r) (by simpa only [refs] using h)
    exact ⟨(t + 1, n) :: p, have ⟨z, g1, g2⟩ := h2; ⟨z, by simp only [down, parts, tagOf, ite_true, h1]; exact g1, g2⟩⟩
  | .own _ l, r, h => by
    obtain ⟨n, u, p, h1, h2⟩ := refAtL_of l (r := r) (by simpa only [refs] using h)
    exact ⟨(0, n) :: p, have ⟨z, g1, g2⟩ := h2; ⟨z, by simp only [down, parts, tagOf, ite_true, h1]; exact g1, g2⟩⟩
  | .list l _, r, h => by
    obtain ⟨n, u, p, h1, h2⟩ := refAtL_of l (r := r) (by simpa only [refs] using h)
    exact ⟨(0, n) :: p, have ⟨z, g1, g2⟩ := h2; ⟨z, by simp only [down, parts, tagOf, ite_true, h1]; exact g1, g2⟩⟩
  | .ref .., r, h => ⟨[], _, rfl, rfl, h⟩
  | .none, r, h => ⟨[], _, rfl, rfl, h⟩
  | .junk, r, h => ⟨[], _, rfl, rfl, h⟩
  | .int _, r, h => ⟨[], _, rfl, rfl, h⟩
  | .code .., r, h => ⟨[], _, rfl, rfl, h⟩
  | .mark .., r, h => ⟨[], _, rfl, rfl, h⟩
termination_by structural v => v
theorem refAtL_of : ∀ (l : List Val) {r : Ref}, r ∈ refsL l → ∃ (n : Nat) (u : Val) (p : List (Nat × Nat)), l[n]? = some u ∧ RefAt u p r
  | [], r, h => by simp [refsL] at h
  | v :: l, r, h => by
    simp only [refsL, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨p, h⟩ := refAt_of v h; exact ⟨0, v, p, rfl, h⟩
    · obtain ⟨n, u, p, h1, h2⟩ := refAtL_of l h; exact ⟨n + 1, u, p, by simpa using h1, h2⟩
termination_by structural l => l
end
theorem RefAt.refs (h : RefAt v p r) : r ∈ Cover.refs v := have ⟨_, h1, _, h2⟩ := h; refs_down h1 h2
/-- A step that gives something goes to a part. -/
theorem sel_part {v y : Val} (h : v.sel s = .ok y) (hr : r ∈ refs y) : ∃ n, (parts v)[n]? = some y ∧ sits s (tagOf v, n) := by
  cases v <;> cases s <;> simp only [Val.sel] at h <;> try (first | (cases h; done) | (simp at h; done))
  case alt.in_ t l i n raw =>
    split at h
    · rename_i e; exact ⟨n, nth_ok h, by simp [sits, tagOf, e]⟩
    · split at h
      · cases h; rw [refs_junk] at hr; cases hr
      · cases h
  all_goals exact ⟨_, nth_ok h, rfl⟩
/-- **A reference in what lies there is at a place that the way leads to.** -/
theorem get_refAt {v u : Val} (h : v.get w = .ok u) (hr : r ∈ refs u) : ∃ p, RefAt v p r ∧ Covers w p := by
  induction w generalizing v with
  | nil => cases h; obtain ⟨p, h⟩ := refAt_of _ hr; exact ⟨p, h, by cases p <;> trivial⟩
  | cons s w ih =>
    simp only [Val.get] at h
    obtain ⟨y, h1, h2⟩ := Got.bind_ok h
    obtain ⟨p, ⟨z, h3, h4⟩, h5⟩ := ih h2
    obtain ⟨n, h6, h7⟩ := sel_part h1 (refs_down h3 h4.2)
    exact ⟨(tagOf v, n) :: p, ⟨z, by simp only [down, ite_true, h6]; exact h3, h4⟩, h7, h5⟩
/-- And what is at such a place lies where the way leads, if it is one of this type. -/
theorem refAt_get {S : World} {T : Objs} {v : Val} {t t' : Ty} (hv : Fit_ S T v t) (ht : tyAt S.D t w = some t') (h : RefAt v p r) (hc : Covers w p) : ∃ u, v.get w = .ok u ∧ r ∈ refs u := by
  induction w generalizing v t p with
  | nil => exact ⟨v, rfl, h.refs⟩
  | cons s w ih =>
    obtain ⟨z, h1, h2, h3⟩ := h
    cases p with
    | nil => exact hc.elim
    | cons q p =>
      obtain ⟨c, n⟩ := q
      simp only [tyAt, Option.bind_eq_some_iff] at ht
      obtain ⟨tu, g1, g2⟩ := ht
      simp only [down] at h1
      split at h1
      rotate_left
      · cases h1
      rename_i hc'
      cases e : (parts v)[n]? with
      | none => rw [e] at h1; cases h1
      | some y =>
        rw [e] at h1
        have hsel : v.sel s = .ok y := by
          have h7 := hc.1
          cases hv <;> simp only [parts] at e <;> try (simp at e; done)
          all_goals (cases s <;> simp only [tySel] at g1 <;> try (cases g1; done))
          all_goals simp only [sits] at h7
          all_goals first
            | (subst h7; simp only [Val.sel, nth, e]; done)
            | (injection h7 with h7 h8; subst h8; rw [hc'] at h7; simp only [tagOf, Nat.add_right_cancel_iff] at h7; simp only [Val.sel, h7, ite_true, nth, e]; done)
            | skip
        obtain ⟨u, h8, h9⟩ := ih (sel_weak hv g1 hsel) g2 ⟨z, h1, h2, h3⟩ hc.2
        exact ⟨u, by simp only [Val.get, hsel]; exact h8, h9⟩
/-- **Where nothing turns into something else, whatever is there leads on.** -/
theorem leads_still {S : World} {T U : Objs} {st s : St} {b' : Obj} (hm : Mem S T st) (hr : Leads st r) (ht : RefT S T r) (pl : Plain S.D (T r.o).ty r)
    (ho : s.objs[r.o]? = some b') (live : b'.live = true) (fit : Fits S false U b'.val (T r.o).ty) : Leads s r := by
  obtain ⟨b, h1, _, h3, h4⟩ := leads_iff.mp hr
  have key : ∀ e, Ext r e → Has b.val (r.way ++ e) → Has b'.val (r.way ++ e) := fun e he hh => by
    obtain ⟨t, h⟩ := ht e he
    refine calm_has (hm.fits _ _ h1) hh fit h (calm_of (d := Defs.deep) h fun m hm => ?_)
    rw [pl e (he.imp id fun ⟨i, n, j, h1, _, h2⟩ => ⟨by rw [h1]; rfl, _, h2⟩)] at hm; cases hm
  exact leads_iff.mpr ⟨b', ho, live, by simpa using key [] (.inl rfl) (by simpa using h3), fun i n e j hj => key _ (.inr ⟨i, n, j, e, hj, rfl⟩) (h4 i n e j hj)⟩
#print axioms refAt_get
#print axioms leads_still
end Ku.Cover
