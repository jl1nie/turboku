import Ku.Fits
/-! # The way of a loan, and that of a reference -/
namespace Ku.Cover
set_option autoImplicit true
open Ku.Base Ku.Judge
/-! ## One step further on both sides -/
/-- The same, where it may be that a slice leads. -/
def OneStep (D : Defs) (b : Bool) (t : Ty) (x : S) (y : Sel) : Prop :=
  if b then x = .elem ∧ (∃ i, y = .idx i) ∧ ∃ n u, t = .arr n u ∨ t = .list n u else Stp D t x y
theorem along_step (h : Along D b t w s) (ht : tyAt D t s = some v) (hx : OneStep D b v x y) (hu : tySel D v y = some u) : Along D false t (S.join w [x]) (s ++ [y]) := by
  induction s generalizing t w with
  | nil =>
    simp only [tyAt, Option.some.injEq] at ht; subst ht
    simp only [Along] at h
    have fin : ∀ x', Stp D t x' y → Along D false t [x'] [y] := by
      intro x' hx'
      refine ⟨hx', u, hu, ?_⟩
      cases u <;> simp [Along, endOf]
    subst h
    cases b with
    | false =>
      have : endOf D false t = [] := by cases t <;> simp [endOf]
      rw [this]; simp only [S.join, List.nil_append]; exact fin _ hx
    | true =>
      obtain ⟨rfl, ⟨i, rfl⟩, n, w, rfl | rfl⟩ := hx
      · exact fin _ rfl
      · by_cases hn : D.numbers Defs.deep w = true
        · have : endOf D true (.list n w) = [] := by simp [endOf, hn]
          rw [this]; simp only [S.join, List.nil_append]; exact fin _ (by simp [Stp, cellOf, hn])
        · have : endOf D true (.list n w) = [.run] := by simp [endOf, hn]
          rw [this]; simp only [S.join, List.nil_append]; exact fin _ (by simp [Stp, cellOf, hn])
  | cons z s ih =>
    cases w with
    | nil => simp [Along] at h
    | cons a w =>
      obtain ⟨h1, k, h2, h3⟩ := h
      simp only [tyAt, h2, Option.bind] at ht
      have hj : S.join (a :: w) [x] = a :: S.join w [x] := by
        cases a <;> try rfl
        cases z <;> cases t <;> simp [Stp, cellOf] at h1
        split at h1 <;> simp at h1
      rw [hj, List.cons_append]; exact ⟨h1, k, h2, ih h3 ht⟩
theorem along_drop (h : Along D b t l (k1 ++ r)) (ht : tyAt D t k1 = some u) : Along D b u (l.drop k1.length) r := by
  induction k1 generalizing t l with
  | nil => simp only [tyAt, Option.some.injEq] at ht; subst ht; exact h
  | cons s k1 ih =>
    cases l with
    | nil => simp [Along] at h
    | cons x l =>
      obtain ⟨_, u', h1, h2⟩ := h
      simp only [tyAt, h1, Option.bind] at ht
      exact ih h2 ht
theorem along_len (h : Along D false t a w) : a.length = w.length := by
  induction w generalizing t a with
  | nil => simp only [Along, endOf] at h; rw [h]; cases t <;> simp
  | cons s w ih =>
    cases a with
    | nil => simp [Along] at h
    | cons x a => obtain ⟨_, _, _, h⟩ := h; simp [ih h]
/-- The way of the judge tells all that may be something else. -/
theorem along_marks (h : Along D b t l r) (hi : e = [] ∨ b = true ∧ ∃ i, e = [.idx i]) : ∀ m ∈ marksOf D t (r ++ e), m ∈ insides l := by
  induction r generalizing t l with
  | nil =>
    rcases hi with rfl | ⟨rfl, i, rfl⟩
    · simp [marksOf]
    · intro m hm
      simp only [Along] at h
      cases t <;> simp [marksOf, tySel] at hm
      · rename_i n t
        by_cases hn : D.numbers Defs.deep t = true
        · simp [hn] at hm
        · simp only [endOf, hn, Bool.not_false, Bool.and_self, ite_true, Bool.true_and, Bool.not_eq_true'] at h hm
          simp at hm h; subst h hm; simp [insides]
      all_goals (try (split at hm <;> simp [marksOf] at hm))
  | cons s r ih =>
    cases l with
    | nil => simp [Along] at h
    | cons x l =>
      obtain ⟨h1, u, h2, h3⟩ := h
      intro m hm
      simp only [List.cons_append, marksOf, h2, List.mem_append] at hm
      have tail : ∀ {z}, z ∈ insides l → z ∈ insides (x :: l) := fun hz => by
        unfold insides at hz ⊢; rw [List.filterMap_cons]; split
        · exact hz
        · exact List.mem_cons_of_mem _ hz
      rcases hm with hm | hm
      · cases t <;> cases s <;> simp only [List.not_mem_nil] at hm
        · rename_i n t i
          by_cases hn : D.numbers Defs.deep t = true
          · simp [hn] at hm
          · simp [hn] at hm; subst hm
            have : x = .cell := by simpa [Stp, cellOf, hn] using h1
            subst this; simp [insides]
        · rename_i raw
          cases raw <;> simp at hm
          subst hm
          cases x <;> simp [Stp] at h1
          rw [h1.1]; simp [insides]
      · exact tail (ih h3 m hm)
theorem marks_app {D : Defs} (h : tyAt D t k = some u) : marksOf D t (k ++ r) = marksOf D t k ++ marksOf D u r := by
  induction k generalizing t with
  | nil => simp only [tyAt, Option.some.injEq] at h; subst h; rfl
  | cons s k ih =>
    simp only [tyAt, Option.bind_eq_some_iff] at h; obtain ⟨w, h1, h2⟩ := h
    simp only [List.cons_append, marksOf, h1, ih h2, List.append_assoc]
/-! ## From where the way begins -/
theorem Got.bind_ok {m : Got α} {f : α → Got β} (h : m.bind f = .ok b) : ∃ a, m = .ok a ∧ f a = .ok b := by
  cases m with
  | ok a => exact ⟨a, rfl, h⟩
  | bad => simp [Got.bind] at h
  | stop => simp [Got.bind] at h

theorem refsL_mem {l : List Val} : r ∈ refsL l ↔ ∃ v ∈ l, r ∈ refs v := by
  induction l with
  | nil => simp [refsL]
  | cons v l ih => simp [refsL, ih]

theorem sees_slice {D : Defs} (h : Sees D t k u) (hs : k.s.isSome = true) (hv : tyAt D t k.way = some v) (he : tySel D v (.idx i) = some e) : u = .arr 0 e := by
  obtain ⟨v', h1, h2⟩ := h
  rw [hv] at h1; cases h1
  rw [hs] at h2; obtain ⟨e', h2, h3⟩ := h2
  have : tySel D v (.idx 0) = some e := by cases v <;> simp [tySel] at he ⊢ <;> exact he
  rw [this] at h2; cases h2; exact h3
theorem tyAt_app' {D : Defs} : tyAt D t (l ++ k) = (tyAt D t l).bind (tyAt D · k) := by
  induction l generalizing t with
  | nil => rfl
  | cons s l ih => simp only [List.cons_append, tyAt]; cases tySel D t s <;> simp [Option.bind, ih]
/-- **One step further into it**, for the judge and in memory. -/
theorem way_step (h : Way g ρ l b o way) (ht : tyAt g.S.D (g.T o).ty way = some v) (hx : OneStep g.S.D b v x y) (hu : tySel g.S.D v y = some u) :
    Way g ρ { l with way := S.join l.way [x] } false o (way ++ [y]) := by
  obtain ⟨k, t, r, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨k, t, r ++ [y], h1, h2, by rw [h3, List.append_assoc], by simp, h5, ?_⟩
  rw [h3, tyAt_app', Option.bind_eq_some_iff] at ht
  obtain ⟨v0, g1, g2⟩ := ht
  cases hs : k.s.isSome with
  | false =>
    obtain ⟨v', g3, g4⟩ := h5
    rw [g1] at g3; cases g3; rw [hs] at g4; simp only [Bool.false_eq_true, ite_false] at g4; subst g4
    exact along_step h6 g2 hx hu
  | true =>
    cases r with
    | nil =>
      simp only [tyAt, Option.some.injEq] at g2; subst g2
      have hb := h4 hs rfl; subst hb
      obtain ⟨rfl, ⟨i, rfl⟩, n, w, hv⟩ := hx
      have := sees_slice h5 hs g1 hu; subst this
      exact along_step (v := .arr 0 u) h6 rfl ⟨rfl, ⟨i, rfl⟩, 0, u, .inl rfl⟩ rfl
    | cons z r =>
      simp only [tyAt, Option.bind_eq_some_iff] at g2; obtain ⟨w, g2, g3⟩ := g2
      cases hz : l.way with
      | nil => rw [hz] at h6; simp [Along] at h6
      | cons a rest =>
        have h6' := h6; rw [hz] at h6'
        obtain ⟨q1, w', q2, q3⟩ := h6'
        have hi : ∃ i, z = .idx i := by
          obtain ⟨v', g4, g5⟩ := h5
          rw [hs] at g5; obtain ⟨e, _, g5⟩ := g5
          subst g5; cases z <;> simp [tySel] at q2; exact ⟨_, rfl⟩
        obtain ⟨i, rfl⟩ := hi
        have := sees_slice h5 hs g1 g2; subst this
        rw [← hz]; exact along_step h6 (by simp [tyAt, tySel, g3]) hx hu
/-- **The way tells all that may be something else**, but for what lies before it. -/
theorem way_marks (h : Way g ρ l b o way) (he : e = [] ∨ b = true ∧ ∃ i, e = [.idx i]) : ∃ k, From g ρ l.loc k ∧ k.o = o ∧
    ∀ m ∈ marksOf g.S.D (g.T o).ty (way ++ e), m ∈ insides l.way ∨ ∃ e1, (e1 = [] ∨ k.s.isSome = true ∧ ∃ i, e1 = [.idx i]) ∧ m ∈ marksOf g.S.D (g.T o).ty (k.way ++ e1) := by
  obtain ⟨k, t, r, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨k, h1, h2, fun m hm => ?_⟩
  obtain ⟨v, g1, g2⟩ := h5
  rw [h3, List.append_assoc] at hm
  cases hs : k.s.isSome with
  | false =>
    rw [hs] at g2; simp only [Bool.false_eq_true, ite_false] at g2; subst g2
    rw [marks_app g1, List.mem_append] at hm
    rcases hm with hm | hm
    · exact .inr ⟨[], .inl rfl, by simpa using hm⟩
    · exact .inl (along_marks h6 he m hm)
  | true =>
    rw [hs] at g2; obtain ⟨u, g2, rfl⟩ := g2
    cases r with
    | nil => exact .inr ⟨e, he.imp id fun h => ⟨rfl, h.2⟩, by simpa using hm⟩
    | cons z r =>
      have hi : ∃ i, z = .idx i := by
        cases hz : l.way with
        | nil => rw [hz] at h6; simp [Along] at h6
        | cons a rest => rw [hz] at h6; obtain ⟨q1, w', q2, q3⟩ := h6; cases z <;> simp [tySel] at q2; exact ⟨_, rfl⟩
      obtain ⟨i, rfl⟩ := hi
      have g3 : tySel g.S.D v (.idx i) = some u := by cases v <;> simp [tySel] at g2 ⊢ <;> exact g2
      have g4 : tyAt g.S.D (g.T o).ty (k.way ++ [.idx i]) = some u := by rw [tyAt_app', g1]; simp [tyAt, g3]
      have : k.way ++ (.idx i :: r ++ e) = (k.way ++ [.idx i]) ++ (r ++ e) := by simp
      rw [this, marks_app g4, List.mem_append] at hm
      rcases hm with hm | hm
      · exact .inr ⟨[.idx i], .inr ⟨rfl, i, rfl⟩, hm⟩
      · exact .inl (along_marks h6 he m (by simp [marksOf, tySel, hm]))
/-- Where nothing turns into something else, and nobody goes into what may. -/
theorem plain_of (h : Way g ρ l k.s.isSome k.o k.way) (hi : insides l.way = []) (hr : ∀ r, From g ρ l.loc r → r.o = k.o → Plain g.S.D (g.T k.o).ty r) : Plain g.S.D (g.T k.o).ty k := by
  intro e he
  obtain ⟨r, h1, h2, h3⟩ := way_marks h he
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro m hm
  rcases h3 m hm with h4 | ⟨e1, h4, h5⟩
  · rw [hi] at h4; simp at h4
  · rw [hr r h1 h2 e1 h4] at h5; simp at h5
theorem plain_nil {r : Ref} (h1 : r.way = []) (h2 : r.s = none) : Plain D t r := by
  intro e he; rw [h1]; rcases he with rfl | ⟨he, _⟩
  · rfl
  · rw [h2] at he; simp at he
theorem still_plain (h : From g ρ l r) (hs : Still l) : (r.o < g.globs ∨ (g.T r.o).text = true ∨ (g.T r.o).node = true) ∧ Plain g.S.D (g.T r.o).ty r := by
  cases l <;> simp only [Still] at hs
  · obtain ⟨rfl, h1, h2, h3⟩ := h; exact ⟨.inl h1, plain_nil h2 h3⟩
  · exact ⟨.inr (.inr h.1), h.2⟩
  · exact ⟨.inr (.inl h.1), plain_nil h.2.1 h.2.2⟩
theorem firm_of_still (h : Tells g ρ l k) (hs : Still l.loc) : Firm g k := by
  obtain ⟨r, t, w, h1, h2, h3⟩ := h.1
  have := still_plain h1 hs
  refine ⟨by rw [← h2]; exact this.1, plain_of h.1 (h.2.1 hs) fun r hr e => by rw [← e]; exact (still_plain hr hs).2⟩
theorem here_of_still (h : Tells g ρ l k) (hs : Still l.loc) : Spot g l.loc k := by
  obtain ⟨r, t, w, h1, h2, h3⟩ := h.1
  cases e : l.loc <;> rw [e] at h1 hs <;> simp only [Still] at hs
  · exact ⟨h2.symm.trans h1.1, h1.2.1⟩
  · show (g.T k.o).node = true; rw [← h2]; exact h1.1
  · show (g.T k.o).text = true; rw [← h2]; exact h1.1
/-- What the tables tell, and nothing but that. -/
theorem near_of_tells (h : Tells g ρ l k) (hs : Still l.loc) : Near g l k := by
  obtain ⟨⟨r, t, w, h1, h2, h3, h4, h5, h6⟩, h7, _⟩ := h
  refine ⟨⟨r, t, w, ?_, h2, h3, h4, h5, h6⟩, h7 hs⟩
  cases e : l.loc <;> rw [e] at h1 hs <;> first | exact h1 | exact hs.elim
theorem tells_of_near (h : Near g l k) : Tells g ρ l k := by
  obtain ⟨⟨r, t, w, h1, h2, h3, h4, h5, h6⟩, h7⟩ := h
  refine ⟨⟨r, t, w, ?_, h2, h3, h4, h5, h6⟩, fun _ => h7, fun _ m hm => by rw [h7] at hm; cases hm⟩
  cases e : l.loc <;> rw [e] at h1 <;> first | exact h1 | exact h1.elim
theorem still_of_near (h : Near g l k) : Still l.loc := by
  obtain ⟨⟨_, _, _, h1, _⟩, _⟩ := h
  cases e : l.loc <;> rw [e] at h1 <;> first | trivial | exact h1.elim
theorem byOther_of (h : g.near x d a) (ht : Tells g ρ a k) (hs : Still a.loc) : ByOther g x d a.loc k := ⟨a, h, rfl, near_of_tells ht hs⟩
theorem here_cases (h : Spot g l k) : (l = .glob k.o ∧ k.o < g.globs) ∨ (l = .text ∧ (g.T k.o).text = true) ∨ (l = .node ∧ (g.T k.o).node = true) := by
  cases l with
  | glob n => exact .inl ⟨by rw [h.1], by rw [h.1]; exact h.2⟩
  | text => exact .inr (.inl ⟨rfl, h⟩)
  | node => exact .inr (.inr ⟨rfl, h⟩)
  | _ => exact h.elim
theorem refs_one (h : r ∈ refs (.ref o w wr s b n)) : r = ⟨o, w, wr, s, b, n⟩ := by
  by_cases hz : (o = 0 ∧ w = [] ∧ s = some (0, 0))
  · obtain ⟨rfl, rfl, rfl⟩ := hz
    cases n
    · simp [refs] at h
    · simpa [refs] using h
  · rw [refs_ref hz] at h; exact List.mem_singleton.mp h
/-- A reference that has a type shows something. -/
theorem refs_sees {S : World} {T : Objs} (h : Fits S H T v t) (hr : r ∈ refs v) : ∃ u, Sees S.D (T r.o).ty r u := by
  have inL : ∀ {l : List Val} {a : List Ty}, l.length = a.length → (∀ (n : Nat) v t, l[n]? = some v → a[n]? = some t → r ∈ refs v → ∃ u, Sees S.D (T r.o).ty r u) → r ∈ refsL l → ∃ u, Sees S.D (T r.o).ty r u := by
    intro l a hl h hr
    obtain ⟨v, hv, hr⟩ := refsL_mem.mp hr
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hv
    have : n < a.length := by rw [← hl]; exact (List.getElem?_eq_some_iff.mp hn).1
    exact h n v _ hn (List.getElem?_eq_getElem this) hr
  induction h with
  | tup h1 _ ih => exact inL h1 ih (by simpa only [refs] using hr)
  | own _ h1 _ ih => exact inL h1 ih (by simpa only [refs] using hr)
  | alt _ h1 _ ih => exact inL h1 ih (by simpa only [refs] using hr)
  | arr _ _ ih => obtain ⟨v, hv, hr⟩ := refsL_mem.mp (by simpa only [refs] using hr); exact ih v hv hr
  | list _ _ _ ih =>
    obtain ⟨v, hv, hr⟩ := refsL_mem.mp (by simpa only [refs] using hr)
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hv
    exact ih n v (.inl (by rintro rfl; simp [refs] at hr)) hn hr
  | lent _ h1 => rw [refs_ref (by simp)] at hr; rw [List.mem_singleton.mp hr]; exact ⟨_, _, h1, rfl⟩
  | shared _ h1 => rw [refs_ref (by simp)] at hr; rw [List.mem_singleton.mp hr]; exact ⟨_, _, rfl, rfl⟩
  | raw _ h1 => rw [refs_ref (by simp)] at hr; rw [List.mem_singleton.mp hr]; exact ⟨_, _, h1, rfl⟩
  | slice _ h1 =>
    rw [refs_one hr]
    rcases h1 with h1 | h1 <;> exact ⟨_, _, h1, _, rfl, rfl⟩
  | _ => simp [refs] at hr
/-- Where `x` of the caller leads, as it was. -/
theorem tells_out {l : Loan} (h : From g ρ l.loc k) (hs : Sees g.S.D (g.T k.o).ty k u) (hw : l.way = []) (hl : ¬ Still l.loc) : Tells g ρ l k := by
  refine ⟨⟨k, u, [], h, rfl, by simp, fun h _ => h, hs, ?_⟩, fun h => absurd h hl, fun _ m hm => by rw [hw] at hm; simp [insides] at hm⟩
  rw [hw]; obtain ⟨v, _, h2⟩ := hs
  cases e : k.s.isSome with
  | false => cases u <;> simp [Along, endOf]
  | true => rw [e] at h2; obtain ⟨_, _, rfl⟩ := h2; simp [Along, endOf]
end Ku.Cover
