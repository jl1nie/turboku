import Ku.Acts
/-! # What a type says of who can lead anywhere -/
namespace Ku.Cover
set_option autoImplicit true
open Ku.Base Ku.Judge
theorem some_false {D : Defs} {p : Ty → Bool} (h : D.some_ p d t = false) : p t = false ∧ ∀ u ∈ D.inside t, D.some_ p (d - 1) u = false := by
  cases d with
  | zero => simp [Defs.some_] at h
  | succ d =>
    simp only [Defs.some_, Bool.or_eq_false_iff, List.any_eq_false] at h
    exact ⟨h.1, fun u hu => by simpa using h.2 u hu⟩
theorem in_fields {D : Defs} : D.inside (.struct i a) = D.fields i a := rfl
theorem in_variant {D : Defs} {ts : List Ty} {u : Ty} {i tag : Nat} {a : List Ty} (h : (D.variants i a)[tag]? = some ts) (hu : u ∈ ts) : u ∈ D.inside (.enum i a) := by
  simp only [Defs.inside]; exact List.mem_flatten.mpr ⟨ts, List.mem_of_getElem? h, hu⟩
variable {S : World} {T : Objs} {v : Val} {t : Ty}
theorem refsL_at {l : List Val} {a : List Ty} (hl : l.length = a.length) (hr : r ∈ refsL l) : ∃ (n : Nat) (v : Val) (t : Ty), l[n]? = some v ∧ a[n]? = some t ∧ t ∈ a ∧ r ∈ refs v := by
  obtain ⟨v, hv, hr⟩ := refsL_mem.mp hr
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hv
  have : n < a.length := by rw [← hl]; exact (List.getElem?_eq_some_iff.mp hn).1
  exact ⟨n, v, _, hn, List.getElem?_eq_getElem this, List.getElem_mem this, hr⟩
theorem codesL_at {l : List Val} {a : List Ty} (hl : l.length = a.length) (hr : r ∈ codesL l) : ∃ (n : Nat) (v : Val) (t : Ty), l[n]? = some v ∧ a[n]? = some t ∧ t ∈ a ∧ r ∈ codesOf v := by
  obtain ⟨v, hv, hr⟩ := codesL_mem.mp hr
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hv
  have : n < a.length := by rw [← hl]; exact (List.getElem?_eq_some_iff.mp hn).1
  exact ⟨n, v, _, hn, List.getElem?_eq_getElem this, List.getElem_mem this, hr⟩
/-- Each reference in it is of a type that is somewhere in the type of it. -/
theorem refs_typed (h : Fits S H T v t) (hr : r ∈ refs v) : ∃ u0, (∀ p d, S.D.some_ p d t = false → p u0 = false) ∧ ((∃ u m, u0 = .slice u m ∨ u0 = .lent u m ∨ u0 = .ptr u) ∨ (∃ u, u0 = .ref u) ∧ r.way = [] ∧ r.s = none ∧ (T r.o).node = true) := by
  induction h with
  | tup h1 _ ih =>
    obtain ⟨n, v, t, g1, g2, g3, g4⟩ := refsL_at h1 (by simpa only [refs] using hr)
    obtain ⟨u0, h3, h4⟩ := ih n v t g1 g2 g4; exact ⟨u0, fun p d hp => h3 p _ ((some_false hp).2 _ g3), h4⟩
  | own _ h1 _ ih =>
    obtain ⟨n, v, t, g1, g2, g3, g4⟩ := refsL_at h1 (by simpa only [refs] using hr)
    obtain ⟨u0, h3, h4⟩ := ih n v t g1 g2 g4; exact ⟨u0, fun p d hp => h3 p _ ((some_false hp).2 _ g3), h4⟩
  | alt h0 h1 _ ih =>
    obtain ⟨n, v, t, g1, g2, g3, g4⟩ := refsL_at h1 (by simpa only [refs] using hr)
    obtain ⟨u0, h3, h4⟩ := ih n v t g1 g2 g4; exact ⟨u0, fun p d hp => h3 p _ ((some_false hp).2 _ (in_variant h0 g3)), h4⟩
  | arr _ _ ih =>
    obtain ⟨v, hv, hr⟩ := refsL_mem.mp (by simpa only [refs] using hr)
    obtain ⟨u0, h3, h4⟩ := ih v hv hr; exact ⟨u0, fun p d hp => h3 p _ ((some_false hp).2 _ (by simp [Defs.inside])), h4⟩
  | list _ _ _ ih =>
    obtain ⟨v, hv, hr⟩ := refsL_mem.mp (by simpa only [refs] using hr)
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hv
    obtain ⟨u0, h3, h4⟩ := ih n v (.inl (by rintro rfl; simp [refs] at hr)) hn hr; exact ⟨u0, fun p d hp => h3 p _ ((some_false hp).2 _ (by simp [Defs.inside])), h4⟩
  | lent => exact ⟨_, fun p d hp => (some_false hp).1, .inl ⟨_, _, .inr (.inl rfl)⟩⟩
  | raw => exact ⟨_, fun p d hp => (some_false hp).1, .inl ⟨_, false, .inr (.inr rfl)⟩⟩
  | shared _ _ h1 => rw [refs_ref (by simp)] at hr; rw [List.mem_singleton.mp hr]; exact ⟨_, fun p d hp => (some_false hp).1, .inr ⟨⟨_, rfl⟩, rfl, rfl, h1⟩⟩
  | slice => exact ⟨_, fun p d hp => (some_false hp).1, .inl ⟨_, _, .inl rfl⟩⟩
  | _ => simp [refs] at hr
theorem codes_typed (h : Fits S H T v t) (hr : k ∈ codesOf v) : ∃ u0, (∀ p d, S.D.some_ p d t = false → p u0 = false) ∧ ∃ a r, u0 = .fn a r ∧ k.2 = [] ∨ u0 = .clo a r := by
  induction h with
  | tup h1 _ ih =>
    obtain ⟨n, v, t, g1, g2, g3, g4⟩ := codesL_at h1 (by simpa only [codesOf] using hr)
    obtain ⟨u0, h3, h4⟩ := ih n v t g1 g2 g4; exact ⟨u0, fun p d hp => h3 p _ ((some_false hp).2 _ g3), h4⟩
  | own _ h1 _ ih =>
    obtain ⟨n, v, t, g1, g2, g3, g4⟩ := codesL_at h1 (by simpa only [codesOf] using hr)
    obtain ⟨u0, h3, h4⟩ := ih n v t g1 g2 g4; exact ⟨u0, fun p d hp => h3 p _ ((some_false hp).2 _ g3), h4⟩
  | alt h0 h1 _ ih =>
    obtain ⟨n, v, t, g1, g2, g3, g4⟩ := codesL_at h1 (by simpa only [codesOf] using hr)
    obtain ⟨u0, h3, h4⟩ := ih n v t g1 g2 g4; exact ⟨u0, fun p d hp => h3 p _ ((some_false hp).2 _ (in_variant h0 g3)), h4⟩
  | arr _ _ ih =>
    obtain ⟨v, hv, hr⟩ := codesL_mem.mp (by simpa only [codesOf] using hr)
    obtain ⟨u0, h3, h4⟩ := ih v hv hr; exact ⟨u0, fun p d hp => h3 p _ ((some_false hp).2 _ (by simp [Defs.inside])), h4⟩
  | list _ _ _ ih =>
    obtain ⟨v, hv, hr⟩ := codesL_mem.mp (by simpa only [codesOf] using hr)
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hv
    obtain ⟨u0, h3, h4⟩ := ih n v (.inl (by rintro rfl; simp [codesOf] at hr)) hn hr; exact ⟨u0, fun p d hp => h3 p _ ((some_false hp).2 _ (by simp [Defs.inside])), h4⟩
  | code h1 _ _ _ h5 =>
    simp only [codesOf, List.mem_singleton] at hr; subst hr
    rcases h1 with h1 | h1
    · exact ⟨_, fun p d hp => (some_false hp).1, _, _, .inl ⟨h1, h5 _ _ h1⟩⟩
    · exact ⟨_, fun p d hp => (some_false hp).1, _, _, .inr h1⟩
  | _ => simp [codesOf] at hr
/-- What is said of a value on its way: also that of nodes in it, if it may have any, one loan says that they are nodes. -/
structure Said (g : Call) (ρ : Env) (st : St) (v : Val) (t : Ty) (A : VF) : Prop where
  val : Val' g ρ st v A
  node : shares g.S.D t = true → views g.S.D t = false → refs v ≠ [] → ∃ l ∈ A.loans, l.loc = .node
/-- **Only what the type allows**: nothing that is so is lost. -/
theorem fit_said {c : Cx} {g : Call} (hD : g.S.D = c.D) (hf : Fits g.S false g.T v t) (h : Said g ρ st v t G.v) {P : W → Prop} :
    Tri c P (Judge.fit t G) fun G' w => P w ∧ Said g ρ st v t G'.v ∧ G'.v.has = G.v.has ∧ (G'.young = G.young ∧ G'.sure = G.sure ∧ G'.marks = G.marks) := by
  unfold Judge.fit Judge.fitG
  refine by_read (tri_pure fun w hw => ⟨hw, ?_, rfl, rfl, rfl, rfl⟩)
  rw [← hD]
  have kinds : ∀ r ∈ refs v, views g.S.D t = false → shares g.S.D t = true ∧ r.way = [] ∧ r.s = none ∧ (g.T r.o).node = true := by
    intro r hr hv
    obtain ⟨u0, h1, h2⟩ := refs_typed hf hr
    have h3 := h1 _ _ hv
    rcases h2 with ⟨u, m, rfl | rfl | rfl⟩ | ⟨⟨u, rfl⟩, h2⟩
    · simp at h3
    · simp at h3
    · simp at h3
    · refine ⟨?_, h2⟩
      cases hs : shares g.S.D t with
      | true => rfl
      | false => have := h1 _ _ hs; simp at this
  let F : Loan → Option Loan := fun l => if views g.S.D t then some { l with w := l.w && writes g.S.D t } else if shares g.S.D t && l.loc == .node then some { l with way := [], w := true } else if shares g.S.D t && l.loc == .raw then some l else none
  have mem : ∀ {l' : Loan} {L : List Loan}, l' ∈ L.filterMap F → l' ∈ un [] (L.filterMap F) := fun h => mem_un.mpr (.inr h)
  have key : ∀ r ∈ refs v, ∀ l ∈ G.v.loans, Tells g ρ l r → ∃ l' ∈ un [] (G.v.loans.filterMap F), Tells g ρ l' r ∧ (g.hot l'.loc ∨ Firm g r → g.hot l.loc ∨ Firm g r) := by
    intro r hr l hl ht
    cases hv : views g.S.D t with
    | true => exact ⟨{ l with w := l.w && writes g.S.D t }, mem (List.mem_filterMap.mpr ⟨l, hl, by simp [F, hv]⟩), ht, id⟩
    | false =>
      -- Each of them is of a node.
      obtain ⟨hs, h2, h3, h4⟩ := kinds r hr hv
      obtain ⟨l', h5, h6⟩ := h.node hs hv (List.ne_nil_of_mem hr)
      have hp : Plain g.S.D (g.T r.o).ty r := plain_nil h2 h3
      refine ⟨{ l' with way := [], w := true }, mem (List.mem_filterMap.mpr ⟨l', h5, by simp [F, hv, hs, h6]⟩), ?_, fun _ => .inr ⟨.inr (.inr h4), hp⟩⟩
      refine ⟨⟨r, _, [], ?_, rfl, by simp, fun h _ => h, ⟨_, by rw [h2]; rfl, by rw [h3]; rfl⟩, ?_⟩, fun _ => rfl, fun _ m hm => by simp [insides] at hm⟩
      · show From g ρ l'.loc r; rw [h6]; exact ⟨h4, hp⟩
      · rw [h3]; cases (g.T r.o).ty <;> simp [Along, endOf]
  refine ⟨⟨h.val.empty, h.val.full, fun nb r hr => ?_, fun k hk => ?_, fun e r hr => ?_⟩, fun hs hv hr => ?_⟩
  · obtain ⟨l, h1, h2⟩ := h.val.loans nb r hr
    obtain ⟨l', h3, h4, _⟩ := key r hr l h1 h2; exact ⟨l', h3, h4⟩
  · obtain ⟨u0, h1, a, r, h2⟩ := codes_typed hf hk
    have hc : fns g.S.D t = true := by
      cases hs : fns g.S.D t with
      | true => rfl
      | false => have := h1 _ _ hs; rcases h2 with ⟨rfl, _⟩ | rfl <;> simp at this
    obtain ⟨h3, h4⟩ := h.val.codes k hk
    refine ⟨by simp only [hc, ite_true]; exact h3, fun nb p hp => ?_⟩
    have hv : views g.S.D t = true := by
      rcases h2 with ⟨_, h2⟩ | rfl
      · rw [h2] at hp; simp at hp
      · cases hs : views g.S.D t with
        | true => rfl
        | false => have := h1 _ _ hs; simp at this
    obtain ⟨l, h5, h6⟩ := h4 nb p hp
    exact ⟨{ l with w := l.w && writes g.S.D t }, mem (List.mem_filterMap.mpr ⟨l, h5, by simp [F, hv]⟩), h6⟩
  · obtain ⟨l, h1, h2, h5⟩ := h.val.good e r hr
    obtain ⟨l', h3, h4, h6⟩ := key r hr l h1 h2; exact ⟨l', h3, h4, fun e => h5 (h6 e)⟩
  · obtain ⟨l, h1, h2⟩ := h.node hs hv hr
    exact ⟨{ l with way := [], w := true }, mem (List.mem_filterMap.mpr ⟨l, h1, by simp [F, hv, hs, h2]⟩), h2⟩
/-- The same, without a word on the judge. -/
theorem said_fit {c : Cx} {g : Call} {G : Got} (hD : g.S.D = c.D) (hf : Fits g.S false g.T v t) (h : Said g ρ st v t G.v) : Said g ρ st v t (fitG c.D t G).v ∧ (fitG c.D t G).v.has = G.v.has :=
  have := (fit_said (P := fun _ => True) hD hf h).spec { f := default } trivial ⟨rfl, ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => by first | exact h | exact mem_un.mpr (.inl h) | cases h⟩, fun _ _ h => (nomatch h), fun _ h => (nomatch h)⟩
  ⟨this.2.1, this.2.2.1⟩
end Ku.Cover
