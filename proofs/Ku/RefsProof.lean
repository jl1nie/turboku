import Ku.Refs
/-! # What passes the rule uses no node that is gone -/
namespace Ku.Refs
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
theorem get_some {α : Type} {ρ : List (Option α)} {x : Nat} {r : α} : get ρ x = some r ↔ ρ[x]? = some (some r) := by
  unfold get
  cases h : ρ[x]? with
  | none => simp
  | some v => cases v <;> simp
theorem get_set {α : Type} {ρ : List (Option α)} {x y : Nat} {v : Option α} (hx : x < ρ.length) : get (ρ.set x v) y = if y = x then v else get ρ y := by
  unfold get
  by_cases h : y = x
  · subst h; rw [List.getElem?_set_self hx, if_pos rfl]; rfl
  · rw [List.getElem?_set_ne (Ne.symm h), if_neg h]

/-! ## Types -/
structure TOK (T : Types) : Prop where
  lt : ∀ {t p : Nat}, p ∈ T.fld t → t < T.n ∧ p < T.n
  part : ∀ {t p w : Nat}, p ∈ T.fld t → T.tr p w = true → T.tr t w = true
theorem fld_lt {T : Types} {t p : Nat} (h : p ∈ T.fld t) : t < T.n := by
  unfold Types.fld at h; unfold Types.n
  by_cases hl : t < T.flds.length
  · exact hl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hl)] at h; simp at h
theorem tok {T : Types} (h : T.good = true) : TOK T := by
  unfold Types.good at h
  rw [List.all_eq_true] at h
  have h1 : ∀ {t p : Nat}, p ∈ T.fld t → p < T.n ∧ ∀ w, w < T.n → T.tr p w = true → T.tr t w = true := by
    intro t p hp
    have := h t (List.mem_range.2 (fld_lt hp))
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at this
    refine ⟨(this p hp).1, fun w hw ht => ?_⟩
    rcases (this p hp).2 w hw with h2 | h2
    · rw [h2] at ht; cases ht
    · exact h2
  have h2 : ∀ (k p w : Nat), T.trF k p w = true → w = p ∨ w < T.n := by
    intro k
    induction k with
    | zero => intro p w hw; simp [Types.trF] at hw; exact .inl hw.symm
    | succ k ih =>
      intro p w hw
      simp only [Types.trF, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hw
      rcases hw with hw | ⟨q, hq, hw⟩
      · exact .inl hw.symm
      · rcases ih q w hw with e | e
        · exact .inr (e ▸ (h1 hq).1)
        · exact .inr e
  refine ⟨fun hp => ⟨fld_lt hp, (h1 hp).1⟩, fun {t p w} hp hw => (h1 hp).2 w ?_ hw⟩
  rcases h2 _ _ _ hw with e | e
  · exact e ▸ (h1 hp).1
  · exact e
theorem tr_refl {T : Types} (t : Nat) : T.tr t t = true := by
  unfold Types.tr
  cases T.n with
  | zero => simp [Types.trF]
  | succ k => simp [Types.trF]
theorem trF_trans {T : Types} (G : TOK T) : ∀ (k : Nat) {t u w : Nat}, T.trF k t u = true → T.tr u w = true → T.tr t w = true := by
  intro k
  induction k with
  | zero => intro t u w h hw; simp [Types.trF] at h; exact h ▸ hw
  | succ k ih =>
    intro t u w h hw
    simp only [Types.trF, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
    rcases h with h | ⟨p, hp, h⟩
    · exact h ▸ hw
    · exact G.part hp (ih h hw)
theorem tr_step {T : Types} (G : TOK T) {t u p : Nat} (h : T.tr t u = true) (hp : p ∈ T.fld u) : T.tr t p = true :=
  trF_trans G _ h (G.part hp (tr_refl p))
theorem free_step {T : Types} (G : TOK T) {t p : Nat} (h : T.free t = true) (hp : p ∈ T.fld t) : T.free p = true := by
  unfold Types.free at *
  rw [List.all_eq_true] at *
  intro u hu
  have := h u hu
  rw [Bool.or_eq_true, Bool.not_eq_true'] at *
  rcases this with h1 | h1
  · cases hpu : T.tr p u with
    | false => exact .inl rfl
    | true => rw [G.part hp hpu] at h1; cases h1
  · exact .inr h1
theorem free_marked {T : Types} {t : Nat} (h : T.free t = true) (ht : t < T.n) : T.marked (T.arena t) = false := by
  unfold Types.free at h
  rw [List.all_eq_true] at h
  have := h t (List.mem_range.2 ht)
  simpa [tr_refl] using this
theorem reach_of {T : Types} {t u : Nat} (h : T.tr t u = true) (hu : u < T.n) : T.reach t (T.arena u) = true := by
  unfold Types.reach
  rw [List.any_eq_true]
  exact ⟨u, List.mem_range.2 hu, by simp [h]⟩

/-! ## What always holds -/
structure WF (T : Types) (st : State) : Prop where
  ty : ∀ q, q < st.next → st.ty q < T.n
  fld : ∀ q i r, q < st.next → get (st.fld q) i = some r → r < st.next ∧ (T.fld (st.ty q))[i]? = some (st.ty r)
  /-- Memory without marks never goes. -/
  free : ∀ q, q < st.next → T.free (st.ty q) = true → st.live q = true
/-- Living nodes that following fields does not leave; leaving to memory without marks is allowed. -/
def Cl (T : Types) (st : State) (S : Nat → Prop) : Prop :=
  ∀ q, S q → q < st.next ∧ st.live q = true ∧ ∀ i r, get (st.fld q) i = some r → S r ∨ T.free (st.ty r) = true
/-- The marks that are held: of which memory, and from which number on. -/
abbrev Marks := List (Nat × Nat)
/-- As far as memory `a` goes, it came before mark number `k`. -/
def Lv.upto (l : Lv) (a k : Nat) : Prop := ∀ e, e ∈ l → e.1 = none ∨ e.1 = some a → e.2 ≤ k
def VOK (T : Types) (st : State) (M : Marks) (t : Nat) (l : Lv) (r : Nat) : Prop :=
  r < st.next ∧ st.ty r = t ∧ ∃ S, Cl T st S ∧ (S r ∨ T.free t = true) ∧ (∀ q, S q → T.tr t (st.ty q) = true) ∧
    ∀ q, S q → ∀ (k a n : Nat), l.upto a k → M[k]? = some (a, n) → T.arena (st.ty q) = a → q < n
structure Env (T : Types) (st : State) (M : Marks) (Γ : List Nat) (A : Abs) (ρ : Vars) : Prop where
  lr : ρ.length = Γ.length
  la : A.length = Γ.length
  ok : ∀ x l r t, get A x = some l → get ρ x = some r → Γ[x]? = some t → VOK T st M t l r
structure Step (T : Types) (st st' : State) : Prop where
  next : st.next ≤ st'.next
  live : ∀ q, q < st.next → st'.live q = st.live q
  ty : ∀ q, q < st.next → st'.ty q = st.ty q
  fld : ∀ q i r, q < st.next → get (st'.fld q) i = some r → get (st.fld q) i = some r ∨ T.free (st'.ty r) = true
theorem Step.refl {T : Types} (st : State) : Step T st st :=
  ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ h => .inl h⟩
theorem Step.trans {T : Types} {a b c : State} (_w : WF T a) (h : Step T a b) (h' : Step T b c) (wb : WF T b) : Step T a c where
  next := Nat.le_trans h.next h'.next
  live q hq := (h'.live q (Nat.lt_of_lt_of_le hq h.next)).trans (h.live q hq)
  ty q hq := (h'.ty q (Nat.lt_of_lt_of_le hq h.next)).trans (h.ty q hq)
  fld q i r hq hr := by
    have hqb := Nat.lt_of_lt_of_le hq h.next
    rcases h'.fld q i r hqb hr with h1 | h1
    · rcases h.fld q i r hq h1 with h2 | h2
      · exact .inl h2
      · rw [← h'.ty r (wb.fld q i r hqb h1).1] at h2; exact .inr h2
    · exact .inr h1
theorem Cl.step {T : Types} {st st' : State} {S : Nat → Prop} (h : Cl T st S) (w : WF T st) (hs : Step T st st') : Cl T st' S := by
  intro q hq
  obtain ⟨h1, h2, h3⟩ := h q hq
  refine ⟨Nat.lt_of_lt_of_le h1 hs.next, (hs.live q h1).trans h2, fun i r hr => ?_⟩
  rcases hs.fld q i r h1 hr with h4 | h4
  · rcases h3 i r h4 with h5 | h5
    · exact .inl h5
    · rw [← hs.ty r (w.fld q i r h1 h4).1] at h5; exact .inr h5
  · exact .inr h4
theorem VOK.step {T : Types} {st st' : State} {M t l r} (h : VOK T st M t l r) (w : WF T st) (hs : Step T st st') : VOK T st' M t l r := by
  obtain ⟨h1, h2, S, h3, h4, h5, h6⟩ := h
  refine ⟨Nat.lt_of_lt_of_le h1 hs.next, (hs.ty r h1).trans h2, S, h3.step w hs, h4, ?_, ?_⟩
  · intro q hq; rw [hs.ty q (h3 q hq).1]; exact h5 q hq
  · intro q hq k a n hk hm ha; rw [hs.ty q (h3 q hq).1] at ha; exact h6 q hq k a n hk hm ha
def Le (l l' : Lv) : Prop := ∀ e, e ∈ l → ∃ f, f ∈ l' ∧ (f.1 = none ∨ f.1 = e.1) ∧ e.2 ≤ f.2
theorem Le.upto {l l' : Lv} (h : Le l l') {a k : Nat} (hu : l'.upto a k) : l.upto a k := by
  intro e he hm
  obtain ⟨f, hf, h1, h2⟩ := h e he
  refine Nat.le_trans h2 (hu f hf ?_)
  rcases h1 with h1 | h1
  · exact .inl h1
  · rw [h1]; exact hm
theorem Le.sub {l l' : Lv} (h : ∀ e, e ∈ l → e ∈ l') : Le l l' := fun e he => ⟨e, h e he, .inr rfl, Nat.le_refl _⟩
theorem VOK.mono {T : Types} {st M t l l' r} (h : VOK T st M t l r) (hl : Le l l') : VOK T st M t l' r := by
  obtain ⟨h1, h2, S, h3, h4, h5, h6⟩ := h
  exact ⟨h1, h2, S, h3, h4, h5, fun q hq k a n hk => h6 q hq k a n (hl.upto hk)⟩
theorem no_mark {M : Marks} {k a n : Nat} (h : M.length ≤ k) (hm : M[k]? = some (a, n)) : False := by
  rw [List.getElem?_eq_none h] at hm; cases hm
/-- What came just now says nothing about the marks that are held. -/
theorem VOK.now {T : Types} {st t r} {M : Marks} (h : ∃ N l, VOK T st N t l r) : VOK T st M t (Refs.now M.length) r := by
  obtain ⟨N, l, h1, h2, S, h3, h4, h5, _⟩ := h
  exact ⟨h1, h2, S, h3, h4, h5, fun q _ k a n hk hm _ => (no_mark (hk (none, M.length) (by simp [Refs.now]) (.inl rfl)) hm).elim⟩
theorem VOK.none {T : Types} {st t r N l} (h : VOK T st N t l r) : VOK T st [] t [] r := by
  obtain ⟨h1, h2, S, h3, h4, h5, _⟩ := h
  exact ⟨h1, h2, S, h3, h4, h5, fun q _ k a n _ hm => by simp at hm⟩
theorem VOK.live {T : Types} {st M t l r} (h : VOK T st M t l r) (w : WF T st) : st.live r = true := by
  obtain ⟨h1, h2, S, h3, h4, _⟩ := h
  rcases h4 with h4 | h4
  · exact (h3 r h4).2.1
  · exact w.free r h1 (h2 ▸ h4)
theorem Env.step {T : Types} {st st' M Γ A ρ} (h : Env T st M Γ A ρ) (w : WF T st) (hs : Step T st st') : Env T st' M Γ A ρ :=
  ⟨h.lr, h.la, fun x l r t h1 h2 h3 => (h.ok x l r t h1 h2 h3).step w hs⟩
theorem Env.set {T : Types} {st M Γ A ρ x l v} (h : Env T st M Γ A ρ)
    (hv : ∀ l' r t, l = some l' → v = some r → Γ[x]? = some t → VOK T st M t l' r) : Env T st M Γ (A.set x l) (ρ.set x v) := by
  refine ⟨by simp [h.lr], by simp [h.la], fun y l' r t h1 h2 h3 => ?_⟩
  have hy : y < Γ.length := (List.getElem?_eq_some_iff.1 h3).1
  by_cases hx : x < Γ.length
  · rw [get_set (h.la ▸ hx)] at h1
    rw [get_set (h.lr ▸ hx)] at h2
    by_cases he : y = x
    · subst he; rw [if_pos rfl] at h1 h2; exact hv l' r t h1 h2 h3
    · rw [if_neg he] at h1 h2; exact h.ok y l' r t h1 h2 h3
  · rw [List.set_eq_of_length_le (h.la ▸ Nat.le_of_not_lt hx)] at h1
    rw [List.set_eq_of_length_le (h.lr ▸ Nat.le_of_not_lt hx)] at h2
    exact h.ok y l' r t h1 h2 h3
theorem le1_some {a : Option Lv} {l : Lv} (h : le1 a (some l) = true) : ∃ l', a = some l' ∧ Le l' l := by
  cases a with
  | none => simp [le1] at h
  | some l' =>
    refine ⟨l', rfl, fun e he => ?_⟩
    simp only [le1, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨f, hf, h1, h2⟩ := h e he
    exact ⟨f, hf, h1, h2⟩
theorem le_refl (A : Abs) : le A A = true := by
  simp only [le, Bool.and_eq_true, beq_self_eq_true, List.all_eq_true, true_and]
  intro i _
  cases get A i with
  | none => rfl
  | some l =>
    simp only [le1, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact fun e he => ⟨e, he, .inr rfl, Nat.le_refl _⟩
theorem Env.weaken {T : Types} {st M Γ A B ρ} (h : Env T st M Γ A ρ) (hl : le A B = true) : Env T st M Γ B ρ := by
  simp only [le, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hl
  refine ⟨h.lr, hl.1 ▸ h.la, fun x l r t h1 h2 h3 => ?_⟩
  have hx : x < A.length := h.la ▸ (List.getElem?_eq_some_iff.1 h3).1
  have := hl.2 x hx
  rw [h1] at this
  obtain ⟨l', h4, h5⟩ := le1_some this
  exact (h.ok x l' r t h4 h2 h3).mono h5
theorem get_join {A B : Abs} {x : Nat} {l : Lv} (h : get (join A B) x = some l) :
    ∃ a b, get A x = some a ∧ get B x = some b ∧ Le a l ∧ Le b l := by
  rw [get_some] at h
  unfold join at h
  rw [List.getElem?_zipWith] at h
  cases ha : A[x]? with
  | none => rw [ha] at h; simp at h
  | some a =>
    cases hb : B[x]? with
    | none => rw [ha, hb] at h; simp at h
    | some b =>
      rw [ha, hb] at h
      simp at h
      cases a with
      | none => simp [join1] at h
      | some a =>
        cases b with
        | none => simp [join1] at h
        | some b =>
          simp only [join1, Option.some.injEq] at h
          exact ⟨a, b, get_some.2 ha, get_some.2 hb, h ▸ Le.sub fun e he => List.mem_append_left _ he, h ▸ Le.sub fun e he => List.mem_append_right _ he⟩
theorem Env.joinl {T : Types} {st M Γ A B ρ} (h : Env T st M Γ A ρ) (hl : B.length = Γ.length) : Env T st M Γ (join A B) ρ := by
  refine ⟨h.lr, by simp [join, h.la, hl], fun x l r t h1 h2 h3 => ?_⟩
  obtain ⟨a, b, e1, _, e3, _⟩ := get_join h1
  exact (h.ok x a r t e1 h2 h3).mono e3
theorem Env.joinr {T : Types} {st M Γ A B ρ} (h : Env T st M Γ B ρ) (hl : A.length = Γ.length) : Env T st M Γ (join A B) ρ := by
  refine ⟨h.lr, by simp [join, h.la, hl], fun x l r t h1 h2 h3 => ?_⟩
  obtain ⟨a, b, _, e2, _, e4⟩ := get_join h1
  exact (h.ok x b r t e2 h2 h3).mono e4
theorem coin_ok {T : Types} {st : State} (w : WF T st) : WF T st.coin.2 ∧ Step T st st.coin.2 := by
  unfold State.coin
  split
  · exact ⟨w, Step.refl _⟩
  · exact ⟨⟨w.ty, w.fld, w.free⟩, ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ h => .inl h⟩⟩

/-! ## The proof itself -/
def Outcome (T : Types) (st : State) (M : Marks) (Γ : List Nat) (A : Abs) : Res → Prop
  | .bad => False
  | .out => True
  | .ok st' ρ' => WF T st' ∧ Step T st st' ∧ Env T st' M Γ A ρ'
def MOK (T : Types) (st : State) (M : Marks) : Prop := ∀ (k a n : Nat), M[k]? = some (a, n) → T.marked a = true ∧ n ≤ st.next
def SoundAt (pr : Prog) (n : Nat) : Prop :=
  ∀ Γ M A A' s st ρ, chk pr (rule pr.types) Γ M.length A s = some A' → WF pr.types st → MOK pr.types st M →
    Env pr.types st M Γ A ρ → Outcome pr.types st M Γ A' (run pr n Γ s st ρ)
theorem Outcome.pre {T : Types} {st st1 M Γ A r} (w : WF T st) (h : Step T st st1) (hw : WF T st1) (ho : Outcome T st1 M Γ A r) :
    Outcome T st M Γ A r := by
  cases r with
  | bad => exact ho
  | out => trivial
  | ok s ρ => exact ⟨ho.1, h.trans w ho.2.1 hw, ho.2.2⟩
theorem Outcome.bind {T : Types} {st M Γ A Γ' M' B} {r : Res} {f : State → Vars → Res} (w : WF T st) (h : Outcome T st M Γ A r)
    (hf : ∀ s ρ, WF T s → Step T st s → Env T s M Γ A ρ → Outcome T s M' Γ' B (f s ρ)) : Outcome T st M' Γ' B (r.bind f) := by
  cases r with
  | bad => exact h
  | out => trivial
  | ok s ρ => exact (hf s ρ h.1 h.2.1 h.2.2).pre w h.2.1 h.1
theorem MOK.step {T : Types} {st st' M} (h : MOK T st M) (hs : Step T st st') : MOK T st' M :=
  fun k a n hk => ⟨(h k a n hk).1, Nat.le_trans (h k a n hk).2 hs.next⟩
theorem okVar_ok {T : Types} {st M Γ A ρ t x r} (h : Env T st M Γ A ρ) (ho : okVar Γ A t x = true) (hr : get ρ x = some r) :
    Γ[x]? = some t ∧ ∃ l, VOK T st M t l r := by
  simp only [okVar, Bool.and_eq_true, beq_iff_eq] at ho
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 ho.2
  exact ⟨ho.1, l, h.ok x l r t hl hr ho.1⟩
theorem okVar_lv {T : Types} {st M Γ A ρ t x r} (h : Env T st M Γ A ρ) (ho : okVar Γ A t x = true) (hr : get ρ x = some r) :
    VOK T st M t ((get A x).getD []) r := by
  simp only [okVar, Bool.and_eq_true, beq_iff_eq] at ho
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 ho.2
  rw [hl]; exact h.ok x l r t hl hr ho.1
theorem okFlds_ok {T : Types} {st M Γ A ρ} (h : Env T st M Γ A ρ) : ∀ {ts ys}, okFlds Γ A ts ys = true →
    ∀ i r, get (ys.map fun y => y.bind (get ρ)) i = some r → ∃ t, ts[i]? = some t ∧ VOK T st M t (put A ys) r
  | [], [], _, i, r, hr => by simp [get] at hr
  | t :: ts, some x :: xs, ho, i, r, hr => by
    simp only [okFlds, Bool.and_eq_true] at ho
    cases i with
    | zero =>
      have hr' : get ρ x = some r := by simpa [get] using hr
      exact ⟨t, by simp, (okVar_lv h ho.1 hr').mono (Le.sub fun e he => by simp only [put, List.flatMap_cons]; exact List.mem_append_left _ he)⟩
    | succ i =>
      obtain ⟨t', h1, h2⟩ := okFlds_ok h ho.2 i r (by simpa [get] using hr)
      exact ⟨t', by simpa using h1, h2.mono (Le.sub fun e he => by simp only [put, List.flatMap_cons]; exact List.mem_append_right _ he)⟩
  | _ :: ts, none :: xs, ho, i, r, hr => by
    simp only [okFlds] at ho
    cases i with
    | zero => simp [get] at hr
    | succ i =>
      obtain ⟨t', h1, h2⟩ := okFlds_ok h ho i r (by simpa [get] using hr)
      exact ⟨t', by simpa using h1, h2.mono (Le.sub fun e he => by simp only [put, List.flatMap_cons]; exact List.mem_append_right _ he)⟩
  | [], _ :: _, ho, _, _, _ => by simp [okFlds] at ho
  | _ :: _, [], ho, _, _, _ => by simp [okFlds] at ho
theorem okVars_ok {T : Types} {st M Γ A ρ} (h : Env T st M Γ A ρ) : ∀ {ts xs}, okVars Γ A ts xs = true → xs.length = ts.length ∧
    ∀ i r t, get (xs.map (get ρ)) i = some r → ts[i]? = some t → ∃ l, VOK T st M t l r
  | [], [], _ => ⟨rfl, fun i r t hr => by simp [get] at hr⟩
  | t :: ts, x :: xs, ho => by
    simp only [okVars, Bool.and_eq_true] at ho
    obtain ⟨h1, h2⟩ := okVars_ok h ho.2
    refine ⟨by simp [h1], fun i r t' hr ht => ?_⟩
    cases i with
    | zero =>
      have hr' : get ρ x = some r := by simpa [get] using hr
      simp at ht; subst ht
      exact (okVar_ok h ho.1 hr').2
    | succ i => exact h2 i r t' (by simpa [get] using hr) (by simpa using ht)
  | [], _ :: _, ho => by simp [okVars] at ho
  | _ :: _, [], ho => by simp [okVars] at ho
theorem make_ok {T : Types} (G : TOK T) {st M Γ A ρ x t ys} (w : WF T st) (h : Env T st M Γ A ρ) (hx : Γ[x]? = some t) (ht : t < T.n)
    (ho : okFlds Γ A (T.fld t) ys = true) :
    Outcome T st M Γ (A.set x (some ((some (T.arena t), M.length) :: put A ys))) (.ok (st.make t (ys.map fun y => y.bind (get ρ))) (ρ.set x (some st.next))) := by
  have hne : ∀ q, q < st.next → q ≠ st.next := fun q hq => Nat.ne_of_lt hq
  have hstep : Step T st (st.make t (ys.map fun y => y.bind (get ρ))) := by
    refine ⟨by simp [State.make], fun q hq => ?_, fun q hq => ?_, fun q i r hq hr => ?_⟩
    · simp [State.make, hne q hq]
    · simp [State.make, hne q hq]
    · simp only [State.make, if_neg (hne q hq)] at hr; exact .inl hr
  have hcase : ∀ q, q < (st.make t (ys.map fun y => y.bind (get ρ))).next → q < st.next ∨ q = st.next := by
    intro q hq; simp only [State.make] at hq; omega
  have hwf : WF T (st.make t (ys.map fun y => y.bind (get ρ))) := by
    refine ⟨fun q hq => ?_, fun q i r hq hr => ?_, fun q hq hf => ?_⟩
    · rcases hcase q hq with h1 | h1
      · rw [hstep.ty q h1]; exact w.ty q h1
      · subst h1; simp [State.make, ht]
    · rcases hcase q hq with h1 | h1
      · simp only [State.make, if_neg (hne q h1)] at hr
        obtain ⟨h2, h3⟩ := w.fld q i r h1 hr
        rw [hstep.ty q h1, hstep.ty r h2]
        exact ⟨Nat.lt_of_lt_of_le h2 hstep.next, h3⟩
      · subst h1
        simp only [State.make, if_true] at hr
        obtain ⟨t', h2, h3, h4, _⟩ := okFlds_ok h ho i r hr
        rw [hstep.ty r h3, h4]
        exact ⟨Nat.lt_of_lt_of_le h3 hstep.next, by simpa [State.make] using h2⟩
    · rcases hcase q hq with h1 | h1
      · rw [hstep.ty q h1] at hf; rw [hstep.live q h1]; exact w.free q h1 hf
      · subst h1; simp [State.make]
  refine ⟨hwf, hstep, (h.step w hstep).set ?_⟩
  intro l' r t' hl hr ht'
  cases hl; cases hr
  rw [hx] at ht'; cases ht'
  refine ⟨by simp [State.make], by simp [State.make], fun q => q = st.next ∨ ∃ S, Cl T st S ∧ (∀ q', S q' → T.tr t (st.ty q') = true) ∧ (∀ q', S q' → ∀ (k a n : Nat), (put A ys).upto a k → M[k]? = some (a, n) → T.arena (st.ty q') = a → q' < n) ∧ S q, ?_, .inl (.inl rfl), ?_, ?_⟩
  · rintro q (rfl | ⟨S, h1, h2, h0, h3⟩)
    · refine ⟨by simp [State.make], by simp [State.make], fun i r hr => ?_⟩
      simp only [State.make, if_true] at hr
      obtain ⟨t', h2, h3, h4, S, h5, h6, h7, h8⟩ := okFlds_ok h ho i r hr
      rcases h6 with h6 | h6
      · exact .inl (.inr ⟨S, h5, fun q' hq' => G.part (List.mem_of_getElem? h2) (h7 q' hq'), h8, h6⟩)
      · refine .inr ?_; rw [hstep.ty r h3, h4]; exact h6
    · obtain ⟨h4, h5, h6⟩ := h1.step w hstep q h3
      refine ⟨h4, h5, fun i r hr => ?_⟩
      rcases h6 i r hr with h7 | h7
      · exact .inl (.inr ⟨S, h1, h2, h0, h7⟩)
      · exact .inr h7
  · rintro q (rfl | ⟨S, h1, h2, h0, h3⟩)
    · simp [State.make, tr_refl]
    · rw [hstep.ty q (h1 q h3).1]; exact h2 q h3
  · rintro q (rfl | ⟨S, h1, h2, h0, h3⟩) k a n hk hm ha
    · have : T.arena t = a := by simpa [State.make] using ha
      exact (no_mark (hk (some (T.arena t), M.length) (by simp) (.inr (by rw [this]))) hm).elim
    · rw [hstep.ty q (h1 q h3).1] at ha
      exact h0 q h3 k a n (fun e he => hk e (List.mem_cons_of_mem _ he)) hm ha
theorem read_ok {T : Types} (G : TOK T) {st M t l r i u r'} (w : WF T st) (h : VOK T st M t l r) (hi : (T.fld t)[i]? = some u)
    (hr : get (st.fld r) i = some r') : VOK T st M u (Refs.now M.length) r' := by
  obtain ⟨h1, h2, S, h3, h4, h5, _⟩ := h
  obtain ⟨h7, h8⟩ := w.fld r i r' h1 hr
  rw [h2, hi] at h8
  have hu : st.ty r' = u := (Option.some.inj h8).symm
  refine ⟨h7, hu, fun q => S q ∧ T.tr u (st.ty q) = true, ?_, ?_, fun q hq => hq.2, ?_⟩
  · intro q hq
    obtain ⟨e1, e2, e3⟩ := h3 q hq.1
    refine ⟨e1, e2, fun j s hs => ?_⟩
    rcases e3 j s hs with e4 | e4
    · exact .inl ⟨e4, tr_step G hq.2 (List.mem_of_getElem? (w.fld q j s e1 hs).2)⟩
    · exact .inr e4
  · rcases h4 with h4 | h4
    · rcases (h3 r h4).2.2 i r' hr with e | e
      · exact .inl ⟨e, by rw [hu]; exact tr_refl u⟩
      · exact .inr (hu ▸ e)
    · exact .inr (free_step G h4 (List.mem_of_getElem? hi))
  · intro q _ k a n hk hm _
    exact (no_mark (hk (none, M.length) (by simp [Refs.now]) (.inl rfl)) hm).elim
theorem put_ok {T : Types} {st : State} {r i v} (w : WF T st) (hr : r < st.next)
    (hv : ∀ r', v = some r' → r' < st.next ∧ (T.fld (st.ty r))[i]? = some (st.ty r') ∧ T.free (st.ty r') = true) :
    WF T (st.put r i v) ∧ Step T st (st.put r i v) := by
  have key : ∀ q j r', get ((st.put r i v).fld q) j = some r' → get (st.fld q) j = some r' ∨ (q = r ∧ j = i ∧ v = some r') := by
    intro q j r' h
    simp only [State.put] at h
    split at h
    · next he =>
      subst he
      by_cases hl : i < (st.fld q).length
      · rw [get_set hl] at h
        split at h
        · next e => exact .inr ⟨rfl, e, h⟩
        · exact .inl h
      · rw [List.set_eq_of_length_le (Nat.le_of_not_lt hl)] at h; exact .inl h
    · exact .inl h
  refine ⟨⟨w.ty, fun q j r' hq h => ?_, w.free⟩, ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun q j r' hq h => ?_⟩⟩
  · rcases key q j r' h with h1 | ⟨rfl, rfl, h1⟩
    · exact w.fld q j r' hq h1
    · exact ⟨(hv r' h1).1, (hv r' h1).2.1⟩
  · rcases key q j r' h with h1 | ⟨rfl, rfl, h1⟩
    · exact .inl h1
    · exact .inr (hv r' h1).2.2
theorem stay_ok {T : Types} {st st1 : State} {M : Marks} {Γ B ρ a} (hw : WF T st1) (hs : Step T st st1)
    (h : Env T st1 (M ++ [(a, st.next)]) Γ B ρ) : Outcome T st M Γ (ending (rule T) Γ a M.length B) (.ok st1 ρ) := by
  refine ⟨hw, hs, ⟨h.lr, by simp [ending, h.la], fun x l r t h1 h2 h3 => ?_⟩⟩
  rw [get_some] at h1
  unfold ending at h1
  rw [List.getElem?_mapIdx] at h1
  cases hb : B[x]? with
  | none => rw [hb] at h1; simp at h1
  | some v =>
    rw [hb] at h1
    simp only [Option.map_some, Option.some.injEq] at h1
    cases v with
    | none => simp at h1
    | some l0 =>
      simp only at h1
      split at h1
      · cases h1
      · cases h1
        obtain ⟨e1, e2, S, e3, e4, e5, e6⟩ := h.ok x l0 r t (get_some.2 hb) h2 h3
        refine ⟨e1, e2, S, e3, e4, e5, fun q hq k a' n hk hm => ?_⟩
        have hkm : k < M.length := (List.getElem?_eq_some_iff.1 hm).1
        exact e6 q hq k a' n (fun e he hme => by
          have := hk (e.1, min e.2 M.length) (List.mem_map.2 ⟨e, he, rfl⟩) hme
          simp only at this; omega) (by rw [List.getElem?_append_left hkm]; exact hm)
theorem back_ok {T : Types} {st st1 : State} {M : Marks} {Γ B ρ a} (_w : WF T st) (hw : WF T st1) (hs : Step T st st1) (ha : T.marked a = true)
    (h : Env T st1 (M ++ [(a, st.next)]) Γ B ρ) :
    Outcome T st M Γ (ending (rule T) Γ a M.length B) (.ok (st1.back T a st.next) ρ) := by
  have hstep : Step T st (st1.back T a st.next) := by
    refine ⟨hs.next, fun q hq => ?_, hs.ty, hs.fld⟩
    simp only [State.back]
    rw [if_neg (fun hc => absurd hq (Nat.not_lt.2 hc.1))]
    exact hs.live q hq
  refine ⟨⟨hw.ty, hw.fld, fun q hq hf => ?_⟩, hstep, ⟨h.lr, by simp [ending, h.la], fun x l r t h1 h2 h3 => ?_⟩⟩
  · simp only [State.back] at hf ⊢
    rw [if_neg]
    · exact hw.free q hq hf
    · intro hc
      have := free_marked hf (hw.ty q hq)
      rw [hc.2, ha] at this; cases this
  · rw [get_some] at h1
    unfold ending at h1
    rw [List.getElem?_mapIdx] at h1
    cases hb : B[x]? with
    | none => rw [hb] at h1; simp at h1
    | some v =>
      rw [hb] at h1
      simp only [Option.map_some, Option.some.injEq] at h1
      cases v with
      | none => simp at h1
      | some l0 =>
        simp only at h1
        split at h1
        · cases h1
        · next hn0 =>
          cases h1
          have hn : ∀ e, e ∈ l0 → ¬ gone (rule T) (Γ.getD x 0) a M.length e = true := fun e he hg => hn0 (List.any_eq_true.2 ⟨e, he, hg⟩)
          obtain ⟨e1, e2, S, e3, e4, e5, e6⟩ := h.ok x l0 r t (get_some.2 hb) h2 h3
          refine ⟨e1, e2, S, ?_, e4, e5, ?_⟩
          · intro q hq
            obtain ⟨f1, f2, f3⟩ := e3 q hq
            refine ⟨f1, ?_, f3⟩
            simp only [State.back]
            rw [if_neg]
            · exact f2
            · rintro ⟨hc1, hc2⟩
              have hd : Γ.getD x 0 = t := by rw [List.getD_eq_getElem?_getD, h3]; rfl
              refine absurd (e6 q hq M.length a st.next (fun e he hm => Nat.le_of_not_lt fun hlt => hn e he ?_) (by simp) hc2) (Nat.not_lt.2 hc1)
              simp only [gone, Bool.and_eq_true, decide_eq_true_eq]
              refine ⟨hlt, ?_⟩
              rcases hm with hm | hm
              · rw [hm, hd, ← hc2]; exact reach_of (e5 q hq) (hw.ty q f1)
              · rw [hm]; simp
          · intro q hq k a' n hk hm
            have hkm : k < M.length := (List.getElem?_eq_some_iff.1 hm).1
            exact e6 q hq k a' n (fun e he hme => by
              have := hk (e.1, min e.2 M.length) (List.mem_map.2 ⟨e, he, rfl⟩) hme
              simp only at this; omega) (by rw [List.getElem?_append_left hkm]; exact hm)
theorem chk_len {pr : Prog} {R : Rule} {Γ : List Nat} : ∀ {s : Stmt} {d : Nat} {A A' : Abs}, chk pr R Γ d A s = some A' →
    A.length = Γ.length → A'.length = Γ.length := by
  intro s
  induction s with
  | skip => intro d A A' h hl; simp only [chk, Option.some.injEq] at h; exact h ▸ hl
  | seq a b iha ihb =>
    intro d A A' h hl; simp only [chk] at h; split at h
    · next B hB => exact ihb h (iha hB hl)
    · cases h
  | choice a b iha ihb =>
    intro d A A' h hl; simp only [chk] at h; split at h
    · next B C hB hC => cases h; simp [join, iha hB hl, ihb hC hl]
    · cases h
  | loop I a ih =>
    intro d A A' h hl; simp only [chk] at h; split at h
    · split at h
      · next hle => cases h; simp only [le, Bool.and_eq_true, beq_iff_eq] at hle; exact hle.1.1 ▸ hl
      · cases h
    · cases h
  | new x ys => intro d A A' h hl; simp only [chk] at h; split at h <;> (try split at h) <;> cases h; simp [hl]
  | copy x y => intro d A A' h hl; simp only [chk] at h; split at h <;> cases h; simp [hl]
  | read x y i => intro d A A' h hl; simp only [chk] at h; split at h <;> (try split at h) <;> cases h; simp [hl]
  | use x => intro d A A' h hl; simp only [chk] at h; split at h <;> cases h; exact hl
  | set x i y => intro d A A' h hl; simp only [chk] at h; split at h <;> (try split at h) <;> cases h; exact hl
  | call x f ys => intro d A A' h hl; simp only [chk] at h; split at h <;> (try split at h) <;> cases h; simp [hl]
  | mark a s ih =>
    intro d A A' h hl; simp only [chk] at h; split at h
    · split at h
      · next B hB => cases h; simp [ending, ih hB hl]
      · cases h
    · cases h
theorem sound (pr : Prog) (hT : TOK pr.types) (hf : ∀ (f : Nat) fn, pr.funs[f]? = some fn → chkFun pr (rule pr.types) fn = true) :
    ∀ n, SoundAt pr n := by
  intro n
  induction n with
  | zero => intro Γ M A A' s st ρ _ _ _ _; trivial
  | succ n IH =>
    intro Γ M A A' s st ρ hc w hm h
    cases s with
    | skip => simp only [chk, Option.some.injEq] at hc; subst hc; exact ⟨w, Step.refl _, h⟩
    | seq a b =>
      simp only [chk] at hc
      split at hc
      · next B hB =>
        simp only [run]
        exact (IH _ _ _ _ _ _ _ hB w hm h).bind w fun s ρ' w' hs he => IH _ _ _ _ _ _ _ hc w' (hm.step hs) he
      · cases hc
    | choice a b =>
      simp only [chk] at hc
      split at hc
      · next B C hB hC =>
        cases hc
        obtain ⟨w1, s1⟩ := coin_ok w
        have h1 := h.step w s1
        simp only [run]
        have hBC : ∀ {r}, Outcome pr.types st.coin.2 M Γ B r → C.length = Γ.length → Outcome pr.types st.coin.2 M Γ (join B C) r := by
          intro r hr hl
          cases r with
          | bad => exact hr
          | out => trivial
          | ok s ρ => exact ⟨hr.1, hr.2.1, hr.2.2.joinl hl⟩
        have hCB : ∀ {r}, Outcome pr.types st.coin.2 M Γ C r → B.length = Γ.length → Outcome pr.types st.coin.2 M Γ (join B C) r := by
          intro r hr hl
          cases r with
          | bad => exact hr
          | out => trivial
          | ok s ρ => exact ⟨hr.1, hr.2.1, hr.2.2.joinr hl⟩
        split
        · exact (hBC (IH _ _ _ _ _ _ _ hB w1 (hm.step s1) h1) (chk_len hC h.la)).pre w s1 w1
        · exact (hCB (IH _ _ _ _ _ _ _ hC w1 (hm.step s1) h1) (chk_len hB h.la)).pre w s1 w1
      · cases hc
    | loop I a =>
      have hc' := hc
      simp only [chk] at hc
      split at hc
      · next B hB =>
        split at hc
        · next hle =>
          cases hc
          rw [Bool.and_eq_true] at hle
          obtain ⟨w1, s1⟩ := coin_ok w
          have h1 := (h.step w s1).weaken hle.1
          simp only [run]
          split
          · refine Outcome.pre w s1 w1 ((IH _ _ _ _ _ _ _ hB w1 (hm.step s1) h1).bind w1 fun s ρ' w' hs he => ?_)
            refine IH _ _ A' _ _ _ _ ?_ w' ((hm.step s1).step hs) (he.weaken hle.2)
            have hII := le_refl A'
            simp only [chk, hB, hII, hle.2, Bool.and_self, if_true]
          · exact ⟨w1, s1, h1⟩
        · cases hc
      · cases hc
    | new x ys =>
      simp only [chk] at hc
      split at hc
      · next t ht =>
        split at hc
        · next ho =>
          cases hc
          rw [Bool.and_eq_true, decide_eq_true_eq] at ho
          have hd : Γ.getD x 0 = t := by rw [List.getD_eq_getElem?_getD, ht]; rfl
          simp only [run, hd]
          exact make_ok hT w h ht ho.1 ho.2
        · cases hc
      · cases hc
    | copy x y =>
      simp only [chk] at hc
      split at hc
      · next ho =>
        cases hc
        simp only [Bool.and_eq_true, beq_iff_eq] at ho
        exact ⟨w, Step.refl _, h.set fun l r t h1 h2 h3 => h.ok y l r t h1 h2 (ho.1 ▸ h3)⟩
      · cases hc
    | read x y i =>
      simp only [chk] at hc
      split at hc
      · next t l ht hl =>
        split at hc
        · next ho =>
          cases hc
          simp only [Bool.and_eq_true, beq_iff_eq] at ho
          simp only [run]
          split
          · next r hr =>
            have hv := h.ok y l r t hl hr ht
            rw [hv.live w, if_pos rfl]
            exact ⟨w, Step.refl _, h.set fun l' r' u h1 h2 h3 => by cases h1; exact read_ok hT w hv (ho.1.trans h3) h2⟩
          · exact ⟨w, Step.refl _, h.set fun l' r' u h1 h2 h3 => by cases h2⟩
        · cases hc
      · cases hc
    | use x =>
      simp only [chk] at hc
      split at hc
      · next ho =>
        cases hc
        obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 ho
        simp only [run]
        split
        · next r hr =>
          have hx : x < Γ.length := h.la ▸ (List.getElem?_eq_some_iff.1 (get_some.1 hl)).1
          rw [(h.ok x l r _ hl hr (List.getElem?_eq_getElem hx)).live w, if_pos rfl]
          exact ⟨w, Step.refl _, h⟩
        · exact ⟨w, Step.refl _, h⟩
      · cases hc
    | set x i y =>
      simp only [chk] at hc
      split at hc
      · next t u ht hu =>
        split at hc
        · next ho =>
          cases hc
          simp only [Bool.and_eq_true, beq_iff_eq] at ho
          obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := ho
          obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 h1
          simp only [run]
          split
          · next r hr =>
            have hv := h.ok x l r t hl hr ht
            rw [hv.live w, if_pos rfl]
            obtain ⟨w', s'⟩ := put_ok (v := get ρ y) (i := i) w hv.1 (by
              intro r' hr'
              obtain ⟨_, l', h5⟩ := okVar_ok h h2 hr'
              rw [hv.2.1, h5.2.1]
              exact ⟨h5.1, h3, h4⟩)
            exact ⟨w', s', h.step w s'⟩
          · exact ⟨w, Step.refl _, h⟩
        · cases hc
      · cases hc
    | call x f ys =>
      simp only [chk] at hc
      split at hc
      · next fn hfn =>
        split at hc
        · next ho =>
          cases hc
          simp only [Bool.and_eq_true, beq_iff_eq] at ho
          obtain ⟨⟨h1, h2⟩, h3⟩ := ho
          have hck := hf f fn hfn
          unfold chkFun at hck
          split at hck
          · next A1 hA =>
            obtain ⟨h4, h5⟩ := okVars_ok h h1
            simp only [run, hfn]
            have henv : Env pr.types st [] (fn.params ++ fn.locals) ((fn.params ++ fn.locals).map fun _ => some [])
                (ys.map (get ρ) ++ fn.locals.map fun _ => none) := by
              refine ⟨by simp [h4], by simp, fun z l r t e1 e2 e3 => ?_⟩
              rw [get_some] at e2
              by_cases hz : z < fn.params.length
              · rw [List.getElem?_append_left (by simpa [h4] using hz)] at e2
                rw [List.getElem?_append_left hz] at e3
                obtain ⟨l', S⟩ := h5 z r t (get_some.2 e2) e3
                exact (VOK.none S).mono (Le.sub fun e he => by simp at he)
              · rw [List.getElem?_append_right (by simpa [h4] using Nat.le_of_not_lt hz)] at e2
                rw [List.getElem?_map] at e2
                cases hh : fn.locals[z - (ys.map (get ρ)).length]? with
                | none => rw [hh] at e2; simp at e2
                | some v => rw [hh] at e2; simp at e2
            refine (IH _ [] _ _ _ _ _ hA w (fun k a n hk => by simp at hk) henv).bind w fun s ρ' w' hs he => ?_
            refine ⟨w', Step.refl _, (h.step w hs).set fun l' r t e1 e2 e3 => ?_⟩
            cases e1
            obtain ⟨l1, hl1⟩ := Option.isSome_iff_exists.1 hck
            exact VOK.now ⟨[], l1, he.ok fn.ret l1 r t hl1 e2 (h3 ▸ e3)⟩
          · cases hck
        · cases hc
      · cases hc
    | mark a s =>
      simp only [chk] at hc
      split at hc
      · next hma =>
        split at hc
        · next B hB =>
          cases hc
          have h1 : Env pr.types st (M ++ [(a, st.next)]) Γ A ρ := by
            refine ⟨h.lr, h.la, fun x l r t e1 e2 e3 => ?_⟩
            obtain ⟨f1, f2, S, f3, f4, f5, f6⟩ := h.ok x l r t e1 e2 e3
            refine ⟨f1, f2, S, f3, f4, f5, fun q hq k a' n hk hm' ha' => ?_⟩
            by_cases hkm : k < M.length
            · rw [List.getElem?_append_left hkm] at hm'; exact f6 q hq k a' n hk hm' ha'
            · rw [List.getElem?_append_right (Nat.le_of_not_lt hkm)] at hm'
              have : n = st.next := by
                cases hz : k - M.length with
                | zero => rw [hz] at hm'; simp at hm'; exact hm'.2.symm
                | succ z => rw [hz] at hm'; simp at hm'
              rw [this]; exact (f3 q hq).1
          have hm1 : MOK pr.types st (M ++ [(a, st.next)]) := by
            intro k a' n hk
            by_cases hkm : k < M.length
            · rw [List.getElem?_append_left hkm] at hk; exact hm k a' n hk
            · rw [List.getElem?_append_right (Nat.le_of_not_lt hkm)] at hk
              cases hz : k - M.length with
              | zero => rw [hz] at hk; simp at hk; exact ⟨hk.1 ▸ hma, hk.2 ▸ Nat.le_refl _⟩
              | succ z => rw [hz] at hk; simp at hk
          have key := IH Γ (M ++ [(a, st.next)]) A B s st ρ (by simpa using hB) w hm1 h1
          simp only [run]
          cases hr : run pr n Γ s st ρ with
          | bad => rw [hr] at key; exact key
          | out => trivial
          | ok s' ρ' =>
            rw [hr] at key
            obtain ⟨w2, s2⟩ := coin_ok key.1
            have hs' := key.2.1.trans w s2 key.1
            simp only [Res.bind]
            split
            · exact stay_ok w2 hs' (key.2.2.step key.1 s2)
            · exact back_ok w w2 hs' hma (key.2.2.step key.1 s2)
        · cases hc
      · cases hc
/-- A program that passes the rule uses no node that is gone, however long it runs. -/
theorem fixed_safe (pr : Prog) (main : Fun) (h : fixed pr main = true) (n : Nat) (orc : List Bool) :
    (run pr n (main.params ++ main.locals) main.body (init orc) (main.locals.map fun _ => none)).isBad = false := by
  simp only [fixed, check, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hp : main.params = [] := by simpa using h2
  unfold chkFun at h3
  split at h3
  · next A hA =>
    have w : WF pr.types (init orc) := ⟨fun q hq => absurd hq (Nat.not_lt_zero _), fun q _ _ hq => absurd hq (Nat.not_lt_zero _), fun q hq => absurd hq (Nat.not_lt_zero _)⟩
    have := sound pr (tok h1) (fun f fn hf => h4 fn (List.mem_of_getElem? hf)) n (main.params ++ main.locals) [] _ A main.body (init orc)
      (main.locals.map fun _ => none) hA w (fun k a n hk => by simp at hk) ⟨by simp [hp], by simp, fun x l r t _ e2 _ => by
        rw [get_some, List.getElem?_map] at e2
        cases hh : main.locals[x]? with
        | none => rw [hh] at e2; simp at e2
        | some v => rw [hh] at e2; simp at e2⟩
    cases hr : run pr n (main.params ++ main.locals) main.body (init orc) (main.locals.map fun _ => none) with
    | bad => rw [hr] at this; exact this.elim
    | out => rfl
    | ok s ρ => rfl
  · cases h3
/-- info: 'Ku.Refs.fixed_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fixed_safe
end Ku.Refs
