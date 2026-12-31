import Ku.OwnerBits
/-! # What is known of the variables of one call, and what each thing done to them leaves of it -/
namespace Ku.Owner
set_option autoImplicit true
open Ku.Base Ku.Judge Ku.Cover
variable {S : World} {T U : Objs} {st st' : St} {ρ ρ' : Env} {pr : Prog} {k s0 : Nat} {A B : Tab}
theorem has_put : (A.put x b).has y = if y = x then b else A.has y := by
  simp only [Tab.has, Tab.put, List.lookup_cons]
  by_cases h : y = x
  · subst h; simp
  · rw [show (y == x) = false by simpa using h]; simp only [h, ite_false]
/-- What the table says of a value. -/
def Is_ (b : K) (v : Val) : Prop := match b with | .gone => v = .none | .held => v ≠ .none | .maybe => True
/-- The variables that begin in this call are objects from `s0` on, each its own one, and the table is right about them. -/
structure Fr (pr : Prog) (k : Nat) (ρ : Env) (s0 : Nat) (A : Tab) (st : St) : Prop where
  lost : st.lost = false
  out : ∀ x o, ρ.lookup x = some o → (x ∈ mine pr k ↔ s0 ≤ o)
  inj : ∀ x y o, s0 ≤ o → ρ.lookup x = some o → ρ.lookup y = some o → x = y
  le : s0 ≤ st.objs.length
  sees : ∀ x ∈ mine pr k, pr.solo k x = true → ∀ (o : Nat) (b : Obj), ρ.lookup x = some o → st.objs[o]? = some b → b.live = true → Is_ (A.has x) b.val
/-- The program says of its variables what their types say. -/
def Agree (S : World) (pr : Prog) (k : Nat) : Prop := ∀ x ∈ mine pr k, pr.solo k x = own S (S.ty k x)
theorem agree_of (h : agree S pr k x = true) : pr.solo k x = own S (S.ty k x) := by simpa [agree] using h
theorem owner_of (h : owner pr k x = true) : x ∈ mine pr k := by simpa [owner] using h
theorem Fr.weak (h : Fr pr k ρ s0 A st) (hl : Owner.le pr k A B = true) : Fr pr k ρ s0 B st :=
  ⟨h.lost, h.out, h.inj, h.le, fun x hx hs o b h1 h2 h3 => by
    have h4 := h.sees x hx hs o b h1 h2 h3
    have h5 := List.all_eq_true.mp hl x hx
    simp only [hs, Bool.not_true, Bool.false_or, K.le, Bool.or_eq_true, beq_iff_eq] at h5
    rcases h5 with h5 | h5
    · rw [← h5]; exact h4
    · rw [h5]; trivial⟩
theorem Rel.len (h : Rel S T (· < st.objs.length) st st') : st.objs.length ≤ st'.objs.length := by
  by_cases h0 : st.objs.length = 0
  · omega
  · obtain ⟨c, hc, _⟩ := h (st.objs.length - 1) _ (by show _ < _; omega) (List.getElem?_eq_getElem (by omega))
    have := (List.getElem?_eq_some_iff.mp hc).1; omega
theorem Fr.rel (h : Fr pr k ρ s0 A st) (ha : Agree S pr k) (hf : Fine S T k ρ st) (hr : Rel S T (· < st.objs.length) st st') (hl : st'.lost = false) : Fr pr k ρ s0 A st' :=
  ⟨hl, h.out, h.inj, Nat.le_trans h.le hr.len, fun x hx hs o c h1 h2 h3 => by
    obtain ⟨e1, e2, _⟩ := hf.env x o h1
    have hlt : o < st.objs.length := by rw [hf.mem.size]; exact e1
    obtain ⟨c', h4, h5⟩ := hr o _ hlt (List.getElem?_eq_getElem hlt)
    rw [h2] at h4; cases h4
    obtain ⟨h6, h7⟩ := h5 (by rw [e2, ← ha x hx]; exact hs) h3
    have := h.sees x hx hs o _ h1 (List.getElem?_eq_getElem hlt) h6
    cases hk : A.has x <;> rw [hk] at this <;> simp only [Is_] at this ⊢
    · exact h7.mp this
    · exact fun e => this (h7.mpr e)⟩
theorem all_lt {P} (h : ∀ {P : Nat → Prop}, Rel S T P st st') : Rel S T P st st' := h
/-- One of its own variables gets another value. -/
theorem Fr.write (h : Fr pr k ρ s0 A st) (hx : x ∈ mine pr k) (e : ρ.lookup x = some o) (ok : st.write { o := o } v = .ok st') (hv : Is_ b v) :
    Fr pr k ρ s0 (A.put x b) st' ∧ Rel S T (· < s0) st st' := by
  obtain ⟨hlen, b0, v', h1, _, h3, h4⟩ := write_each ok
  cases h3
  refine ⟨⟨(lost_write ok).trans h.lost, h.out, h.inj, by rw [hlen]; exact h.le, fun y hy hs q c e1 e2 e3 => ?_⟩, .var ok fun q hq he => ?_⟩
  · have hlt : q < st.objs.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp e2).1
    obtain ⟨c', h5, h6, h7⟩ := h4 q _ (List.getElem?_eq_getElem hlt)
    rw [e2] at h5; cases h5
    rw [has_put]
    by_cases hq : q = o
    · subst hq; rw [h.inj y x q ((h.out x q e).mp hx) e1 e, ite_eq_left rfl, h7, ite_eq_left rfl]; exact hv
    · rw [ite_eq_right (fun e4 => hq (by subst e4; rw [e] at e1; cases e1; rfl)), h7, ite_eq_right hq]
      exact h.sees y hy hs q _ e1 (List.getElem?_eq_getElem hlt) (h6 e3)
  · subst he; have := (h.out x q e).mp hx; have : q < s0 := hq; omega
theorem var_ok (h : st.var ρ x = .ok v) : ∃ (o : Nat) (b : Obj), ρ.lookup x = some o ∧ st.objs[o]? = some b ∧ b.live = true ∧ b.val = v := by
  simp only [St.var, bind] at h; obtain ⟨o, h1, h⟩ := Got.bind_ok h
  obtain ⟨b, h2, h3, h4⟩ := read_get h; cases h4
  exact ⟨o, b, env_ok h1, h2, h3, rfl⟩
theorem isNone_iff {v : Val} : v.isNone = true ↔ v = .none := by cases v <;> simp [Val.isNone]
/-! ## What goes somewhere -/
theorem hand_own (h : Fr pr k ρ s0 A st) (hf : Fine S T k ρ st) (hh : hand S pr k A x = some B) :
    Calm (st.hand ρ x (pr.solo k x)) fun (v, st') => Fr pr k ρ s0 B st' ∧ Rel S T (· < s0) st st' ∧ v ≠ .none ∧ st'.objs.length = st.objs.length := by
  refine calm_var.bind fun v h1 _ => ?_
  dsimp only; split
  · bad
  rename_i hn
  have hn : v ≠ .none := fun e => hn (isNone_iff.mpr e)
  simp only [hand] at hh; split at hh
  · simp at hh
  rename_i hag; have hag := agree_of (by simpa using hag)
  by_cases hs : pr.solo k x = true
  · simp only [hs, ite_true] at hh ⊢; split at hh
    · rename_i hm; cases hh
      simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
      refine calm_env.bind fun o h2 _ => calm_write.bind fun s1 h3 _ => ?_
      obtain ⟨k1, k2⟩ := h.write (T := T) (S := S) (b := .gone) (owner_of hm) (env_ok h2) h3 rfl
      exact ⟨k1, k2, hn, (write_each h3).1⟩
    · simp at hh
  · simp only [Bool.not_eq_true] at hs
    simp only [hs, Bool.false_eq_true, ite_false, Option.some.injEq] at hh ⊢; subst hh
    have := free_owned (hf.var_fits h1) (by rw [← hag]; exact hs)
    simp only [this, List.isEmpty_nil, Bool.not_false, Bool.and_self, ite_true]
    exact ⟨h, .refl, hn, rfl⟩
/-- What was there before `x` gets a value has nothing to clean up. -/
theorem old_free (h : Fr pr k ρ s0 A st) (hf : Fine S T k ρ st) (hm : x ∈ mine pr k) (ha : pr.solo k x = own S (S.ty k x)) (hg : pr.solo k x = true → A.has x = .gone) (h1 : st.var ρ x = .ok v) : v.owned = [] := by
  by_cases hs : pr.solo k x = true
  · obtain ⟨o, b, e1, e2, e3, e4⟩ := var_ok h1
    have := h.sees x hm hs o b e1 e2 e3; rw [hg hs] at this; rw [← e4, show b.val = .none from this]; rfl
  · exact free_owned (hf.var_fits h1) (by rw [← ha]; simpa using hs)
theorem gets_split (h : gets S pr k A x = some B) : x ∈ mine pr k ∧ pr.solo k x = own S (S.ty k x) ∧ (pr.solo k x = true → A.has x = .gone) ∧ B = if pr.solo k x then A.put x .held else A := by
  simp only [gets] at h; split at h
  · simp at h
  rename_i h0; simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at h0
  refine ⟨owner_of h0.1, agree_of h0.2, ?_⟩
  split at h
  · rename_i hs; split at h
    · rename_i hg; cases h; exact ⟨fun _ => by simpa using hg, by rw [ite_eq_left hs]⟩
    · simp at h
  · rename_i hs; cases h; exact ⟨fun e => absurd e hs, by rw [ite_eq_right hs]⟩
/-- A variable begins. -/
theorem Fr.new (h : Fr pr k ρ s0 A st) (old : ∀ {y o}, ρ.lookup y = some o → o < st.objs.length) (hx : x ∈ mine pr k) (hv : pr.solo k x = true → Is_ (B.has x) v) (hb : ∀ y, y ≠ x → B.has y = A.has y) :
    Fr pr k (Base.new st ρ x v).2 s0 B (Base.new st ρ x v).1 := by
  have look : ∀ {y o}, (Base.new st ρ x v).2.lookup y = some o → y = x ∧ o = st.objs.length ∨ y ≠ x ∧ ρ.lookup y = some o := by
    intro y o e; simp only [Base.new, List.lookup_cons] at e; split at e
    · rename_i h; cases e; exact .inl ⟨by simpa using h, rfl⟩
    · rename_i h; exact .inr ⟨by simpa using h, e⟩
  refine ⟨h.lost, fun y o e => ?_, fun y z o h0 e1 e2 => ?_, by simp only [Base.new, List.length_append]; exact Nat.le_trans h.le (Nat.le_add_right ..), fun y hy hs o b e1 e2 e3 => ?_⟩
  · rcases look e with ⟨rfl, rfl⟩ | ⟨_, e⟩
    · exact ⟨fun _ => h.le, fun _ => hx⟩
    · exact h.out y o e
  · rcases look e1 with ⟨h3, h1⟩ | ⟨_, e3⟩ <;> rcases look e2 with ⟨h4, h2⟩ | ⟨_, e4⟩
    · rw [h3, h4]
    · have := old e4; omega
    · have := old e3; omega
    · exact h.inj y z o h0 e3 e4
  · simp only [Base.new] at e2
    rcases look e1 with ⟨rfl, rfl⟩ | ⟨h1, e1⟩
    · rw [List.getElem?_append_right (Nat.le_refl _)] at e2; simp at e2; subst e2; exact hv hs
    · rw [List.getElem?_append_left (old e1)] at e2; rw [hb y h1]; exact h.sees y hy hs o b e1 e2 e3
theorem set_own (h : Fr pr k ρ s0 A st) (ha : Agree S pr k) (hf : Fine S T k ρ st) (hg : gets S pr k A x = some B) (hv : v ≠ .none) :
    Calm (Base.set st ρ x v) fun (st', ρ') => Fr pr k ρ' s0 B st' ∧ Rel S T (· < s0) st st' := by
  obtain ⟨h1, h2, h3, h4⟩ := gets_split hg
  unfold Base.set; split
  · rename_i o e
    refine calm_var.bind fun w k1 _ => ?_
    dsimp only
    rw [loses_free (old_free h hf h1 h2 h3 k1)]
    refine calm_write.bind fun s1 k2 _ => ?_
    by_cases hs : pr.solo k x = true
    · rw [h4]; simp only [hs, ite_true]; exact h.write h1 e k2 hv
    · have hr : ∀ {P}, Rel S T P st s1 := .write k2 fun _ ho => by
        rw [show (T o).ty = S.ty k x from (hf.env x o e).2.1, ← h2] at ho; exact absurd ho hs
      rw [h4]; simp only [hs]; exact ⟨h.rel ha hf hr ((lost_write k2).trans h.lost), hr⟩
  · refine ⟨h.new (fun e => by rw [hf.mem.size]; exact (hf.env _ _ e).1) h1 (fun hs => ?_) (fun y hy => ?_), .push rfl⟩
    · rw [h4]; simp only [hs, ite_true, has_put]; exact hv
    · rw [h4]; split
      · rw [has_put, ite_eq_right hy]
      · rfl
end Ku.Owner
