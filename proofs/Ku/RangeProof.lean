import Ku.Range
/-!
# Where a check was left out, the index is always inside (in the core)
-/
namespace Ku.Range
set_option autoImplicit false
abbrev A := Rule.all

/-! ## Adding -/
theorem down_eq {α : Type} (x y : α) : (if A.down = true then x else y) = x := ite_eq_left rfl
theorem low_def (a b : Int) : low A a b =
    if a = LEAST ∨ b = LEAST then LEAST else if a + b ≥ BIG then BIG - 1 else if a + b < LEAST then LEAST else a + b := by
  simp only [low, Rule.all, Bool.not_true, Bool.false_eq_true, ite_false]
theorem high_def (a b : Int) : high A a b =
    if a = BIG ∨ b = BIG then BIG else if a + b ≥ BIG - 1 then BIG else if a + b ≤ LEAST then LEAST + 1 else a + b := by
  have e : high A a b = inv (low A (low A (inv a) (inv b)) 1) := by simp only [high, Rule.all, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [e, low_def, low_def]
  simp only [inv, LEAST, BIG]
  (repeat' split) <;> omega
/-- Takes all cases apart and works them out. -/
macro "cut" : tactic => `(tactic| (repeat' split) <;> first | exact .inl rfl | (simp only [LEAST, BIG] at *; omega))
theorem low_le {a b x y : Int} (ha : a = LEAST ∨ a ≤ x) (hb : b = LEAST ∨ b ≤ y) : low A a b = LEAST ∨ low A a b ≤ x + y := by
  rw [low_def]; cut
theorem low_big (a b : Int) : low A a b ≤ BIG - 1 := by rw [low_def]; cut
theorem low_exact {a b : Int} (h : low A a b ≠ LEAST) (h' : low A a b ≠ BIG - 1) : low A a b = a + b ∧ a ≠ LEAST ∧ b ≠ LEAST := by
  rw [low_def] at *
  by_cases h1 : a = LEAST ∨ b = LEAST
  · rw [ite_eq_left h1] at h; exact absurd rfl h
  · rw [ite_eq_right h1] at *
    refine ⟨?_, fun e => h1 (.inl e), fun e => h1 (.inr e)⟩
    by_cases h2 : a + b ≥ BIG
    · rw [ite_eq_left h2] at h'; exact absurd rfl h'
    · rw [ite_eq_right h2] at *
      by_cases h3 : a + b < LEAST
      · rw [ite_eq_left h3] at h; exact absurd rfl h
      · rw [ite_eq_right h3]
theorem high_ge {a b x y : Int} (ha : a = BIG ∨ x ≤ a) (hb : b = BIG ∨ y ≤ b) : high A a b = BIG ∨ x + y ≤ high A a b := by
  rw [high_def]; cut
theorem high_big (a b : Int) : high A a b ≤ BIG := by rw [high_def]; cut
theorem high_gt (a b : Int) : LEAST < high A a b := by rw [high_def]; cut
theorem high_ne {a b : Int} (h : high A a b ≠ BIG) : a ≠ BIG ∧ b ≠ BIG := by
  rw [high_def] at h
  by_cases h1 : a = BIG ∨ b = BIG
  · rw [ite_eq_left h1] at h; exact absurd rfl h
  · exact ⟨fun e => h1 (.inl e), fun e => h1 (.inr e)⟩
/-- Up to just above `BIG`. -/
theorem high_near {a b : Int} (ha : a < BIG) (hb : b ≤ 1) : a + b ≤ high A a b := by rw [high_def]; cut
theorem neg_le {a x : Int} (h : x ≤ a) : neg a = LEAST ∨ neg a ≤ -x := by
  unfold neg; cut
theorem neg_eq {a : Int} (h : a ≠ LEAST) : neg a = -a := by simp [neg, h]

/-! ## Types -/
def InT (t : Ty) (v : Int) : Prop := t.lo ≤ v ∧ v ≤ t.hi
theorem InT.wide {t : Ty} {v : Int} (h : InT t v) : -32768 ≤ v ∧ v ≤ 65535 := by
  cases t <;> simp only [InT, Ty.lo, Ty.hi] at h <;> omega
theorem wrap_in (t : Ty) (v : Int) : InT t (wrap t v) := by
  cases t <;> simp only [InT, Ty.lo, Ty.hi, wrap] <;> omega
theorem wrap_id {t : Ty} {v : Int} (h : InT t v) : wrap t v = v := by
  cases t <;> simp only [InT, Ty.lo, Ty.hi, wrap] at * <;> omega
def Typed (Γ : Nat → Ty) (ρ : Env) : Prop := ∀ x, InT (Γ x) (ρ x)

/-! ## What the facts mean -/
theorem low_lo (a b : Int) : LEAST ≤ low A a b := by rw [low_def]; cut
def val (ρ : Env) : Option Nat → Int
  | none => 0
  | some x => ρ x
/-- An exact number that fits 16 bits, or `LEAST`. -/
def Num (d : Int) : Prop := LEAST ≤ d ∧ d < BIG
instance (d : Int) : Decidable (Num d) := inferInstanceAs (Decidable (_ ∧ _))
def Nums (l : Facts) : Prop := ∀ f ∈ l, Num f.d
def Le (ρ : Env) (a b : Option Nat) (d : Int) : Prop := d = LEAST ∨ val ρ a + d ≤ val ρ b
def Sat (ρ : Env) (l : Facts) : Prop := ∀ f ∈ l, Le ρ f.a f.b f.d
theorem fold_inv {α β : Type} {P : β → Prop} {g : β → α → β} (l : List α) : ∀ (b : β), P b → (∀ b, ∀ x ∈ l, P b → P (g b x)) → P (l.foldl g b) := by
  induction l with
  | nil => intro b h _; exact h
  | cons x r ih => intro b h hs; exact ih _ (hs b x List.mem_cons_self h) fun b y hy => hs b y (List.mem_cons_of_mem _ hy)
theorem says_num {l : Facts} (h : Nums l) (a b : Option Nat) : Num (says l a b) := by
  unfold says
  split
  · decide
  · split
    · rename_i f hf; exact h f (List.mem_of_find?_eq_some hf)
    · decide
theorem says_ok {ρ : Env} {l : Facts} (h : Sat ρ l) (a b : Option Nat) : Le ρ a b (says l a b) := by
  unfold says
  split
  · rename_i e; subst e; exact .inr (by omega)
  · split
    · rename_i f hf
      have := List.find?_some hf
      simp only [Bool.and_eq_true, beq_iff_eq] at this
      have hm := h f (List.mem_of_find?_eq_some hf)
      rw [this.1, this.2] at hm; exact hm
    · exact .inl rfl
theorem follows_num {l : Facts} (h : Nums l) (a b : Option Nat) : LEAST ≤ follows A l a b ∧ follows A l a b ≤ BIG := by
  unfold follows; split
  · decide
  · refine fold_inv (P := fun d => LEAST ≤ d ∧ d ≤ BIG) l _ (by have := says_num h a b; unfold Num at this; omega) ?_
    intro best f _ hb; split
    · have := low_big f.d (says l f.b b); have := low_lo f.d (says l f.b b); omega
    · exact hb
theorem follows_ok {ρ : Env} {l : Facts} (h : Sat ρ l) (a b : Option Nat) : Le ρ a b (follows A l a b) := by
  unfold follows
  split
  · rename_i e; subst e; exact .inr (by omega)
  · refine fold_inv (P := Le ρ a b) l _ (says_ok h a b) ?_
    intro best f hf hb
    split
    · rename_i hc
      obtain ⟨ha, _, _⟩ := hc
      have h1 := h f hf
      have h2 := says_ok h f.b b
      rw [ha] at h1
      have := low_le (a := f.d) (b := says l f.b b) (x := val ρ f.b - val ρ a) (y := val ρ b - val ρ f.b) (h1.imp id (by omega)) (h2.imp id (by omega))
      unfold Le at *; omega
    · exact hb
theorem add_num {l : Facts} (h : Nums l) {a b : Option Nat} {d : Int} : Nums (add l a b d) := by
  unfold add
  split
  · exact h
  · rename_i hn
    have hd' : Num d := by simp only [not_or] at hn; unfold Num; omega
    split
    · intro f hf
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
      split
      · exact hd'
      · exact h g hg
    · split
      · exact h
      · intro f hf
        rcases List.mem_append.mp hf with e | e
        · exact h f e
        · simp at e; subst e; exact hd'
theorem add_ok {ρ : Env} {l : Facts} (h : Sat ρ l) {a b : Option Nat} {d : Int} (ht : Le ρ a b d) : Sat ρ (add l a b d) := by
  unfold add
  split
  · exact h
  · split
    · intro f hf
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
      split
      · rename_i e; have := ht; unfold Le at this ⊢; rw [← e.1, ← e.2.1] at this; exact this
      · exact h g hg
    · split
      · exact h
      · intro f hf
        rcases List.mem_append.mp hf with e | e
        · exact h f e
        · simp at e; subst e; exact ht
theorem val_set {ρ : Env} {x : Nat} {v : Int} {a : Option Nat} (h : a ≠ some x) : val (ρ.set x v) a = val ρ a := by
  cases a with
  | none => rfl
  | some y => simp only [val, Env.set]; rw [ite_eq_right]; intro e; exact h (by rw [e])
theorem forget_free (l : Facts) (x : Nat) : ∀ f ∈ forget A l x, f.a ≠ some x ∧ f.b ≠ some x := by
  intro f hf
  have := (List.mem_filter.mp hf).2
  simpa using this
theorem forget_num {l : Facts} (h : Nums l) (x : Nat) : Nums (forget A l x) := by
  intro f hf
  refine fold_inv (P := Nums) l _ h ?_ f (List.mem_filter.mp hf).1
  intro m f _ hm
  show Nums (if _ then _ else _)
  have : Nums (if f.a = some x ∧ says l none (some x) ≠ LEAST then add m none f.b (low A (says l none (some x)) f.d) else m) := by
    split
    · exact add_num hm
    · exact hm
  split
  · exact add_num this
  · exact this
theorem forget_ok {ρ : Env} {l : Facts} (h : Sat ρ l) (x : Nat) (v : Int) : Sat (ρ.set x v) (forget A l x) := by
  intro f hf
  have key : Sat ρ (l.foldl (fun m f =>
    let m := if f.a = some x ∧ says l none (some x) ≠ LEAST then add m none f.b (low A (says l none (some x)) f.d) else m
    if f.b = some x ∧ says l (some x) none ≠ LEAST then add m f.a none (low A f.d (says l (some x) none)) else m) l) := by
    refine fold_inv (P := Sat ρ) l _ h ?_
    intro m f hf hm
    have h0 := h f hf
    have h1 := says_ok h none (some x)
    have h2 := says_ok h (some x) none
    have hm' : Sat ρ (if f.a = some x ∧ says l none (some x) ≠ LEAST then add m none f.b (low A (says l none (some x)) f.d) else m) := by
      split
      · rename_i e
        refine add_ok hm ?_
        rw [e.1] at h0
        have := low_le (x := val ρ (some x) - val ρ none) (y := val ρ f.b - val ρ (some x)) (h1.imp id (by omega)) (h0.imp id (by omega))
        unfold Le; omega
      · exact hm
    show Sat ρ (if _ then _ else _)
    split
    · rename_i e
      refine add_ok hm' ?_
      rw [e.1] at h0
      have := low_le (x := val ρ (some x) - val ρ f.a) (y := val ρ none - val ρ (some x)) (h0.imp id (by omega)) (h2.imp id (by omega))
      unfold Le; omega
    · exact hm'
  have := key f (List.mem_filter.mp hf).1
  unfold Le at *
  rw [val_set (forget_free l x f hf).1, val_set (forget_free l x f hf).2]; exact this
theorem join_num {l m : Facts} (h : Nums l) (h' : Nums m) : Nums (join A l m) := by
  intro f hf
  obtain ⟨g, hg, e⟩ := List.mem_filterMap.mp hf
  have key : Nums (m.foldl (fun l f => if says l f.a f.b = LEAST then add l f.a f.b (follows A l f.a f.b) else l) l) := by
    refine fold_inv (P := Nums) m _ h fun l f _ hl => ?_
    split
    · exact add_num hl
    · exact hl
  have hk := key g hg
  have hm := follows_num h' g.a g.b
  dsimp only at e
  split at e
  · cases e
  · cases e; unfold Num at *; simp only; omega
theorem joinL {ρ : Env} {l m : Facts} (h : Sat ρ l) (h' : Nums m) : Sat ρ (join A l m) := by
  intro f hf
  obtain ⟨g, hg, e⟩ := List.mem_filterMap.mp hf
  have key : Sat ρ (m.foldl (fun l f => if says l f.a f.b = LEAST then add l f.a f.b (follows A l f.a f.b) else l) l) := by
    refine fold_inv (P := Sat ρ) m _ h fun l f _ hl => ?_
    split
    · exact add_ok hl (follows_ok hl f.a f.b)
    · exact hl
  have hk := key g hg
  have hm := follows_num h' g.a g.b
  dsimp only at e
  split at e
  · cases e
  · cases e; unfold Le at *; simp only; omega
theorem joinR {ρ : Env} {l m : Facts} (h : Sat ρ m) : Sat ρ (join A l m) := by
  intro f hf
  obtain ⟨g, hg, e⟩ := List.mem_filterMap.mp hf
  have hd := follows_ok h g.a g.b
  dsimp only at e
  split at e
  · cases e
  · cases e; unfold Le at *; simp only; omega

/-! ## Expressions -/
structure Is (ρ : Env) (r : Value) (x : Int) : Prop where
  lo : r.lo ≤ x
  hi : r.hi = BIG ∨ x ≤ r.hi
  top : r.hi ≤ BIG
  cap : r.lo < BIG
  v : ∀ y, r.v = some y → x = ρ y + r.d ∧ LEAST < r.d ∧ r.d < BIG
theorem is_every {ρ : Env} {t : Ty} {x : Int} (h : InT t x) : Is ρ (every t) x :=
  ⟨h.1, .inl rfl, Int.le_refl _, by cases t <;> decide, fun _ h => by cases h⟩
theorem lo_least (t : Ty) : LEAST ≤ t.lo := by cases t <;> decide
theorem hi_big (t : Ty) : BIG ≤ t.hi := by cases t <;> decide

variable {Γ : Nat → Ty}
/-- What is said about a sum. `y'` is what is added (turned around for a difference). -/
theorem plus_ok {ρ : Env} {l : Facts} (hs : Sat ρ l) (hn : Nums l) (hw : Typed Γ ρ) {x y : Value} {near a b : Int} {t : Ty} (hx : Is ρ x a) (ha : InT t a)
    (h1 : y.lo = LEAST ∨ y.lo ≤ b) (h2 : y.hi = BIG ∨ b ≤ y.hi) (h3 : near = LEAST ∨ near ≤ a + b) (h4 : LEAST ≤ near) (h5 : near < BIG) :
    Is ρ (plus A Γ l x y near t) (wrap t (a + b)) := by
  unfold plus
  dsimp only
  split
  · exact is_every (wrap_in _ _)
  · rename_i hlo
    have hlow := low_le (x := a) (y := b) (.inr hx.lo) h1
    have hlb := low_lo x.lo y.lo
    have hlo' : max (low A x.lo y.lo) near ≤ a + b := by omega
    have hhigh := high_ge hx.hi h2
    have hv' : ∀ v, (if y.lo = y.hi then x.v else none) = some v → y.lo = y.hi ∧ x.v = some v := by
      intro v h; split at h
      · exact ⟨‹_›, h⟩
      · cases h
    generalize (if y.lo = y.hi then x.v else none) = vv at hv'
    split
    · exact is_every (wrap_in _ _)
    · rename_i hc
      have hhb := high_big x.hi y.hi
      have fact : a + b ≤ t.hi ∧ y.hi ≠ BIG := by
        have ht := hi_big t
        by_cases h5 : high A x.hi y.hi = BIG ∨ high A x.hi y.hi > 32767
        · by_cases h6 : y.hi > 0
          · have h7 : fits A Γ l vv x.d y.hi t = true := by
              apply Classical.byContradiction; intro h7
              exact hc ⟨h5, h6, by simpa using h7⟩
            unfold fits at h7
            simp only [Bool.and_eq_true] at h7
            obtain ⟨hsome, h7⟩ := h7
            obtain ⟨v, hv0⟩ := Option.isSome_iff_exists.mp hsome
            rw [hv0] at h7
            · have hv := (hv' v hv0).2
              · obtain ⟨hv, hd, hd'⟩ := hx.v v hv
                obtain ⟨f, hf, hc⟩ := List.any_eq_true.mp h7
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
                obtain ⟨⟨h8, h9⟩, h10⟩ := hc
                have hfn := hn f hf
                have hy : high A x.d y.hi ≠ BIG := fun e => by unfold Num at hfn; omega
                have hy' := (high_ne hy).2
                refine ⟨?_, hy'⟩
                have hh := high_ge (a := x.d) (b := y.hi) (x := x.d) (y := b) (.inr (Int.le_refl _)) h2
                have hf' := hs f hf
                rw [h8] at hf'
                have hdl : f.d ≠ LEAST := by
                  intro e; rw [e, high_def] at h9
                  revert h9; simp only [LEAST, BIG] at *
                  repeat' split
                  all_goals omega
                split at h10
                · rename_i z hz
                  rw [hz] at hf'
                  have hz' := hw z
                  have : ρ v + f.d ≤ ρ z := hf'.resolve_left hdl
                  have hty : (Γ z).hi ≤ t.hi := by
                    simp only [Bool.or_eq_true, beq_iff_eq] at h10
                    rcases h10 with e | e
                    · subst e; cases Γ z <;> decide
                    · rw [e]; exact Int.le_refl _
                  unfold InT at hz'; omega
                · cases h10
          · have : y.hi ≠ BIG := by simp only [BIG]; omega
            unfold InT at ha; omega
        · simp only [not_or] at h5
          have := high_ne h5.1
          unfold BIG at *; omega
      have hin : InT t (a + b) := by unfold InT; omega
      rw [wrap_id hin]
      refine ⟨hlo', hhigh, hhb, by have := low_big x.lo y.lo; show max (low A x.lo y.lo) near < BIG; omega, fun z hz => ?_⟩
      split at hz
      · cases hz
      · rename_i hd
        simp only [Rule.all, true_and, not_or] at hd
        · obtain ⟨hyy, hz⟩ := hv' z hz
          obtain ⟨hv, _, _⟩ := hx.v z hz
          obtain ⟨e, _, h6⟩ := low_exact (a := x.d) (b := y.lo) hd.2 hd.1
          have h7 := low_big x.d y.lo
          have h8 := low_lo x.d y.lo
          have h9 : low A x.d y.lo ≠ LEAST := hd.2
          have h10 : low A x.d y.lo ≠ BIG - 1 := hd.1
          refine ⟨?_, Int.lt_iff_le_and_ne.mpr ⟨h8, Ne.symm h9⟩, by show low A x.d y.lo < BIG; omega⟩
          have : b = y.lo := by omega
          show a + b = ρ z + low A x.d y.lo
          omega

theorem is_range {ρ : Env} {t : Ty} {h r : Int} (h0 : 0 ≤ r) (h1 : h = BIG ∨ r ≤ h) (h2 : h ≤ BIG) (ht : InT t r) : Is ρ ⟨0, h, none, 0⟩ (wrap t r) := by
  rw [wrap_id ht]; exact ⟨h0, h1, h2, (by decide : (0:Int) < BIG), fun _ h => by cases h⟩
theorem tdiv_pos {a b : Int} (ha : 0 ≤ a) : a.tdiv b = a / b := Int.tdiv_eq_ediv_of_nonneg ha
theorem div_le {a b X L : Int} (ha : 0 ≤ a) (hX : a ≤ X) (hL : 0 < L) (hb : L ≤ b) : 0 ≤ a / b ∧ a / b ≤ X / L ∧ a / b ≤ a := by
  have h0 : 0 ≤ a / b := Int.ediv_nonneg ha (by omega)
  have h1 : a / b * b ≤ a := Int.ediv_mul_le a (by omega)
  have h2 : a / b * L ≤ a / b * b := Int.mul_le_mul_of_nonneg_left hb h0
  have h3 : a / b * 1 ≤ a / b * b := Int.mul_le_mul_of_nonneg_left (by omega) h0
  exact ⟨h0, Int.le_ediv_of_mul_le hL (by omega), by omega⟩
theorem tmod_le {a b : Int} (ha : 0 ≤ a) : 0 ≤ a.tmod b ∧ a.tmod b ≤ a := by
  have h : a.tmod b = a % b := Int.tmod_eq_emod_of_nonneg ha
  refine ⟨Int.tmod_nonneg b ha, ?_⟩
  have key : ∀ c : Int, 0 ≤ c → a.tmod c ≤ a := by
    intro c hc
    rw [Int.tmod_eq_emod_of_nonneg ha]
    have := Int.emod_add_mul_ediv a c
    have h1 : 0 ≤ a / c := Int.ediv_nonneg ha hc
    have h2 := Int.mul_nonneg hc h1
    omega
  rcases Int.le_total 0 b with hb | hb
  · exact key b hb
  · have := key (-b) (by omega); rwa [Int.tmod_neg] at this
theorem tmod_lt {a b : Int} (hb : 0 < b) : a.tmod b ≤ b - 1 := by
  have := Int.tmod_lt_of_pos a hb; omega
theorem InT.down {t : Ty} {a r : Int} (h : InT t a) (h0 : 0 ≤ r) (h1 : r ≤ a) : InT t r := by
  have := h.2; cases t <;> simp only [InT, Ty.lo, Ty.hi] at * <;> omega

theorem with_ok (z : Int → Int) {ρ : Env} {l : Facts} (hs : Sat ρ l) (hn : Nums l) (hw : Typed Γ ρ) {x y : Value} {a b : Int} {t : Ty} (hx : Is ρ x a) (hy : Is ρ y b)
    (ha : InT t a) (hb : InT t b) (o : Op) : Is ρ (with_ A Γ l o x y t) (wrap t (arith z o a b)) := by
  have least : LEAST ≤ LEAST := Int.le_refl _
  cases o with
  | add =>
    show Is ρ (if _ then _ else _) (wrap t (a + b))
    split
    · rw [Int.add_comm]; exact plus_ok hs hn hw hy hb (.inr hx.lo) hx.hi (.inl rfl) least (by decide)
    · exact plus_ok hs hn hw hx ha (.inr hy.lo) hy.hi (.inl rfl) least (by decide)
  | sub =>
    show Is ρ (plus A Γ l x _ _ t) (wrap t (a - b))
    rw [Int.sub_eq_add_neg]
    refine plus_ok hs hn hw hx ha ?_ ?_ ?_ ?_ ?_
    · dsimp only; split
      · exact .inl rfl
      · rename_i h; exact neg_le (hy.hi.resolve_left h)
    · dsimp only; split
      · exact .inl rfl
      · have := hy.lo; exact .inr (by omega)
    · split
      · rename_i v w hv hw'
        obtain ⟨e1, _, _⟩ := hx.v v hv
        obtain ⟨e2, _, _⟩ := hy.v w hw'
        have h1 := follows_ok hs (some w) (some v)
        have h2 := low_le (y := x.d) (h1.imp id (fun h => Int.le_sub_left_of_add_le h)) (.inr (Int.le_refl x.d))
        have := low_le h2 (neg_le (Int.le_refl y.d))
        rw [down_eq]
        refine this.imp id fun h => ?_
        have e3 : val ρ (some v) = ρ v := rfl
        have e4 : val ρ (some w) = ρ w := rfl
        rw [e3, e4] at h
        refine Int.le_trans h ?_; omega
      · exact .inl rfl
    · split
      · rw [down_eq]; exact low_lo _ _
      · exact least
    · split
      · rename_i v w _ _
        have := low_big (low A (follows A l (some w) (some v)) x.d) (neg y.d)
        rw [down_eq]
        omega
      · decide
  | mul =>
    show Is ρ (if _ then _ else _) (wrap t (a * b))
    split
    · exact is_every (wrap_in _ _)
    · rename_i h
      simp only [not_or] at h
      have h1 := hx.lo; have h2 := hy.lo
      have h3 := hx.hi.resolve_left (by simp only [BIG]; omega)
      have h4 := hy.hi.resolve_left (by simp only [BIG]; omega)
      have h5 : 0 ≤ a * b := Int.mul_nonneg (by omega) (by omega)
      have h6 : a * b ≤ x.hi * y.hi := Int.mul_le_mul h3 h4 (by omega) (by omega)
      refine is_range h5 (.inr h6) (by simp only [BIG]; omega) ?_
      have := hi_big t; have := lo_least t
      have h7 : t.lo ≤ 0 := by cases t <;> decide
      simp only [BIG] at *; unfold InT; omega
  | div =>
    show Is ρ (if _ then _ else _) (wrap t (if b = 0 then z a else a.tdiv b))
    split
    · exact is_every (wrap_in _ _)
    · rename_i h
      simp only [not_or] at h
      have h1 := hx.lo; have h2 := hy.lo
      have hb0 : ¬ b = 0 := by omega
      rw [ite_eq_right hb0, tdiv_pos (by omega)]
      have hd := div_le (a := a) (b := b) (L := y.lo) (X := a) (by omega) (by omega) (by omega) h2
      have hwide := ha.wide
      refine is_range hd.1 ?_ ?_ (ha.down hd.1 hd.2.2)
      · split
        · split
          · have := (div_le (a := a) (b := b) (L := y.lo) (X := 65535) (by omega) (by omega) (by omega) h2).2.1
            have : BIG = 32767 := rfl
            omega
          · exact .inl rfl
        · rename_i hb'
          exact .inr (div_le (a := a) (b := b) (L := y.lo) (X := x.hi) (by omega) (hx.hi.resolve_left hb') (by omega) h2).2.1
      · split
        · split <;> omega
        · rename_i hb'
          have h3 := hx.hi.resolve_left hb'
          have := (div_le (a := x.hi) (b := y.lo) (L := 1) (X := x.hi) (by omega) (by omega) (by omega) (by omega)).2.2
          have := hx.top; omega
  | rem =>
    show Is ρ (if _ then _ else _) (wrap t (if b = 0 then a else a.tmod b))
    split
    · exact is_every (wrap_in _ _)
    · rename_i h
      simp only [not_or] at h
      have h1 := hx.lo; have h2 := hy.lo
      have hb0 : ¬ b = 0 := by omega
      rw [ite_eq_right hb0]
      have hd := tmod_le (a := a) (b := b) (by omega)
      have hl := tmod_lt (a := a) (b := b) (by omega)
      have := hx.top; have := hx.hi
      refine is_range hd.1 ?_ ?_ (ha.down hd.1 hd.2)
      · split
        · omega
        · rename_i hb'; have := hy.hi.resolve_left hb'; omega
      · split <;> omega

/-! ## Working out one expression -/
theorem then_ok {α β : Type} {r : Res α} {f : α → Env → Res β} {v : β} {ρ : Env} (h : r.then f = .ok v ρ) : ∃ x ρ1, r = .ok x ρ1 ∧ f x ρ1 = .ok v ρ := by
  cases r <;> first | exact ⟨_, _, rfl, h⟩ | cases h
variable {z : Int → Int}
theorem Typed.set {ρ : Env} (h : Typed Γ ρ) (x : Nat) (v : Int) : Typed Γ (ρ.set x (wrap (Γ x) v)) := by
  intro y; unfold Env.set; split
  · rename_i e; subst e; exact wrap_in _ _
  · exact h y
theorem check_ok {a n : Exp} {u s : Bool} {ρ ρ' : Env} {v : Int} (h : ev Γ z (.check a n u s) ρ = .ok v ρ') :
    ∃ ρ1 m, ev Γ z a ρ = .ok v ρ1 ∧ ev Γ z n ρ1 = .ok m ρ' ∧ 0 ≤ v ∧ v + (if u then 0 else 1) ≤ m := by
  obtain ⟨x, ρ1, ha, h⟩ := then_ok h
  obtain ⟨m, ρ2, hn, h⟩ := then_ok h
  have h : (if 0 ≤ x ∧ x + (if u then 0 else 1) ≤ m then Res.ok x ρ2 else if s then .bad else .trap) = .ok v ρ' := h
  by_cases hc : 0 ≤ x ∧ x + (if u then 0 else 1) ≤ m
  · rw [ite_eq_left hc] at h; cases h; exact ⟨ρ1, m, ha, hn, hc⟩
  · rw [ite_eq_right hc] at h; cases s <;> cases h
theorem ev_ty (e : Exp) : ∀ {ρ ρ' : Env} {v : Int}, ev Γ z e ρ = .ok v ρ' → Typed Γ ρ → Typed Γ ρ' ∧ InT (ty Γ e) v := by
  induction e with
  | lit t n => intro ρ ρ' v h w; cases h; exact ⟨w, wrap_in _ _⟩
  | var x => intro ρ ρ' v h w; cases h; exact ⟨w, w x⟩
  | bin o a b iha ihb =>
    intro ρ ρ' v h w
    obtain ⟨x, ρ1, ha, h⟩ := then_ok h
    obtain ⟨y, ρ2, hb, h⟩ := then_ok h
    cases h; exact ⟨(ihb hb (iha ha w).1).1, wrap_in _ _⟩
  | cast t a iha =>
    intro ρ ρ' v h w
    obtain ⟨x, ρ1, ha, h⟩ := then_ok h
    cases h; exact ⟨(iha ha w).1, wrap_in _ _⟩
  | act x a b iha ihb =>
    intro ρ ρ' v h w
    obtain ⟨y, ρ1, ha, h⟩ := then_ok h
    exact ihb h ((iha ha w).1.set _ _)
  | check a n u s iha ihn =>
    intro ρ ρ' v h w
    obtain ⟨ρ1, m, ha, hn, _⟩ := check_ok h
    have ⟨w1, t1⟩ := iha ha w
    exact ⟨(ihn hn w1).1, t1⟩
theorem ev_plain (e : Exp) : ∀ {ρ ρ' : Env} {v : Int}, ev Γ z e ρ = .ok v ρ' → plain e = true → ρ' = ρ := by
  induction e with
  | lit t n => intro ρ ρ' v h _; cases h; rfl
  | var x => intro ρ ρ' v h _; cases h; rfl
  | bin o a b iha ihb =>
    intro ρ ρ' v h p
    obtain ⟨p1, p2⟩ := Bool.and_eq_true_iff.mp p
    obtain ⟨x, ρ1, ha, h⟩ := then_ok h
    obtain ⟨y, ρ2, hb, h⟩ := then_ok h
    cases h; rw [ihb hb p2, iha ha p1]
  | cast t a iha =>
    intro ρ ρ' v h p
    obtain ⟨x, ρ1, ha, h⟩ := then_ok h
    cases h; exact iha ha p
  | act x a b => intro ρ ρ' v h p; cases p
  | check a n u s iha ihn =>
    intro ρ ρ' v h p
    obtain ⟨p1, p2⟩ := Bool.and_eq_true_iff.mp p
    obtain ⟨ρ1, m, ha, hn, _⟩ := check_ok h
    rw [ihn hn p2, iha ha p1]
theorem quiet_eq (b : Exp) : quiet A b = plain b := rfl
theorem of_ok (e : Exp) : ∀ {ρ ρ' : Env} {v : Int} {l : Facts}, ev Γ z e ρ = .ok v ρ' → Typed Γ ρ → Sat ρ' l → Nums l → Is ρ' (of A Γ l e) v := by
  induction e with
  | lit t n =>
    intro ρ ρ' v l h w hs hn
    cases h
    have := (wrap_in t n).wide
    unfold of; dsimp only
    split
    · exact ⟨by simp only [BIG]; omega, .inl rfl, Int.le_refl _, by dsimp only; omega, fun _ h => by cases h⟩
    · rw [down_eq]
      exact ⟨by dsimp only; omega, .inr (by dsimp only; omega), by simp only [BIG, LEAST]; omega, by dsimp only; omega, fun _ h => by cases h⟩
  | var x =>
    intro ρ ρ' v l h w hs hn
    cases h
    have h1 := says_ok hs none (some x)
    have h2 := says_ok hs (some x) none
    have h3 := (w x).1
    have h4 := lo_least (Γ x)
    have e1 : val ρ (some x) = ρ x := rfl
    have e2 : val ρ none = 0 := rfl
    unfold Le at h1 h2; rw [e1, e2] at h1 h2
    unfold of; dsimp only
    refine ⟨by dsimp only; omega, ?_, ?_, ?_, ?_⟩
    · dsimp only; simp only [BIG]; split
      · exact .inl rfl
      · omega
    · dsimp only; simp only [BIG]; split <;> omega
    · have h5 := (says_num hn none (some x)).2
      have h6 : (Γ x).lo < BIG := by cases Γ x <;> decide
      dsimp only; omega
    · intro y hy; cases hy; exact ⟨by simp, by dsimp only; decide, by dsimp only; decide⟩
  | bin o a b iha ihb =>
    intro ρ ρ' v l h w hs hn
    obtain ⟨x, ρ1, ha, h⟩ := then_ok h
    obtain ⟨y, ρ2, hb, h⟩ := then_ok h
    cases h
    unfold of
    split
    · rename_i hc
      simp only [quiet_eq, Bool.and_eq_true, beq_iff_eq] at hc
      have ⟨w1, t1⟩ := ev_ty a ha w
      have ⟨w2, t2⟩ := ev_ty b hb w1
      have he := ev_plain b hb hc.1
      subst he
      exact with_ok z hs hn w1 (iha ha w hs hn) (ihb hb w1 hs hn) t1 (by rw [hc.2]; exact t2) o
    · exact is_every (wrap_in _ _)
  | cast t a iha =>
    intro ρ ρ' v l h w hs hn
    obtain ⟨x, ρ1, ha, h⟩ := then_ok h
    cases h
    have ih := iha ha w hs hn
    have t1 := (ev_ty a ha w).2.wide
    unfold of; dsimp only
    split
    · rename_i hc
      have : InT t x := by
        have h1 := ih.lo; have h2 := ih.hi; have h3 := ih.top
        cases t with
        | u16 => simp only [InT, Ty.lo, Ty.hi] at *; omega
        | i16 => simp only [InT, Ty.lo, Ty.hi, BIG] at *; have := hc.2.resolve_right (by decide); omega
      rw [wrap_id this]; exact ih
    · exact is_every (wrap_in _ _)
  | act x a b iha ihb =>
    intro ρ ρ' v l h w hs hn
    obtain ⟨y, ρ1, ha, h⟩ := then_ok h
    exact ihb h ((ev_ty a ha w).1.set _ _) hs hn
  | check a n u s iha ihn =>
    intro ρ ρ' v l h w hs hn
    obtain ⟨ρ1, m, ha, hm, h0, _⟩ := check_ok h
    unfold of
    split
    · rename_i hq
      have he := ev_plain n hm (by simpa only [quiet_eq] using hq)
      subst he
      have ih := iha ha w hs hn
      have h1 := ih.cap
      have h2 : (0:Int) < BIG := by decide
      have h3 := ih.lo
      exact ⟨show max (of A Γ l a).lo 0 ≤ v by omega, ih.hi, ih.top, show max (of A Γ l a).lo 0 < BIG by omega, ih.v⟩
    · have ih := is_every (ρ := ρ') (ev_ty a ha w).2
      exact ⟨h0, ih.hi, ih.top, (by decide : (0:Int) < BIG), ih.v⟩

theorem Is.nonneg {ρ : Env} {r : Value} {x : Int} (h : Is ρ r x) (h' : r.lo ≥ 0) : 0 ≤ x := Int.le_trans h' h.lo
theorem rem_le {a b : Int} (ha : 0 ≤ a) : arith z .rem a b ≤ a ∧ 0 ≤ arith z .rem a b := by
  show (if b = 0 then a else a.tmod b) ≤ a ∧ 0 ≤ (if b = 0 then a else a.tmod b)
  split
  · omega
  · have := tmod_le (b := b) ha; omega
theorem div_le' {a b : Int} (ha : 0 ≤ a) (hb : 0 < b) : arith z .div a b ≤ a ∧ 0 ≤ arith z .div a b := by
  have hb0 : ¬ b = 0 := by omega
  show (if b = 0 then z a else a.tdiv b) ≤ a ∧ 0 ≤ (if b = 0 then z a else a.tdiv b)
  rw [ite_eq_right hb0, tdiv_pos ha]
  have := div_le (a := a) (b := b) (X := a) (L := b) ha (by omega) hb (by omega)
  omega

/-- If it says that a check may be left out, the index is inside. -/
theorem under_ok (e : Exp) : ∀ {ρ ρ' : Env} {v m more : Int} {l : Facts} {n : Value}, ev Γ z e ρ = .ok v ρ' → Typed Γ ρ → Sat ρ' l → Nums l →
    Is ρ' n m → more ≤ 1 → under A Γ l n e more = true → v + more ≤ m := by
  have direct : ∀ {ρ' : Env} {v m more : Int} {l : Facts} {n x : Value}, Sat ρ' l → Is ρ' x v → Is ρ' n m → more ≤ 1 →
      ((decide (x.hi ≠ BIG) && decide (high A x.hi more ≤ n.lo)) ||
      (match x.v, n.v with
        | some v, some w =>
          let d := follows A l (some v) (some w)
          (A.down || decide (d ≠ LEAST)) && decide (high A x.d more ≤ low A n.d d)
        | _, _ => false)) = true → v + more ≤ m := by
    intro ρ' v m more l n x hs hx hm h1 h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have h2 := hx.hi.resolve_left h.1
      have h3 := high_near (a := x.hi) (b := more) (Int.lt_iff_le_and_ne.mpr ⟨hx.top, h.1⟩) h1
      have := hm.lo; omega
    · split at h
      · rename_i y w hy hw
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨e1, _, h5⟩ := hx.v y hy
        obtain ⟨e2, _, _⟩ := hm.v w hw
        have h2 := follows_ok hs (some y) (some w)
        have h3 := low_le (a := n.d) (b := follows A l (some y) (some w)) (x := n.d) (y := val ρ' (some w) - val ρ' (some y)) (.inr (Int.le_refl _)) (h2.imp id (by omega))
        have h7 := high_gt x.d more
        have h3 := h3.resolve_left (fun e => by have := h.2; rw [e] at this; omega)
        have h4 := high_near (a := x.d) (b := more) h5 h1
        have h6 := h.2
        have e3 : val ρ' (some y) = ρ' y := rfl
        have e4 : val ρ' (some w) = ρ' w := rfl
        rw [e3, e4] at h3
        have := Int.le_trans h4 (Int.le_trans h6 h3)
        omega
      · cases h
  induction e with
  | lit t n =>
    intro ρ ρ' v m more l n h w hs hn hm h1 hu
    unfold under at hu
    rcases Bool.or_eq_true_iff.mp hu with hu | hu
    · exact direct hs (of_ok _ h w hs hn) hm h1 hu
    · simp at hu
  | var x =>
    intro ρ ρ' v m more l n h w hs hn hm h1 hu
    unfold under at hu
    rcases Bool.or_eq_true_iff.mp hu with hu | hu
    · exact direct hs (of_ok _ h w hs hn) hm h1 hu
    · simp at hu
  | act x a b iha ihb =>
    intro ρ ρ' v m more l n h w hs hn hm h1 hu
    unfold under at hu
    rcases Bool.or_eq_true_iff.mp hu with hu | hu
    · exact direct hs (of_ok _ h w hs hn) hm h1 hu
    · obtain ⟨y, ρ1, ha, h⟩ := then_ok h
      exact ihb h ((ev_ty a ha w).1.set _ _) hs hn hm h1 (Bool.and_eq_true_iff.mp hu).2
  | cast t a iha =>
    intro ρ ρ' v m more l n h w hs hn hm h1 hu
    unfold under at hu
    rcases Bool.or_eq_true_iff.mp hu with hu | hu
    · exact direct hs (of_ok _ h w hs hn) hm h1 hu
    · obtain ⟨x, ρ1, ha, h⟩ := then_ok h
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
      have h2 := iha ha w hs hn hm h1 hu.2.2
      have h3 := (of_ok a ha w hs hn).nonneg hu.2.1
      have h4 := (ev_ty a ha w).2.wide
      have : wrap t x ≤ x := by cases t <;> simp only [wrap] <;> omega
      omega
  | check a b u s iha ihb =>
    intro ρ ρ' v m more l n h w hs hn hm h1 hu
    unfold under at hu
    rcases Bool.or_eq_true_iff.mp hu with hu | hu
    · exact direct hs (of_ok _ h w hs hn) hm h1 hu
    · obtain ⟨ρ1, k, ha, hb, _⟩ := check_ok h
      simp only [Bool.and_eq_true, decide_eq_true_eq, quiet_eq] at hu
      have he := ev_plain b hb hu.2.1.1
      subst he
      exact iha ha w hs hn hm h1 hu.2.2
  | bin o a b iha ihb =>
    intro ρ ρ' v m more l n h w hs hn hm h1 hu
    unfold under at hu
    rcases Bool.or_eq_true_iff.mp hu with hu | hu
    · exact direct hs (of_ok _ h w hs hn) hm h1 hu
    · obtain ⟨x, ρ1, ha, h⟩ := then_ok h
      obtain ⟨y, ρ2, hb, h⟩ := then_ok h
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, Rule.all, Bool.not_true, Bool.false_eq_true, or_false] at hu
      obtain ⟨_, ⟨ho, hq⟩, hu⟩ := hu
      have he := ev_plain b hb hq
      subst he
      have ⟨w1, t1⟩ := ev_ty a ha w
      have ia := of_ok a ha w hs hn
      have ib := of_ok b hb w1 hs hn
      have least := ib.lo
      have key : ∀ {k : Int}, 0 ≤ k → k ≤ x → wrap (ty Γ a) k = k := fun h0 h1 => wrap_id (t1.down h0 h1)
      rcases hu with hu | hu
      · obtain ⟨⟨hd, ha0⟩, hu⟩ := hu
        have h2 := iha ha w hs hn hm h1 hu
        have h0 := ia.nonneg ha0
        rcases ho with rfl | rfl
        · have h3 := div_le' (z := z) (a := x) (b := y) h0 (Int.lt_of_lt_of_le (hd.resolve_left (by simp)) least)
          rw [key h3.2 h3.1]; omega
        · have h3 := rem_le (z := z) (a := x) (b := y) h0
          rw [key h3.2 h3.1]; omega
      · obtain ⟨⟨⟨⟨rfl, hd⟩, ha0⟩, hb0⟩, hu'⟩ := hu
        have h2 := ihb hb w1 hs hn hm (by omega) hu'
        have hd : (of A Γ l b).lo > 0 := hd.resolve_left id
        have h0 := ia.nonneg ha0
        have hy : 0 < y := Int.lt_of_lt_of_le hd least
        have h3 := rem_le (z := z) (a := x) (b := y) h0
        have hyn : ¬ y = 0 := by omega
        have h4 : arith z .rem x y ≤ y - 1 := by
          show (if y = 0 then x else x.tmod y) ≤ y - 1
          rw [ite_eq_right hyn]; exact tmod_lt hy
        rw [key h3.2 h3.1]; omega

/-! ## Behind a comparison and behind an assignment -/
theorem learn_num {l : Facts} (h : Nums l) (a b : Exp) (more : Int) : Nums (learn A Γ l a b more) := by
  have h1 : ∀ {x y : Value} {l : Facts}, Nums l → Nums (learnTop A x y more l) := by
    intro x y l h; unfold learnTop; split
    · split
      · exact h
      · exact add_num h
    · exact h
  have h2 : ∀ {x y : Value} {l : Facts}, Nums l → Nums (learnBoth A x y more l) := by
    intro x y l h; unfold learnBoth; split
    · exact add_num h
    · exact h
  have h3 : ∀ {x y : Value} {l : Facts}, Nums l → Nums (learnLow A x y more l) := by
    intro x y l h; unfold learnLow; split
    · exact add_num h
    · exact h
  exact h3 (h2 (h1 h))
theorem learn_ok {ρ : Env} {l : Facts} (h : Sat ρ l) {a b : Exp} {x y more : Int} (hx : Is ρ (of A Γ l a) x) (hy : Is ρ (of A Γ l b) y) (hxy : x + more ≤ y) :
    Sat ρ (learn A Γ l a b more) := by
  unfold learn
  generalize of A Γ l a = r at *
  generalize of A Γ l b = q at *
  have e1 : ∀ v, val ρ (some v) = ρ v := fun _ => rfl
  have e2 : val ρ none = 0 := rfl
  have hm := low_le (a := r.d) (b := more) (.inr (Int.le_refl _)) (.inr (Int.le_refl _))
  have h1 : Sat ρ (learnTop A r q more l) := by
    unfold learnTop; split
    · rename_i v hv
      have hd := (hx.v v hv).1
      split
      · exact h
      · rename_i hb
        refine add_ok h ((low_le hm (neg_le (Int.le_refl _))).imp id fun h => ?_)
        have := hy.hi.resolve_left hb
        rw [e1, e2]; omega
    · exact h
  have h2 : Sat ρ (learnBoth A r q more (learnTop A r q more l)) := by
    unfold learnBoth; split
    · rename_i v w hv hw
      have hd := (hx.v v hv).1
      have hw := (hy.v w hw).1
      refine add_ok h1 ((low_le hm (neg_le (Int.le_refl _))).imp id fun h => ?_)
      rw [e1, e1]; omega
    · exact h1
  unfold learnLow; split
  · rename_i w hw
    have hw := (hy.v w hw).1
    have hm := low_le (a := r.lo) (b := more) (.inr hx.lo) (.inr (Int.le_refl _))
    refine add_ok h2 ((low_le hm (neg_le (Int.le_refl _))).imp id fun h => ?_)
    rw [e2, e1]; omega
  · exact h2
theorem differs_num {l : Facts} (h : Nums l) (a b : Exp) : Nums (differs A Γ l a b) := by
  have h1 : ∀ {x y : Value} {l : Facts}, Nums l → Nums (notLow A x y l) := by
    intro x y l h; unfold notLow; split
    · split
      · exact add_num h
      · exact h
    · exact h
  have h2 : ∀ {x y : Value} {l : Facts}, Nums l → Nums (notTop A x y l) := by
    intro x y l h; unfold notTop; split
    · split
      · exact add_num h
      · exact h
    · exact h
  unfold differs; split
  · exact h
  · exact h2 (h1 h)
theorem differs_ok {ρ : Env} {l : Facts} (h : Sat ρ l) {a b : Exp} {x y : Int} (hx : Is ρ (of A Γ l a) x) (hy : Is ρ (of A Γ l b) y) (hxy : x ≠ y) :
    Sat ρ (differs A Γ l a b) := by
  unfold differs
  generalize of A Γ l a = r at *
  generalize of A Γ l b = q at *
  have e1 : ∀ v, val ρ (some v) = ρ v := fun _ => rfl
  have e2 : val ρ none = 0 := rfl
  have h1 := hx.lo; have h2 := hy.lo; have h3 := hx.hi; have h4 := hy.hi; have h5 := hy.top
  split
  · exact h
  · rename_i he
    have he : q.lo = q.hi := Classical.not_not.mp he
    have hn : Sat ρ (notLow A r q l) := by
      unfold notLow; split
      · rename_i v hv
        have hd := (hx.v v hv).1
        split
        · refine add_ok h ((low_le (x := x) ?_ (neg_le (Int.le_refl _))).imp id fun h => ?_)
          · split
            · exact .inl rfl
            · exact .inr (by omega)
          · rw [e1, e2]; omega
        · exact h
      · exact h
    unfold notTop; split
    · rename_i v hv
      have hd := (hx.v v hv).1
      split
      · rename_i hc
        have hb : r.hi ≠ BIG := by have := hy.cap; omega
        have h3 := h3.resolve_left hb
        rw [down_eq]
        refine add_ok hn ((low_le (.inr (Int.le_refl (r.d + 1))) (neg_le (Int.le_refl r.hi))).imp id fun h => ?_)
        rw [e1, e2]; omega
      · exact hn
    · exact hn

theorem evC_ty (c : Cond) : ∀ {ρ ρ' : Env} {r : Bool}, evC Γ z c ρ = .ok r ρ' → Typed Γ ρ → Typed Γ ρ' := by
  induction c with
  | cmp o a b =>
    intro ρ ρ' r h w
    obtain ⟨x, ρ1, ha, h⟩ := then_ok h
    obtain ⟨y, ρ2, hb, h⟩ := then_ok h
    cases h; exact (ev_ty b hb (ev_ty a ha w).1).1
  | not c ih =>
    intro ρ ρ' r h w
    obtain ⟨x, ρ1, ha, h⟩ := then_ok h
    cases h; exact ih ha w
  | and c d ihc ihd =>
    intro ρ ρ' r h w
    obtain ⟨x, ρ1, ha, h⟩ := then_ok h
    cases x
    · cases h; exact ihc ha w
    · exact ihd h (ihc ha w)
  | or c d ihc ihd =>
    intro ρ ρ' r h w
    obtain ⟨x, ρ1, ha, h⟩ := then_ok h
    cases x
    · exact ihd h (ihc ha w)
    · cases h; exact ihc ha w
theorem evC_plain (c : Cond) : ∀ {ρ ρ' : Env} {r : Bool}, evC Γ z c ρ = .ok r ρ' → c.plain = true → ρ' = ρ := by
  induction c with
  | cmp o a b =>
    intro ρ ρ' r h p
    obtain ⟨p1, p2⟩ := Bool.and_eq_true_iff.mp p
    obtain ⟨x, ρ1, ha, h⟩ := then_ok h
    obtain ⟨y, ρ2, hb, h⟩ := then_ok h
    cases h; rw [ev_plain b hb p2, ev_plain a ha p1]
  | not c ih =>
    intro ρ ρ' r h p
    obtain ⟨x, ρ1, ha, h⟩ := then_ok h
    cases h; exact ih ha p
  | and c d ihc ihd =>
    intro ρ ρ' r h p
    obtain ⟨p1, p2⟩ := Bool.and_eq_true_iff.mp p
    obtain ⟨x, ρ1, ha, h⟩ := then_ok h
    cases x
    · cases h; exact ihc ha p1
    · rw [ihd h p2, ihc ha p1]
  | or c d ihc ihd =>
    intro ρ ρ' r h p
    obtain ⟨p1, p2⟩ := Bool.and_eq_true_iff.mp p
    obtain ⟨x, ρ1, ha, h⟩ := then_ok h
    cases x
    · rw [ihd h p2, ihc ha p1]
    · cases h; exact ihc ha p1
theorem assume_num (c : Cond) : ∀ {l : Facts} (yes : Bool), Nums l → Nums (assume A Γ l c yes) := by
  induction c with
  | cmp o a b =>
    intro l yes h
    unfold assume; split
    · cases o <;> cases yes <;> first
        | exact learn_num (learn_num h _ _ _) _ _ _
        | exact differs_num (differs_num h _ _) _ _
        | exact learn_num h _ _ _
    · exact h
  | not c ih => intro l yes h; exact ih _ h
  | and c d ihc ihd =>
    intro l yes h
    unfold assume; split
    · refine ihd _ ?_; split
      · exact ihc _ h
      · exact h
    · exact h
  | or c d ihc ihd =>
    intro l yes h
    unfold assume; split
    · exact h
    · refine ihd _ ?_; split
      · exact ihc _ h
      · exact h
theorem assume_ok (c : Cond) : ∀ {ρ ρ' : Env} {l : Facts} {r : Bool}, evC Γ z c ρ = .ok r ρ' → Typed Γ ρ → Sat ρ' l → Nums l → Sat ρ' (assume A Γ l c r) := by
  induction c with
  | cmp o a b =>
    intro ρ ρ' l r h w hs hn
    obtain ⟨x, ρ1, ha, h⟩ := then_ok h
    obtain ⟨y, ρ2, hb, h⟩ := then_ok h
    cases h
    unfold assume; split
    · rename_i hq
      have he := ev_plain b hb hq
      subst he
      have ⟨w1, t1⟩ := ev_ty a ha w
      have t1 := t1.wide
      have t2 := (ev_ty b hb w1).2.wide
      have is : ∀ {l}, Sat ρ' l → Nums l → Is ρ' (of A Γ l a) x ∧ Is ρ' (of A Γ l b) y := fun hs hn => ⟨of_ok a ha w hs hn, of_ok b hb w1 hs hn⟩
      have two : x = y → Sat ρ' (learn A Γ (learn A Γ l a b 0) b a 0) := by
        intro e
        have h1 := learn_ok hs (is hs hn).1 (is hs hn).2 (more := 0) (by omega)
        have h2 := is h1 (learn_num hn _ _ _)
        exact learn_ok h1 h2.2 h2.1 (by omega)
      have other : x ≠ y → Sat ρ' (differs A Γ (differs A Γ l a b) b a) := by
        intro e
        have h1 := differs_ok hs (is hs hn).1 (is hs hn).2 e
        have h2 := is h1 (differs_num hn _ _)
        exact differs_ok h1 h2.2 h2.1 (Ne.symm e)
      cases o <;> simp only [Cmp.holds]
      · by_cases e : x = y
        · rw [show (x == y) = true by simpa using e]; exact two e
        · rw [show (x == y) = false by simpa using e]; exact other e
      · by_cases e : x = y
        · rw [show (x != y) = false by simpa using e]; exact two e
        · rw [show (x != y) = true by simpa using e]; exact other e
      · by_cases e : x < y
        · rw [show decide (x < y) = true by simpa using e]; exact learn_ok hs (is hs hn).1 (is hs hn).2 (by omega)
        · rw [show decide (x < y) = false by simpa using e]; exact learn_ok hs (is hs hn).2 (is hs hn).1 (by omega)
      · by_cases e : x ≤ y
        · rw [show decide (x ≤ y) = true by simpa using e]; exact learn_ok hs (is hs hn).1 (is hs hn).2 (by omega)
        · rw [show decide (x ≤ y) = false by simpa using e]; exact learn_ok hs (is hs hn).2 (is hs hn).1 (by omega)
    · exact hs
  | not c ih =>
    intro ρ ρ' l r h w hs hn
    obtain ⟨x, ρ1, ha, h⟩ := then_ok h
    cases h
    show Sat _ (assume A Γ l c (!(!x)))
    rw [Bool.not_not]; exact ih ha w hs hn
  | and c d ihc ihd =>
    intro ρ ρ' l r h w hs hn
    obtain ⟨x, ρ1, ha, h⟩ := then_ok h
    cases x
    · cases h; exact hs
    · unfold assume
      cases r
      · exact hs
      · simp only [ite_true]
        have h : evC Γ z d ρ1 = .ok true ρ' := h
        have hg : Sat ρ' (if !A.order || d.plain then assume A Γ l c true else l) ∧ Nums (if !A.order || d.plain then assume A Γ l c true else l) := by
          split
          · rename_i hq
            have he := evC_plain d h hq
            subst he
            exact ⟨ihc ha w hs hn, assume_num c _ hn⟩
          · exact ⟨hs, hn⟩
        exact ihd h (evC_ty c ha w) hg.1 hg.2
  | or c d ihc ihd =>
    intro ρ ρ' l r h w hs hn
    obtain ⟨x, ρ1, ha, h⟩ := then_ok h
    cases x
    · unfold assume
      cases r
      · simp only [Bool.false_eq_true, ite_false]
        have h : evC Γ z d ρ1 = .ok false ρ' := h
        have hg : Sat ρ' (if !A.order || d.plain then assume A Γ l c false else l) ∧ Nums (if !A.order || d.plain then assume A Γ l c false else l) := by
          split
          · rename_i hq
            have he := evC_plain d h hq
            subst he
            exact ⟨ihc ha w hs hn, assume_num c _ hn⟩
          · exact ⟨hs, hn⟩
        exact ihd h (evC_ty c ha w) hg.1 hg.2
      · exact hs
    · cases h; exact hs

theorem most_ok (e : Exp) : ∀ {ρ ρ' : Env} {v : Int} {l : Facts} {w : Nat}, ev Γ z e ρ = .ok v ρ' → Typed Γ ρ → Sat ρ' l → Nums l → most A Γ l e = some w → v ≤ ρ' w := by
  induction e with
  | lit t n => intro ρ ρ' v l w h _ _ _ hm; cases hm
  | var x => intro ρ ρ' v l w h _ _ _ hm; cases hm
  | cast t a _ => intro ρ ρ' v l w h _ _ _ hm; cases hm
  | check a n u s _ _ => intro ρ ρ' v l w h _ _ _ hm; cases hm
  | act x a b iha ihb =>
    intro ρ ρ' v l w h hw hs hn hm
    obtain ⟨y, ρ1, ha, h⟩ := then_ok h
    exact ihb h ((ev_ty a ha hw).1.set _ _) hs hn hm
  | bin o a b iha ihb =>
    intro ρ ρ' v l w h hw hs hn hm
    obtain ⟨x, ρ1, ha, h⟩ := then_ok h
    obtain ⟨y, ρ2, hb, h⟩ := then_ok h
    cases h
    unfold most at hm
    split at hm
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, Rule.all, Bool.not_true, Bool.false_eq_true, or_false] at hc
      obtain ⟨⟨⟨⟨ho, hq⟩, h0⟩, hd⟩, hz⟩ := hc
      have he := ev_plain b hb hq
      subst he
      have ⟨w1, t1⟩ := ev_ty a ha hw
      have ia := of_ok a ha hw hs hn
      have ib := of_ok b hb w1 hs hn
      have hx := (ia.v w hm).1
      have h0 := ia.nonneg h0
      have hd : (of A Γ l a).d = 0 := hd
      rcases ho with rfl | rfl
      · have hz : 0 < (of A Γ l b).lo := hz.resolve_left (by simp)
        have h3 := div_le' (z := z) (a := x) (b := y) h0 (Int.lt_of_lt_of_le hz ib.lo)
        rw [wrap_id (t1.down h3.2 h3.1)]; omega
      · have h3 := rem_le (z := z) (a := x) (b := y) h0
        rw [wrap_id (t1.down h3.2 h3.1)]; omega
    · cases hm
theorem copy_num {l : Facts} (h : Nums l) (x : Nat) (t : Value) : Nums (copy A l x t) := by
  unfold copy; split
  rename_i w _
  · refine add_num (add_num (fold_inv (P := Nums) l _ h fun m f _ hm => ?_))
    have : Nums (if f.a = some w ∧ f.b ≠ none then add m (some x) f.b (low A f.d (neg t.d)) else m) := by
      split
      · exact add_num hm
      · exact hm
    show Nums (if _ then _ else _)
    split
    · exact add_num this
    · exact this
  · exact h
theorem copy_ok {ρ : Env} {l : Facts} (h : Sat ρ l) {x : Nat} {t : Value} (hx : ∀ w, t.v = some w → ρ x = ρ w + t.d ∧ LEAST < t.d) : Sat ρ (copy A l x t) := by
  unfold copy; split
  · rename_i w hw
    obtain ⟨hx, hd⟩ := hx w hw
    have e1 : ∀ v, val ρ (some v) = ρ v := fun _ => rfl
    refine add_ok (add_ok (fold_inv (P := Sat ρ) l _ h fun m f hf hm => ?_) ((neg_le (Int.le_refl _)).imp id fun h => ?_)) (.inr ?_)
    · have h0 := h f hf
      have : Sat ρ (if f.a = some w ∧ f.b ≠ none then add m (some x) f.b (low A f.d (neg t.d)) else m) := by
        split
        · rename_i e
          rw [e.1] at h0
          refine add_ok hm ((low_le (x := val ρ f.b - ρ w) (h0.imp id fun h => ?_) (neg_le (Int.le_refl _))).imp id fun h => ?_)
          · rw [e1] at h; omega
          · rw [e1]; omega
        · exact hm
      show Sat ρ (if _ then _ else _)
      split
      · rename_i e
        rw [e.1] at h0
        refine add_ok this ((low_le (x := ρ w - val ρ f.a) (h0.imp id fun h => ?_) (.inr (Int.le_refl t.d))).imp id fun h => ?_)
        · rw [e1] at h; omega
        · rw [e1]; omega
      · exact this
    · rw [e1, e1]; omega
    · rw [e1, e1]; omega
  · exact h
theorem move_num {l : Facts} (h : Nums l) (x : Nat) (d : Int) : Nums (move A l x d) := by
  intro f hf
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
  have h1 := low_lo g.d (neg d); have h2 := low_lo g.d d
  have h3 := low_big g.d (neg d); have h4 := low_big g.d d
  have e : BIG = 32767 := rfl
  have e' : LEAST = -32768 := rfl
  split
  · exact h g hg
  · split
    · dsimp only; rw [down_eq]; unfold Num; omega
    · split
      · dsimp only; rw [down_eq]; unfold Num; omega
      · exact h g hg
theorem move_ok {ρ : Env} {l : Facts} (h : Sat ρ l) (x : Nat) (d : Int) : Sat (ρ.set x (ρ x + d)) (move A l x d) := by
  intro f hf
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
  have h0 := h g hg
  have e1 : val (ρ.set x (ρ x + d)) (some x) = ρ x + d := by simp [val, Env.set]
  have e2 : val ρ (some x) = ρ x := rfl
  have e : BIG = 32767 := rfl
  have e' : LEAST = -32768 := rfl
  by_cases hab : g.a = g.b
  · rw [ite_eq_left hab]; unfold Le at *; rw [hab] at h0 ⊢; omega
  rw [ite_eq_right hab]
  by_cases ha : g.a = some x
  · rw [ite_eq_left ha]
    have hb : g.b ≠ some x := fun e => hab (by rw [ha, e])
    unfold Le at h0; rw [ha, e2] at h0
    have := low_le (x := val ρ g.b - ρ x) (h0.imp id fun h => by omega) (neg_le (Int.le_refl d))
    dsimp only; rw [down_eq]; unfold Le; rw [ha, e1, val_set hb]; omega
  · rw [ite_eq_right ha]
    by_cases hb : g.b = some x
    · rw [ite_eq_left hb]
      unfold Le at h0; rw [hb, e2] at h0
      have := low_le (x := ρ x - val ρ g.a) (h0.imp id fun h => by omega) (.inr (Int.le_refl d))
      dsimp only; rw [down_eq]; unfold Le; rw [hb, e1, val_set ha]; omega
    · rw [ite_eq_right hb]; unfold Le at *; rw [val_set ha, val_set hb]; exact h0
theorem give_num {l : Facts} (h : Nums l) (x : Nat) (e : Exp) : Nums (give A Γ l x e) := by
  unfold give; dsimp only
  split
  · exact forget_num h x
  · split
    · exact move_num h x _
    · refine add_num (add_num ?_)
      have := copy_num (forget_num h x) x (of A Γ l e)
      unfold atMost; split
      · split
        · exact this
        · exact add_num this
      · exact this

theorem give_ok {ρ ρ' : Env} {l : Facts} {e : Exp} {v : Int} {x : Nat} (h : ev Γ z e ρ = .ok v ρ') (w : Typed Γ ρ) (hs : Sat ρ' l) (hn : Nums l) :
    Sat (ρ'.set x (wrap (Γ x) v)) (give A Γ l x e) := by
  unfold give; dsimp only
  split
  · exact forget_ok hs x _
  · rename_i hty
    have hty : Γ x = ty Γ e := Classical.not_not.mp hty
    have ⟨w', t⟩ := ev_ty e h w
    rw [wrap_id (by rw [hty]; exact t)]
    have hv := of_ok e h w hs hn
    split
    · rename_i hx
      rw [(hv.v x hx).1]; exact move_ok hs x _
    · rename_i hx
      have e1 : val (ρ'.set x v) (some x) = v := by simp [val, Env.set]
      have e2 : val (ρ'.set x v) none = 0 := rfl
      have he : ∀ w, w ≠ x → ρ'.set x v w = ρ' w := fun w hw => by simp [Env.set, hw]
      have hself : ρ'.set x v x = v := by simp [Env.set]
      have h1 := copy_ok (forget_ok hs x v) (x := x) (t := of A Γ l e) (by
        intro y hy
        obtain ⟨a, b, _⟩ := hv.v y hy
        rw [hself, he y (fun e => hx (e ▸ hy))]; exact ⟨a, b⟩)
      have h2 : Sat (ρ'.set x v) (atMost (copy A (forget A l x) x (of A Γ l e)) x (most A Γ l e)) := by
        unfold atMost; split
        · rename_i y hy
          split
          · exact h1
          · rename_i hyx
            have := most_ok e h w hs hn hy
            refine add_ok h1 (.inr ?_)
            show val (ρ'.set x v) (some x) + 0 ≤ ρ'.set x v y
            rw [e1, he y hyx]; omega
        · exact h1
      refine add_ok (add_ok h2 (.inr ?_)) ?_
      · rw [e1, e2]; have := hv.lo; omega
      · split
        · exact .inl rfl
        · rename_i hb
          refine (neg_le (hv.hi.resolve_left hb)).imp id fun h => ?_
          rw [e1, e2]; omega

/-! ## Along the ways -/
def Holds (ρ : Env) (L : At) : Prop := ∃ l, L = some l ∧ Sat ρ l
def NumsAt (L : At) : Prop := ∀ l, L = some l → Nums l
theorem NumsAt.map {L : At} {f : Facts → Facts} (h : NumsAt L) (hf : ∀ l, Nums l → Nums (f l)) : NumsAt (L.map f) := by
  intro l e
  cases L with
  | none => cases e
  | some m => cases e; exact hf m (h m rfl)
theorem Holds.map {ρ ρ' : Env} {L : At} {f : Facts → Facts} (h : Holds ρ L) (hf : ∀ l, L = some l → Sat ρ l → Sat ρ' (f l)) : Holds ρ' (L.map f) := by
  obtain ⟨l, rfl, h⟩ := h; exact ⟨f l, rfl, hf l rfl h⟩
theorem joinAt_num {L M : At} (h : NumsAt L) (h' : NumsAt M) : NumsAt (joinAt A L M) := by
  cases L <;> cases M
  · exact h
  · exact h'
  · exact h
  · intro l e; cases e; exact join_num (h _ rfl) (h' _ rfl)
theorem joinAt_l {ρ : Env} {L M : At} (h : Holds ρ L) (h' : NumsAt M) : Holds ρ (joinAt A L M) := by
  obtain ⟨l, rfl, h⟩ := h
  cases M with
  | none => exact ⟨l, rfl, h⟩
  | some m => exact ⟨_, rfl, joinL h (h' m rfl)⟩
theorem joinAt_r {ρ : Env} {L M : At} (h : Holds ρ M) : Holds ρ (joinAt A L M) := by
  obtain ⟨m, rfl, h⟩ := h
  cases L with
  | none => exact ⟨m, rfl, h⟩
  | some l => exact ⟨_, rfl, joinR h⟩
theorem bind_some {α β : Type} {o : Option α} {f : α → Option β} {b : β} (h : o.bind f = some b) : ∃ a, o = some a ∧ f a = some b := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩
theorem vis_num (e : Exp) : ∀ {L M : At}, vis A Γ e L = some M → NumsAt L → NumsAt M := by
  induction e with
  | lit t n => intro L M h hn; cases h; exact hn
  | var x => intro L M h hn; cases h; exact hn
  | cast t a iha => intro L M h hn; exact iha h hn
  | bin o a b iha ihb =>
    intro L M h hn
    obtain ⟨L1, h1, h2⟩ := bind_some h
    exact ihb h2 (iha h1 hn)
  | act x a b iha ihb =>
    intro L M h hn
    obtain ⟨L1, h1, h2⟩ := bind_some h
    exact ihb h2 ((iha h1 hn).map fun l hl => give_num hl x a)
  | check a n u s iha ihn =>
    intro L M h hn
    obtain ⟨L1, h1, h2⟩ := bind_some h
    obtain ⟨L0, h0, h1⟩ := bind_some h1
    have hn := ihn h1 (iha h0 hn)
    cases L1 with
    | none => cases h2; exact hn
    | some l =>
      cases s with
      | true =>
        have h2 : (if pass A Γ l a n (if u then 0 else 1) then some (some l) else none) = some M := h2
        by_cases hp : pass A Γ l a n (if u then 0 else 1)
        · rw [ite_eq_left hp] at h2; cases h2; exact hn
        · rw [ite_eq_right hp] at h2; cases h2
      | false =>
        have h2 : some (some (after A Γ l a n (if u then 0 else 1))) = some M := h2
        cases h2
        intro l' e; cases e
        unfold after
        split
        · refine learn_num ?_ _ _ _
          split
          · exact add_num (hn l rfl)
          · exact hn l rfl
        · exact hn l rfl
/-- Working out an expression, no check that was left out fails, and what is known is true. -/
def Fine {α : Type} (M : At) : Res α → Prop
  | .ok _ ρ => Holds ρ M
  | .bad => False
  | _ => True
theorem Fine.then {α β : Type} {r : Res α} {f : α → Env → Res β} {M N : At} (h : Fine M r) (hf : ∀ v ρ, r = .ok v ρ → Holds ρ M → Fine N (f v ρ)) : Fine N (r.then f) := by
  cases r with
  | ok v ρ => exact hf v ρ rfl h
  | trap => trivial
  | bad => exact h
  | out => trivial
theorem vis_ok (e : Exp) : ∀ {L M : At} {ρ : Env}, vis A Γ e L = some M → NumsAt L → Typed Γ ρ → Holds ρ L → Fine M (ev Γ z e ρ) := by
  induction e with
  | lit t n => intro L M ρ h _ _ hs; cases h; exact hs
  | var x => intro L M ρ h _ _ hs; cases h; exact hs
  | cast t a iha => intro L M ρ h hn w hs; exact (iha h hn w hs).then fun v ρ' _ hs => hs
  | bin o a b iha ihb =>
    intro L M ρ h hn w hs
    obtain ⟨L1, h1, h2⟩ := bind_some h
    refine (iha h1 hn w hs).then fun v ρ' he hs => ?_
    exact (ihb h2 (vis_num a h1 hn) (ev_ty a he w).1 hs).then fun v ρ' _ hs => hs
  | act x a b iha ihb =>
    intro L M ρ h hn w hs
    obtain ⟨L1, h1, h2⟩ := bind_some h
    refine (iha h1 hn w hs).then fun v ρ' he hs => ?_
    have hn1 := vis_num a h1 hn
    exact ihb h2 (hn1.map fun l hl => give_num hl x a) ((ev_ty a he w).1.set _ _) (hs.map fun l hl hs => give_ok he w hs (hn1 l hl))
  | check a n u s iha ihn =>
    intro L M ρ h hn w hs
    obtain ⟨L1, h1, h2⟩ := bind_some h
    obtain ⟨L0, h0, h1⟩ := bind_some h1
    have hn0 := vis_num a h0 hn
    have hn1 := vis_num n h1 hn0
    refine (iha h0 hn w hs).then fun x ρ1 ha hs0 => ?_
    have w1 := (ev_ty a ha w).1
    refine (ihn h1 hn0 w1 hs0).then fun m ρ2 hm hs => ?_
    obtain ⟨l, rfl, hsl⟩ := hs
    have hs := hsl
    have hl := hn1 l rfl
    have im := of_ok n hm w1 hs hl
    generalize hmore : (if u then 0 else 1 : Int) = more at h2
    have hm1 : more ≤ 1 := by subst hmore; split <;> omega
    show Fine M (if 0 ≤ x ∧ x + more ≤ m then Res.ok x ρ2 else if s then .bad else .trap)
    cases s with
    | true =>
      have h2 : (if pass A Γ l a n more then some (some l) else none) = some M := h2
      by_cases hp : pass A Γ l a n more
      · rw [ite_eq_left hp] at h2; cases h2
        unfold pass at hp
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
        have he := ev_plain n hm hp.1.1
        subst he
        have ix := of_ok a ha w hs hl
        rw [ite_eq_left ⟨ix.nonneg hp.1.2, under_ok a ha w hs hl im hm1 hp.2⟩]
        exact ⟨l, rfl, hs⟩
      · rw [ite_eq_right hp] at h2; cases h2
    | false =>
      have h2 : some (some (after A Γ l a n more)) = some M := h2
      cases h2
      by_cases hc : 0 ≤ x ∧ x + more ≤ m
      · rw [ite_eq_left hc]
        refine ⟨_, rfl, ?_⟩
        unfold after; split
        · rename_i hq
          have he := ev_plain n hm hq
          subst he
          have ix := of_ok a ha w hs hl
          have key : ∀ {l'}, Sat ρ2 l' → Nums l' → Sat ρ2 (learn A Γ l' a n more) := fun hs hl =>
            learn_ok hs (of_ok a ha w hs hl) (of_ok n hm w1 hs hl) hc.2
          refine key ?_ ?_
          · split
            · rename_i v hv
              refine add_ok hs ((neg_le (Int.le_refl _)).imp id fun h => ?_)
              have := (ix.v v hv).1
              show 0 + neg (of A Γ l a).d ≤ ρ2 v
              omega
            · exact hs
          · split
            · exact add_num hl
            · exact hl
        · exact hs
      · rw [ite_eq_right hc]; trivial
theorem visC_num (c : Cond) : ∀ {L M : At}, visC A Γ c L = some M → NumsAt L → NumsAt M := by
  induction c with
  | cmp o a b =>
    intro L M h hn
    obtain ⟨L1, h1, h2⟩ := bind_some h
    exact vis_num b h2 (vis_num a h1 hn)
  | not c ih => intro L M h hn; exact ih h hn
  | and c d ihc ihd =>
    intro L M h hn
    obtain ⟨L1, h1, h2⟩ := bind_some h
    obtain ⟨N, h3, h4⟩ := Option.map_eq_some_iff.mp h2
    have hn1 := ihc h1 hn
    subst h4; exact joinAt_num (ihd h3 (hn1.map fun l hl => assume_num c _ hl)) hn1
  | or c d ihc ihd =>
    intro L M h hn
    obtain ⟨L1, h1, h2⟩ := bind_some h
    obtain ⟨N, h3, h4⟩ := Option.map_eq_some_iff.mp h2
    have hn1 := ihc h1 hn
    subst h4; exact joinAt_num (ihd h3 (hn1.map fun l hl => assume_num c _ hl)) hn1
theorem visC_ok (c : Cond) : ∀ {L M : At} {ρ : Env}, visC A Γ c L = some M → NumsAt L → Typed Γ ρ → Holds ρ L → Fine M (evC Γ z c ρ) := by
  induction c with
  | cmp o a b =>
    intro L M ρ h hn w hs
    obtain ⟨L1, h1, h2⟩ := bind_some h
    refine (vis_ok a h1 hn w hs).then fun v ρ' he hs => ?_
    exact (vis_ok b h2 (vis_num a h1 hn) (ev_ty a he w).1 hs).then fun v ρ' _ hs => hs
  | not c ih => intro L M ρ h hn w hs; exact (ih h hn w hs).then fun v ρ' _ hs => hs
  | and c d ihc ihd =>
    intro L M ρ h hn w hs
    obtain ⟨L1, h1, h2⟩ := bind_some h
    obtain ⟨N, h3, h4⟩ := Option.map_eq_some_iff.mp h2
    have hn1 := visC_num c h1 hn
    subst h4
    refine (ihc h1 hn w hs).then fun v ρ' he hs => ?_
    have hna := hn1.map fun l hl => assume_num (Γ := Γ) c true hl
    cases v
    · exact joinAt_r hs
    · have := ihd h3 hna (evC_ty c he w) (hs.map fun l hl hs => assume_ok c he w hs (hn1 l hl))
      show Fine _ (evC Γ z d ρ')
      cases hr : evC Γ z d ρ' <;> rw [hr] at this
      · exact joinAt_l this hn1
      · trivial
      · exact this
      · trivial
  | or c d ihc ihd =>
    intro L M ρ h hn w hs
    obtain ⟨L1, h1, h2⟩ := bind_some h
    obtain ⟨N, h3, h4⟩ := Option.map_eq_some_iff.mp h2
    have hn1 := visC_num c h1 hn
    subst h4
    refine (ihc h1 hn w hs).then fun v ρ' he hs => ?_
    have hna := hn1.map fun l hl => assume_num (Γ := Γ) c false hl
    cases v
    · have := ihd h3 hna (evC_ty c he w) (hs.map fun l hl hs => assume_ok c he w hs (hn1 l hl))
      show Fine _ (evC Γ z d ρ')
      cases hr : evC Γ z d ρ' <;> rw [hr] at this
      · exact joinAt_l this hn1
      · trivial
      · exact this
      · trivial
    · exact joinAt_r hs

theorem entails_ok {L : At} {I : Facts} (h : entails L I = true) : Nums I ∧ ∀ {ρ : Env}, Holds ρ L → Sat ρ I := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  have hI : Nums I := fun f hf => by simpa [Num] using List.all_eq_true.mp h1 f hf
  refine ⟨hI, ?_⟩
  rintro ρ ⟨l, rfl, hs⟩ f hf
  have h3 : f.d ≤ says l f.a f.b := by simpa using List.all_eq_true.mp h2 f hf
  have h4 := says_ok hs f.a f.b
  have h5 := hI f hf
  unfold Le Num at *; omega
theorem chk_num (s : Stmt) : ∀ {L M : At}, chk A Γ s L = some M → NumsAt L → NumsAt M := by
  induction s with
  | skip => intro L M h hn; cases h; exact hn
  | seq a b iha ihb =>
    intro L M h hn
    obtain ⟨L1, h1, h2⟩ := bind_some h
    exact ihb h2 (iha h1 hn)
  | set x e =>
    intro L M h hn
    obtain ⟨L1, h1, h2⟩ := Option.map_eq_some_iff.mp h
    subst h2; exact (vis_num e h1 hn).map fun l hl => give_num hl x e
  | eval e => intro L M h hn; exact vis_num e h hn
  | if_ c a b iha ihb =>
    intro L M h hn
    obtain ⟨L1, h1, h2⟩ := bind_some h
    obtain ⟨M1, h3, h4⟩ := bind_some h2
    obtain ⟨N1, h5, h6⟩ := Option.map_eq_some_iff.mp h4
    have hn1 := visC_num c h1 hn
    subst h6
    exact joinAt_num (iha h3 (hn1.map fun l hl => assume_num c _ hl)) (ihb h5 (hn1.map fun l hl => assume_num c _ hl))
  | loop I c s ih =>
    intro L M h hn
    unfold chk at h
    split at h
    · rename_i hI
      obtain ⟨L1, h1, h2⟩ := bind_some h
      obtain ⟨M1, h3, h4⟩ := bind_some h2
      split at h4
      · cases h4
        exact (visC_num c h1 fun l e => by cases e; exact (entails_ok hI).1).map fun l hl => assume_num c _ hl
      · cases h4
    · cases h
theorem run_ty (n : Nat) : ∀ (s : Stmt) {ρ ρ' : Env} {u : Unit}, run Γ z n s ρ = .ok u ρ' → Typed Γ ρ → Typed Γ ρ' := by
  induction n with
  | zero => intro s ρ ρ' u h; cases h
  | succ n ih =>
    intro s ρ ρ' u h w
    cases s with
    | skip => cases h; exact w
    | seq a b => obtain ⟨x, ρ1, h1, h2⟩ := then_ok h; exact ih b h2 (ih a h1 w)
    | set x e => obtain ⟨v, ρ1, h1, h2⟩ := then_ok h; cases h2; exact (ev_ty e h1 w).1.set _ _
    | eval e => obtain ⟨v, ρ1, h1, h2⟩ := then_ok h; cases h2; exact (ev_ty e h1 w).1
    | if_ c a b =>
      obtain ⟨v, ρ1, h1, h2⟩ := then_ok h
      cases v
      · exact ih b h2 (evC_ty c h1 w)
      · exact ih a h2 (evC_ty c h1 w)
    | loop I c s =>
      obtain ⟨v, ρ1, h1, h2⟩ := then_ok h
      cases v
      · cases h2; exact evC_ty c h1 w
      · obtain ⟨v, ρ2, h2, h3⟩ := then_ok h2; exact ih _ h3 (ih s h2 (evC_ty c h1 w))
theorem chk_ok (n : Nat) : ∀ (s : Stmt) {L M : At} {ρ : Env}, chk A Γ s L = some M → NumsAt L → Typed Γ ρ → Holds ρ L → Fine M (run Γ z n s ρ) := by
  induction n with
  | zero => intros; trivial
  | succ n ih =>
    intro s L M ρ h hn w hs
    cases s with
    | skip => cases h; exact hs
    | seq a b =>
      obtain ⟨L1, h1, h2⟩ := bind_some h
      exact (ih a h1 hn w hs).then fun v ρ' he hs => ih b h2 (chk_num a h1 hn) (run_ty n a he w) hs
    | set x e =>
      obtain ⟨L1, h1, h2⟩ := Option.map_eq_some_iff.mp h
      subst h2
      exact (vis_ok e h1 hn w hs).then fun v ρ' he hs => hs.map fun l hl hs => give_ok he w hs (vis_num e h1 hn l hl)
    | eval e => exact (vis_ok e h hn w hs).then fun v ρ' he hs => hs
    | if_ c a b =>
      obtain ⟨L1, h1, h2⟩ := bind_some h
      obtain ⟨M1, h3, h4⟩ := bind_some h2
      obtain ⟨N1, h5, h6⟩ := Option.map_eq_some_iff.mp h4
      have hn1 := visC_num c h1 hn
      subst h6
      refine (visC_ok c h1 hn w hs).then fun v ρ' he hs => ?_
      have w1 := evC_ty c he w
      have na := hn1.map fun l hl => assume_num (Γ := Γ) c true hl
      have nb := hn1.map fun l hl => assume_num (Γ := Γ) c false hl
      cases v
      · have := ih b h5 nb w1 (hs.map fun l hl hs => assume_ok c he w hs (hn1 l hl))
        show Fine _ (run Γ z n b ρ')
        cases hr : run Γ z n b ρ' <;> rw [hr] at this
        · exact joinAt_r this
        · trivial
        · exact this
        · trivial
      · have := ih a h3 na w1 (hs.map fun l hl hs => assume_ok c he w hs (hn1 l hl))
        show Fine _ (run Γ z n a ρ')
        cases hr : run Γ z n a ρ' <;> rw [hr] at this
        · exact joinAt_l this (chk_num b h5 nb)
        · trivial
        · exact this
        · trivial
    | loop I c s =>
      unfold chk at h
      split at h
      · rename_i hI
        obtain ⟨L1, h1, h2⟩ := bind_some h
        obtain ⟨M1, h3, h4⟩ := bind_some h2
        split at h4
        · rename_i hM
          cases h4
          have nI : NumsAt (some I) := fun l e => by cases e; exact (entails_ok hI).1
          have hn1 := visC_num c h1 nI
          have again : ∀ {K : At}, entails K I = true → chk A Γ (.loop I c s) K = some (L1.map fun l => assume A Γ l c false) := by
            intro K hK
            unfold chk
            rw [ite_eq_left hK, h1]
            show (chk A Γ s _).bind _ = _
            rw [h3]
            show (if _ then _ else _) = _
            rw [ite_eq_left hM]
          have start : Holds ρ (some I) := ⟨I, rfl, (entails_ok hI).2 hs⟩
          refine (visC_ok c h1 nI w start).then fun v ρ' he hs => ?_
          have w1 := evC_ty c he w
          cases v
          · exact hs.map fun l hl hs => assume_ok c he w hs (hn1 l hl)
          · have na := hn1.map fun l hl => assume_num (Γ := Γ) c true hl
            refine (ih s h3 na w1 (hs.map fun l hl hs => assume_ok c he w hs (hn1 l hl))).then fun v ρ2 he hs => ?_
            exact ih _ (again hM) (chk_num s h3 na) (run_ty n s he w1) hs
        · cases h4
      · cases h

/-- A check that this rule leaves out never fails, whatever the values are at the start.
    `Γ` are the types of the variables, `z` is a number divided by 0 (any), `n` is how long it runs. -/
theorem range_safe (Γ : Nat → Ty) (z : Int → Int) (s : Stmt) (M : At) (h : chk Rule.all Γ s (some []) = some M) (n : Nat) (ρ : Env) (w : ∀ x, InT (Γ x) (ρ x)) :
    run Γ z n s ρ ≠ .bad := by
  have := chk_ok (z := z) n s (ρ := ρ) h (fun l e => by cases e; intro f hf; simp at hf) w ⟨[], rfl, fun f hf => by simp at hf⟩
  intro e; rw [e] at this; exact this
/-- info: 'Ku.Range.range_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms range_safe
end Ku.Range
