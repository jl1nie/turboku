import Ku.Own
/-!
# What `check` lets through drops every value once

`own_safe`: no run ends in `bad`, and where the function returns, no value is left.
-/
namespace Ku.Own
set_option autoImplicit false

/-- What holds of the variables `l`, with what is known of them. -/
structure Inv (l : List Nat) (A : Abs) (σ : State) : Prop where
  there : ∀ v ∈ l, A v = .held → ∀ i, σ.cell v = some i → σ.alive i = true
  apart : ∀ u ∈ l, ∀ v ∈ l, u ≠ v → A u = .held → A v = .held → ∀ i, σ.cell u = some i → σ.cell v ≠ some i
  old : ∀ i, σ.alive i = true → i < σ.next
  /-- of any variable: what was given away has its bits too -/
  past : ∀ v i, σ.cell v = some i → i < σ.next
  owned : ∀ i, σ.alive i = true → ∃ v ∈ l, A v = .held ∧ σ.cell v = some i

theorem Inv.congr {l A B σ} (h : Inv l A σ) (e : ∀ v ∈ l, A v = B v) : Inv l B σ where
  there v hv hb := h.there v hv (by rw [e v hv]; exact hb)
  apart u hu v hv n hb hb' := h.apart u hu v hv n (by rw [e u hu]; exact hb) (by rw [e v hv]; exact hb')
  old := h.old
  past := h.past
  owned i hi := by
    obtain ⟨v, hv, hb, hc⟩ := h.owned i hi
    exact ⟨v, hv, by rw [← e v hv]; exact hb, hc⟩

theorem set_same (A : Abs) (x b) : A.set x b x = b := by simp [Abs.set]
theorem set_other (A : Abs) {x v} (b) (h : v ≠ x) : A.set x b v = A v := by simp [Abs.set, h]

/-- Dropping what is held. -/
theorem drop_ok {l A σ x o τ} (h : Inv l A σ) (hx : x ∈ l) (hb : A x = .held) (r : Run (.drop x) σ o τ) :
    o = .done ∧ Inv l (A.set x .gone) τ := by
  cases r with
  | drop_none e =>
    refine ⟨rfl, ?_, ?_, h.old, h.past, ?_⟩
    · intro v hv hb'; by_cases n : v = x
      · subst n; simp [set_same] at hb'
      · rw [set_other _ _ n] at hb'; exact h.there v hv hb'
    · intro u hu v hv n hu' hv'
      by_cases a : u = x
      · subst a; simp [set_same] at hu'
      by_cases b : v = x
      · subst b; simp [set_same] at hv'
      rw [set_other _ _ a] at hu'; rw [set_other _ _ b] at hv'
      exact h.apart u hu v hv n hu' hv'
    · intro i hi
      obtain ⟨v, hv, hb', hc⟩ := h.owned i hi
      have n : v ≠ x := by intro n; subst n; rw [e] at hc; cases hc
      exact ⟨v, hv, by rw [set_other _ _ n]; exact hb', hc⟩
  | @drop _ i _ e a =>
    refine ⟨rfl, ?_, ?_, ?_, h.past, ?_⟩
    · intro v hv hb' j hj; by_cases n : v = x
      · subst n; simp [set_same] at hb'
      · rw [set_other _ _ n] at hb'
        have : j ≠ i := by
          intro ji; subst ji
          exact h.apart x hx v hv (Ne.symm n) hb hb' j e hj
        simp only [State.kill, this, ite_false]
        exact h.there v hv hb' j hj
    · intro u hu v hv n hu' hv'
      by_cases a : u = x
      · subst a; simp [set_same] at hu'
      by_cases b : v = x
      · subst b; simp [set_same] at hv'
      rw [set_other _ _ a] at hu'; rw [set_other _ _ b] at hv'
      exact h.apart u hu v hv n hu' hv'
    · intro j hj
      by_cases ji : j = i
      · simp [State.kill, ji] at hj
      · simp only [State.kill, ji, ite_false] at hj; exact h.old j hj
    · intro j hj
      by_cases ji : j = i
      · simp [State.kill, ji] at hj
      · simp only [State.kill, ji, ite_false] at hj
        obtain ⟨v, hv, hb', hc⟩ := h.owned j hj
        have n : v ≠ x := by intro n; subst n; rw [e] at hc; cases hc; exact ji rfl
        exact ⟨v, hv, by rw [set_other _ _ n]; exact hb', hc⟩
  | drop_bad e a => rw [h.there x hx hb _ e] at a; cases a

/-- To forget a variable that holds nothing any more. -/
theorem Inv.weak {l A σ x b} (h : Inv l A σ) (n : A x ≠ .held ∨ b = .held) (n' : b = .held → A x = .held) :
    Inv l (A.set x b) σ := by
  have back : ∀ v, A.set x b v = .held → A v = .held := by
    intro v hb
    by_cases e : v = x
    · subst e; rw [set_same] at hb; exact n' hb
    · rw [set_other _ _ e] at hb; exact hb
  refine ⟨fun v hv hb => h.there v hv (back v hb), fun u hu v hv ne hu' hv' => h.apart u hu v hv ne (back u hu') (back v hv'), h.old, h.past, ?_⟩
  intro i hi
  obtain ⟨v, hv, hb, hc⟩ := h.owned i hi
  refine ⟨v, hv, ?_, hc⟩
  by_cases e : v = x
  · subst e; rw [set_same]; rcases n with q | q
    · exact absurd hb q
    · exact q
  · rw [set_other _ _ e]; exact hb

theorem skip_ok {σ o τ} (r : Run .skip σ o τ) : o = .done ∧ τ = σ := by cases r; exact ⟨rfl, rfl⟩

theorem free_ok {l A σ x o τ} (h : Inv l A σ) (hx : x ∈ l) (r : Run (free A x) σ o τ) :
    o = .done ∧ Inv l (A.set x .gone) τ := by
  unfold free at r
  split at r
  · next hb => exact drop_ok h hx hb r
  · next hb =>
    obtain ⟨rfl, rfl⟩ := skip_ok r
    exact ⟨rfl, h.weak (.inl hb) (fun q => nomatch q)⟩

/-- Two in a row, of which the first one always gets to its end. -/
theorem seq_ok {a b σ o τ} (r : Run (.seq a b) σ o τ) (P : State → Prop) (h : ∀ o' ρ, Run a σ o' ρ → o' = .done ∧ P ρ) :
    ∃ ρ, P ρ ∧ Run b ρ o τ := by
  cases r with
  | seq ra rb => exact ⟨_, (h _ _ ra).2, rb⟩
  | stop ra n => exact absurd (h _ _ ra).1 n

theorem conv_ok {l A σ x b k o τ} (h : Inv l A σ) (hx : x ∈ l) (e : conv x (A x) b = some k) (r : Run k σ o τ) :
    o = .done ∧ Inv l (A.set x b) τ := by
  cases ha : A x <;> cases b <;> simp [conv, ha] at e <;> subst e
  case held.gone => exact drop_ok h hx ha r
  all_goals
    obtain ⟨rfl, rfl⟩ := skip_ok r
    exact ⟨rfl, h.weak (by simp [ha]) (by simp [ha])⟩

theorem convs_ok {l B} : ∀ (m : List Nat) {A σ k o τ}, Inv l A σ → (∀ v ∈ m, v ∈ l) → m.Nodup → convs A B m = some k → Run k σ o τ →
    o = .done ∧ ∃ A', Inv l A' τ ∧ (∀ v ∈ m, A' v = B v) ∧ ∀ v, v ∉ m → A' v = A v := by
  intro m
  induction m with
  | nil =>
    intro A σ k o τ h _ _ e r
    simp [convs] at e; subst e
    obtain ⟨rfl, rfl⟩ := skip_ok r
    exact ⟨rfl, A, h, by simp, by simp⟩
  | cons x m ih =>
    intro A σ k o τ h sub nd e r
    simp only [convs, bind] at e
    obtain ⟨k1, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨k2, e2, e⟩ := Option.bind_eq_some_iff.1 e
    cases e
    have nx : x ∉ m := (List.nodup_cons.1 nd).1
    obtain ⟨ρ, hρ, rb⟩ := seq_ok r _ (fun _ _ q => conv_ok h (sub x (by simp)) e1 q)
    have e2' : convs (A.set x (B x)) B m = some k2 := by
      rw [← e2]
      clear ih e2 e1 r rb hρ h
      have : ∀ m : List Nat, x ∉ m → convs (A.set x (B x)) B m = convs A B m := by
        intro m; induction m with
        | nil => intro _; rfl
        | cons y m ih => intro n; simp at n; simp [convs, ih n.2, set_other A (B x) (Ne.symm n.1)]
      exact this m nx
    obtain ⟨ho, A', i', p, q⟩ := ih hρ (fun v hv => sub v (by simp [hv])) (List.nodup_cons.1 nd).2 e2' rb
    refine ⟨ho, A', i', ?_, ?_⟩
    · intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · rw [q _ nx, set_same]
      · exact p v hv
    · intro v hv; simp at hv; rw [q v hv.2, set_other _ _ hv.1]

theorem convs_all {l A B σ k o τ} (h : Inv l A σ) (nd : l.Nodup) (e : convs A B l = some k) (r : Run k σ o τ) :
    o = .done ∧ Inv l B τ := by
  obtain ⟨ho, A', i, p, _⟩ := convs_ok l h (fun _ q => q) nd e r
  exact ⟨ho, i.congr p⟩

/-- The order does not matter: where two ways meet, the oldest one is dropped first. -/
theorem convs_rev {l A B σ k o τ} (h : Inv l A σ) (nd : l.Nodup) (e : convs A B l.reverse = some k) (r : Run k σ o τ) :
    o = .done ∧ Inv l B τ := by
  obtain ⟨ho, A', i, p, _⟩ := convs_ok l.reverse h (fun _ q => List.mem_reverse.1 q) (List.pairwise_reverse.2 (List.Pairwise.imp (fun n => Ne.symm n) nd)) e r
  exact ⟨ho, i.congr fun v hv => p v (List.mem_reverse.2 hv)⟩

theorem ends_ok {l} : ∀ (m : List Nat) {A σ o τ}, Inv l A σ → (∀ v ∈ m, v ∈ l) → m.Nodup → Run (ends A m) σ o τ →
    o = .done ∧ ∃ A', Inv l A' τ ∧ (∀ v ∈ m, A' v = .gone) ∧ ∀ v, v ∉ m → A' v = A v := by
  intro m
  induction m with
  | nil =>
    intro A σ o τ h _ _ r
    obtain ⟨rfl, rfl⟩ := skip_ok r
    exact ⟨rfl, A, h, by simp, by simp⟩
  | cons x m ih =>
    intro A σ o τ h sub nd r
    have nx : x ∉ m := (List.nodup_cons.1 nd).1
    obtain ⟨ρ, hρ, rb⟩ := seq_ok r _ (fun _ _ q => free_ok h (sub x (by simp)) q)
    have e : ∀ m : List Nat, x ∉ m → ends (A.set x .gone) m = ends A m := by
      intro m; induction m with
      | nil => intro _; rfl
      | cons y m ih => intro n; simp at n; simp [ends, ih n.2, set_other A .gone (Ne.symm n.1)]
    rw [← e m nx] at rb
    obtain ⟨ho, A', i', p, q⟩ := ih hρ (fun v hv => sub v (by simp [hv])) (List.nodup_cons.1 nd).2 rb
    refine ⟨ho, A', i', ?_, ?_⟩
    · intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · rw [q _ nx, set_same]
      · exact p v hv
    · intro v hv; simp at hv; rw [q v hv.2, set_other _ _ hv.1]

/-- Variables that hold nothing can be left out. -/
theorem Inv.less {l m A σ} (h : Inv l A σ) (sub : ∀ v ∈ m, v ∈ l) (g : ∀ v ∈ l, v ∉ m → A v = .gone) : Inv m A σ where
  there v hv := h.there v (sub v hv)
  apart u hu v hv := h.apart u (sub u hu) v (sub v hv)
  old := h.old
  past := h.past
  owned i hi := by
    obtain ⟨v, hv, hb, hc⟩ := h.owned i hi
    refine ⟨v, ?_, hb, hc⟩
    by_cases q : v ∈ m
    · exact q
    · rw [g v hv q] at hb; cases hb

/-- A variable gets a new value; the one before it was dropped. -/
theorem make_ok {l} {A : Abs} {σ x o τ} (h : Inv l (A.set x .gone) σ) (hx : x ∈ l) (r : Run (.make x) σ o τ) :
    o = .done ∧ Inv l (A.set x .held) τ := by
  cases r
  have new : σ.alive σ.next = false := by
    cases q : σ.alive σ.next with
    | false => rfl
    | true => exact absurd (h.old _ q) (Nat.lt_irrefl _)
  have other : ∀ v b b', v ≠ x → A.set x b v = A.set x b' v := by intro v b b' n; rw [set_other _ _ n, set_other _ _ n]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv hb i hi
    by_cases n : v = x
    · subst n; simp [State.fresh] at hi; subst hi; simp [State.fresh]
    · simp [State.fresh, n] at hi ⊢
      exact .inr (h.there v hv (by rw [other v .gone .held n]; exact hb) i hi)
  · intro u hu v hv n hu' hv' i hi
    by_cases a : u = x
    · subst a; simp [State.fresh] at hi; subst hi
      have b : v ≠ u := Ne.symm n
      simp [State.fresh, b]
      intro q; exact absurd (h.past v _ q) (Nat.lt_irrefl _)
    · by_cases b : v = x
      · subst b; simp [State.fresh, a] at hi ⊢
        intro q; subst q; exact absurd (h.past u _ hi) (Nat.lt_irrefl _)
      · simp [State.fresh, a, b] at hi ⊢
        exact h.apart u hu v hv n (by rw [other u .gone .held a]; exact hu') (by rw [other v .gone .held b]; exact hv') i hi
  · intro i hi
    by_cases q : i = σ.next
    · simp [State.fresh, q]
    · simp [State.fresh, q] at hi ⊢; exact Nat.lt_succ_of_lt (h.old i hi)
  · intro v i hi
    by_cases n : v = x
    · subst n; simp [State.fresh] at hi ⊢; omega
    · simp [State.fresh, n] at hi ⊢; exact Nat.lt_succ_of_lt (h.past v i hi)
  · intro i hi
    by_cases q : i = σ.next
    · exact ⟨x, hx, set_same _ _ _, by simp [State.fresh, q]⟩
    · simp [State.fresh, q] at hi
      obtain ⟨v, hv, hb, hc⟩ := h.owned i hi
      have n : v ≠ x := by intro n; subst n; simp [set_same] at hb
      exact ⟨v, hv, by rw [other v .held .gone n]; exact hb, by simp [State.fresh, n]; exact hc⟩

theorem none_ok {l} {A : Abs} {σ x o τ} (h : Inv l (A.set x .gone) σ) (r : Run (.none x) σ o τ) :
    o = .done ∧ Inv l (A.set x .held) τ := by
  cases r
  have other : ∀ v b b', v ≠ x → A.set x b v = A.set x b' v := by intro v b b' n; rw [set_other _ _ n, set_other _ _ n]
  refine ⟨rfl, ?_, ?_, h.old, ?_, ?_⟩
  · intro v hv hb i hi
    by_cases n : v = x
    · simp [State.put, n] at hi
    · simp [State.put, n] at hi ⊢; exact h.there v hv (by rw [other v .gone .held n]; exact hb) i hi
  · intro u hu v hv n hu' hv' i hi
    by_cases a : u = x
    · simp [State.put, a] at hi
    by_cases b : v = x
    · simp [State.put, b]
    simp [State.put, a, b] at hi ⊢
    exact h.apart u hu v hv n (by rw [other u .gone .held a]; exact hu') (by rw [other v .gone .held b]; exact hv') i hi
  · intro v i hi
    by_cases n : v = x
    · simp [State.put, n] at hi
    · simp [State.put, n] at hi ⊢; exact h.past v i hi
  · intro i hi
    obtain ⟨v, hv, hb, hc⟩ := h.owned i hi
    have n : v ≠ x := by intro n; subst n; simp [set_same] at hb
    exact ⟨v, hv, by rw [other v .held .gone n]; exact hb, by simp [State.put, n]; exact hc⟩

/-- The bits go from y to x, and y is gone. -/
theorem copy_ok {l} {A : Abs} {σ x y o τ} (h : Inv l (A.set x .gone) σ) (hx : x ∈ l) (hy : y ∈ l) (ne : x ≠ y) (r : Run (.copy x y) σ o τ) :
    o = .done ∧ Inv l ((A.set x (A y)).set y .gone) τ := by
  cases r
  have ay : A.set x .gone y = A y := set_other _ _ (Ne.symm ne)
  have bx : (A.set x (A y)).set y .gone x = A y := by rw [set_other _ _ ne, set_same]
  have by' : (A.set x (A y)).set y .gone y = .gone := set_same _ _ _
  have oth : ∀ v, v ≠ x → v ≠ y → (A.set x (A y)).set y .gone v = A.set x .gone v := by
    intro v n n'; rw [set_other _ _ n', set_other _ _ n, set_other _ _ n]
  have cx : (σ.put x (σ.cell y)).cell x = σ.cell y := by simp [State.put]
  have co : ∀ v, v ≠ x → (σ.put x (σ.cell y)).cell v = σ.cell v := by intro v n; simp [State.put, n]
  -- Who has something now had it before, at `was`.
  let was : Nat → Nat := fun v => if v = x then y else v
  have wc : ∀ v, (σ.put x (σ.cell y)).cell v = σ.cell (was v) := by
    intro v; by_cases n : v = x
    · subst n; rw [cx]; simp [was]
    · rw [co v n]; simp [was, n]
  have wl : ∀ v ∈ l, was v ∈ l := by intro v hv; by_cases n : v = x <;> simp [was, n, hy, hv]
  have wb : ∀ v, v ≠ y → (A.set x (A y)).set y .gone v = A.set x .gone (was v) := by
    intro v n'; by_cases n : v = x
    · subst n; rw [bx]; simp [was, ay]
    · rw [oth v n n']; simp [was, n]
  have ny : ∀ v b, b ≠ .gone → (A.set x (A y)).set y .gone v = b → v ≠ y := by
    intro v b hb e n; subst n; rw [by'] at e; exact hb e.symm
  refine ⟨rfl, ?_, ?_, h.old, ?_, ?_⟩
  · intro v hv hb i hi
    have n := ny v _ (by decide) hb
    rw [wc] at hi; exact h.there _ (wl v hv) (by rw [← wb v n]; exact hb) i hi
  · intro u hu v hv n hu' hv' i hi
    have a := ny u _ (by decide) hu'; have b := ny v _ (by decide) hv'
    rw [wc] at hi ⊢
    refine h.apart _ (wl u hu) _ (wl v hv) ?_ (by rw [← wb u a]; exact hu') (by rw [← wb v b]; exact hv') i hi
    by_cases p : u = x <;> by_cases q : v = x <;> simp [was, p, q]
    · exact n (p.trans q.symm)
    · exact Ne.symm b
    · exact a
    · exact n
  · intro v i hi; rw [wc] at hi; exact h.past _ i hi
  · intro i hi
    obtain ⟨v, hv, hb, hc⟩ := h.owned i hi
    have nx : v ≠ x := by intro n; subst n; simp [set_same] at hb
    by_cases q : v = y
    · subst q; exact ⟨x, hx, by rw [bx, ← ay]; exact hb, by rw [cx]; exact hc⟩
    · exact ⟨v, hv, by rw [oth v nx q]; exact hb, by rw [co v nx]; exact hc⟩

theorem swap_ok {l A σ x y o τ} (h : Inv l A σ) (hx : x ∈ l) (hy : y ∈ l) (ne : x ≠ y) (r : Run (.swap x y) σ o τ) :
    o = .done ∧ Inv l ((A.set x (A y)).set y (A x)) τ := by
  cases r
  let was : Nat → Nat := fun v => if v = y then x else if v = x then y else v
  have wc : ∀ v, ((σ.put x (σ.cell y)).put y (σ.cell x)).cell v = σ.cell (was v) := by
    intro v; by_cases n : v = y
    · simp [State.put, was, n]
    · by_cases m : v = x
      · subst m; simp [State.put, was, n]
      · simp [State.put, was, n, m]
  have wb : ∀ v, (A.set x (A y)).set y (A x) v = A (was v) := by
    intro v; by_cases n : v = y
    · simp [Abs.set, was, n]
    · by_cases m : v = x
      · subst m; simp [Abs.set, was, n]
      · simp [Abs.set, was, n, m]
  have wl : ∀ v ∈ l, was v ∈ l := by
    intro v hv; by_cases n : v = y
    · simp [was, n, hx]
    · by_cases m : v = x
      · subst m; simp [was, n, hy]
      · simp [was, n, m, hv]
  have ww : ∀ v, was (was v) = v := by
    intro v; by_cases n : v = y
    · subst n; simp [was, ne]
    · by_cases m : v = x
      · subst m; simp [was, n]
      · simp [was, n, m]
  refine ⟨rfl, ?_, ?_, h.old, ?_, ?_⟩
  · intro v hv hb i hi; rw [wc] at hi; rw [wb] at hb; exact h.there _ (wl v hv) hb i hi
  · intro u hu v hv n hu' hv' i hi; rw [wb] at hu' hv'; rw [wc] at hi ⊢
    exact h.apart _ (wl u hu) _ (wl v hv) (fun q => n (by rw [← ww u, q, ww])) hu' hv' i hi
  · intro v i hi; rw [wc] at hi; exact h.past _ i hi
  · intro i hi
    obtain ⟨v, hv, hb, hc⟩ := h.owned i hi
    exact ⟨was v, wl v hv, by rw [wb, ww]; exact hb, by rw [wc, ww]; exact hc⟩

theorem look_ok {l A σ x o τ} (h : Inv l A σ) (hx : x ∈ l) (hb : A x ≠ .gone) (r : Run (.look x) σ o τ) :
    o = .done ∧ Inv l A τ := by
  cases r with
  | look _ => exact ⟨rfl, h⟩
  | look_bad e a =>
    cases q : A x with
    | gone => exact absurd q hb
    | held => rw [h.there x hx q _ e] at a; cases a

/-- What holds after each way out. -/
def Good (c : Ctx) (r : Option Abs) (o : Out) (τ : State) : Prop :=
  match o with
  | .done => ∃ B, r = some B ∧ Inv c.live B τ
  | .brk => ∃ I E, c.turn = some (I, E) ∧ Inv c.outer E τ
  | .cont => ∃ I E, c.turn = some (I, E) ∧ Inv c.outer I τ
  | .ret => ∀ i, τ.alive i = false
  | .bad => False

theorem Good.other {c r r' o τ} (h : Good c r o τ) (n : o ≠ .done) : Good c r' o τ := by
  cases o <;> first | exact absurd rfl n | exact h

theorem inner_ok {c : Ctx} {A σ o τ} (nd : c.live.Nodup) (h : Inv c.live A σ) (r : Run (ends A c.inner) σ o τ) :
    o = .done ∧ Inv c.outer A τ := by
  obtain ⟨ho, A', i, p, q⟩ := ends_ok c.inner h (fun v hv => List.mem_append_left _ hv) (List.nodup_append.1 nd).1 r
  refine ⟨ho, (i.less (fun v hv => List.mem_append_right _ hv) ?_).congr ?_⟩
  · intro v hv n; rcases List.mem_append.1 hv with m | m
    · exact p v m
    · exact absurd m n
  · intro v hv; exact q v (fun m => (List.nodup_append.1 nd).2.2 v m v hv rfl)

theorem join_right (a b : Bits) : join a b = join b a := by cases a <;> cases b <;> rfl

theorem plan_ok : ∀ (s : Stmt) {c : Ctx} {A : Abs} {k r σ o τ}, c.live.Nodup → plan s c A = some (k, r) → Inv c.live A σ → Run k σ o τ → Good c r o τ := by
  intro s
  induction s with
  | skip =>
    intro c A k r σ o τ nd e h u
    simp [plan] at e; obtain ⟨rfl, rfl⟩ := e
    obtain ⟨rfl, rfl⟩ := skip_ok u; exact ⟨_, rfl, h⟩
  | seq a b iha ihb =>
    intro c A k r σ o τ nd e h u
    simp only [plan, bind] at e
    obtain ⟨⟨k1, r1⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
    cases r1 with
    | none =>
      simp at e; obtain ⟨rfl, rfl⟩ := e
      exact iha nd e1 h u
    | some B =>
      obtain ⟨⟨k2, r2⟩, e2, e⟩ := Option.bind_eq_some_iff.1 e
      simp at e; obtain ⟨rfl, rfl⟩ := e
      cases u with
      | seq ua ub =>
        obtain ⟨B', eB, i⟩ := iha nd e1 h ua
        cases eB; exact ihb nd e2 i ub
      | stop ua n => exact (iha nd e1 h ua).other n
  | choice a b iha ihb =>
    intro c A k r σ o τ nd e h u
    simp only [plan, bind] at e
    obtain ⟨⟨k1, r1⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨⟨k2, r2⟩, e2, e⟩ := Option.bind_eq_some_iff.1 e
    cases r1 with
    | none =>
      simp at e; obtain ⟨rfl, rfl⟩ := e
      cases u with
      | left u =>
        have g := iha nd e1 h u
        cases o with
        | done => obtain ⟨B, q, _⟩ := g; cases q
        | _ => exact g.other (by decide)
      | right u => exact ihb nd e2 h u
    | some B =>
      cases r2 with
      | none =>
        simp at e; obtain ⟨rfl, rfl⟩ := e
        cases u with
        | left u => exact iha nd e1 h u
        | right u =>
          have g := ihb nd e2 h u
          cases o with
          | done => obtain ⟨B, q, _⟩ := g; cases q
          | _ => exact g.other (by decide)
      | some B' =>
        obtain ⟨j1, f1, e⟩ := Option.bind_eq_some_iff.1 e
        obtain ⟨j2, f2, e⟩ := Option.bind_eq_some_iff.1 e
        simp at e; obtain ⟨rfl, rfl⟩ := e
        have fin : ∀ {k j C}, (∀ {o τ}, Run k σ o τ → Good c (some C) o τ) → convs C (fun v => join (B v) (B' v)) c.live.reverse = some j → Run (.seq k j) σ o τ → Good c (some fun v => join (B v) (B' v)) o τ := by
          intro k j C ih f u
          cases u with
          | seq ua ub =>
            obtain ⟨C', q, i⟩ := ih ua; cases q
            obtain ⟨rfl, i'⟩ := convs_rev i nd f ub
            exact ⟨_, rfl, i'⟩
          | stop ua n => exact (ih ua).other n
        cases u with
        | left u => exact fin (fun u => iha nd e1 h u) f1 u
        | right u => exact fin (fun u => ihb nd e2 h u) f2 u
  | block x s ih =>
    intro c A k r σ o τ nd e h u
    simp only [plan] at e
    split at e; · cases e
    next nx =>
    simp only [bind] at e
    obtain ⟨⟨k1, r1⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
    have nd' : ({ c with inner := x :: c.inner } : Ctx).live.Nodup := List.nodup_cons.2 ⟨nx, nd⟩
    have nxv : ∀ v ∈ c.live, v ≠ x := fun v hv q => nx (q ▸ hv)
    have mem : ∀ {v}, v ∈ ({ c with inner := x :: c.inner } : Ctx).live → A.set x .gone v ≠ .gone → v ∈ c.live ∧ A.set x .gone v = A v := by
      intro v hv b
      rcases List.mem_cons.1 hv with q | q
      · subst q; exact absurd (set_same _ _ _) b
      · exact ⟨q, set_other _ _ (nxv v q)⟩
    -- x may have any bits, but nothing is known to be there.
    have start : Inv ({ c with inner := x :: c.inner } : Ctx).live (A.set x .gone) σ := by
      refine ⟨?_, ?_, h.old, h.past, ?_⟩
      · intro v hv hb; obtain ⟨m, q⟩ := mem hv (by rw [hb]; decide); exact h.there v m (by rw [← q]; exact hb)
      · intro u hu v hv n hu' hv'
        obtain ⟨m, q⟩ := mem hu (by rw [hu']; decide); obtain ⟨m', q'⟩ := mem hv (by rw [hv']; decide)
        exact h.apart u m v m' n (by rw [← q]; exact hu') (by rw [← q']; exact hv')
      · intro i hi
        obtain ⟨v, hv, hb, hc⟩ := h.owned i hi
        exact ⟨v, List.mem_cons_of_mem _ hv, by rw [set_other _ _ (nxv v hv)]; exact hb, hc⟩
    cases r1 with
    | none =>
      simp at e; obtain ⟨rfl, rfl⟩ := e
      have g := ih nd' e1 start u
      cases o with
      | done => obtain ⟨B, q, _⟩ := g; cases q
      | _ => exact g
    | some B =>
      simp at e; obtain ⟨rfl, rfl⟩ := e
      cases u with
      | seq ua ub =>
        obtain ⟨B', q, i⟩ := ih nd' e1 start ua; cases q
        obtain ⟨rfl, i⟩ := free_ok i (List.mem_cons_self ..) ub
        refine ⟨_, rfl, i.less (fun v hv => List.mem_cons_of_mem _ hv) ?_⟩
        intro v hv n
        rcases List.mem_cons.1 hv with q | q
        · subst q; exact set_same _ _ _
        · exact absurd q n
      | stop ua n =>
        have g := ih nd' e1 start ua
        cases o with
        | done => exact absurd rfl n
        | _ => exact g
  | loop I E s ih =>
    intro c A k r σ o τ nd e h u
    simp only [plan, bind] at e
    obtain ⟨j, f, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨⟨k1, r1⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
    -- What one turn does, with what is dropped at its end.
    have all : ∀ {b o τ}, (∀ {σ o τ}, Inv c.live I σ → Run b σ o τ →
        match o with | .done | .cont => Inv c.live I τ | .brk => Inv c.live E τ | .ret => ∀ i, τ.alive i = false | .bad => False) →
        Run (.seq j (.loop b)) σ o τ → Good c (some E) o τ := by
      intro b o τ turn u₀
      obtain ⟨ρ, i, u⟩ := seq_ok u₀ _ (fun _ _ q => convs_all h nd f q)
      clear f h u₀
      generalize hq : Code.loop b = q at u
      induction u with
      | turn ua ho _ _ ihl =>
        cases hq
        refine ihl ?_ rfl
        have t := turn i ua
        rcases ho with rfl | rfl <;> exact t
      | left_by_brk ua => cases hq; exact ⟨E, rfl, turn i ua⟩
      | left_by_ret ua => cases hq; exact turn i ua
      | broken ua => cases hq; exact turn i ua
      | _ => cases hq
    have body : ∀ {σ o τ}, Inv c.live I σ → Run k1 σ o τ → Good { inner := [], outer := c.live, turn := some (I, E) } r1 o τ :=
      fun i u => ih (c := { inner := [], outer := c.live, turn := some (I, E) }) nd e1 i u
    cases r1 with
    | none =>
      simp at e; obtain ⟨rfl, rfl⟩ := e
      refine all ?_ u
      intro σ o τ i u
      have g := body i u
      cases o with
      | done => obtain ⟨B, q, _⟩ := g; cases q
      | brk => obtain ⟨I', E', q, i⟩ := g; cases q; exact i
      | cont => obtain ⟨I', E', q, i⟩ := g; cases q; exact i
      | ret => exact g
      | bad => exact g
    | some B =>
      obtain ⟨m, f', e⟩ := Option.bind_eq_some_iff.1 e
      simp at e; obtain ⟨rfl, rfl⟩ := e
      refine all ?_ u
      intro σ o τ i u
      cases u with
      | seq ua ub =>
        obtain ⟨B', q, i⟩ := body i ua; cases q
        obtain ⟨rfl, i⟩ := convs_all i nd f' ub
        exact i
      | stop ua n =>
        have g := body i ua
        cases o with
        | done => exact absurd rfl n
        | brk => obtain ⟨I', E', q, i⟩ := g; cases q; exact i
        | cont => obtain ⟨I', E', q, i⟩ := g; cases q; exact i
        | ret => exact g
        | bad => exact g
  | brk =>
    intro c A k r σ o τ nd e h u
    simp only [plan, bind] at e
    obtain ⟨⟨I, E⟩, et, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨j, f, e⟩ := Option.bind_eq_some_iff.1 e
    cases e
    obtain ⟨ρ, i, u⟩ := seq_ok u _ (fun _ _ q => inner_ok nd h q)
    obtain ⟨ρ', i', u⟩ := seq_ok u _ (fun _ _ q => convs_all i (List.nodup_append.1 nd).2.1 f q)
    cases u; exact ⟨I, E, et, i'⟩
  | cont =>
    intro c A k r σ o τ nd e h u
    simp only [plan, bind] at e
    obtain ⟨⟨I, E⟩, et, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨j, f, e⟩ := Option.bind_eq_some_iff.1 e
    cases e
    obtain ⟨ρ, i, u⟩ := seq_ok u _ (fun _ _ q => inner_ok nd h q)
    obtain ⟨ρ', i', u⟩ := seq_ok u _ (fun _ _ q => convs_all i (List.nodup_append.1 nd).2.1 f q)
    cases u; exact ⟨I, E, et, i'⟩
  | ret =>
    intro c A k r σ o τ nd e h u
    simp [plan] at e; obtain ⟨rfl, rfl⟩ := e
    obtain ⟨ρ, ⟨A', i, p, _⟩, u⟩ := seq_ok u _ (fun _ _ q => ends_ok c.live h (fun _ q => q) nd q)
    cases u
    intro i'
    cases q : τ.alive i' with
    | false => rfl
    | true => obtain ⟨v, hv, hb, _⟩ := i.owned i' q; rw [p v hv] at hb; cases hb
  | new x =>
    intro c A k r σ o τ nd e h u
    simp only [plan] at e; split at e
    · next hx =>
      cases e
      obtain ⟨ρ, i, u⟩ := seq_ok u _ (fun _ _ q => free_ok h hx q)
      obtain ⟨rfl, i⟩ := make_ok i hx u
      exact ⟨_, rfl, i⟩
    · cases e
  | clear x =>
    intro c A k r σ o τ nd e h u
    simp only [plan] at e; split at e
    · next hx =>
      cases e
      obtain ⟨ρ, i, u⟩ := seq_ok u _ (fun _ _ q => free_ok h hx q)
      obtain ⟨rfl, i⟩ := none_ok i u
      exact ⟨_, rfl, i⟩
    · cases e
  | move x y =>
    intro c A k r σ o τ nd e h u
    simp only [plan] at e; split at e
    · next hx =>
      cases e
      obtain ⟨ρ, i, u⟩ := seq_ok u _ (fun _ _ q => free_ok h hx.1 q)
      obtain ⟨rfl, i⟩ := copy_ok i hx.1 hx.2.1 hx.2.2.1 u
      exact ⟨_, rfl, i⟩
    · cases e
  | eat x =>
    intro c A k r σ o τ nd e h u
    simp only [plan] at e; split at e
    · next hx =>
      cases e
      obtain ⟨rfl, i⟩ := free_ok h hx.1 u
      exact ⟨_, rfl, i⟩
    · cases e
  | look x =>
    intro c A k r σ o τ nd e h u
    simp only [plan] at e; split at e
    · next hx =>
      cases e
      obtain ⟨rfl, i⟩ := look_ok h hx.1 hx.2 u
      exact ⟨_, rfl, i⟩
    · cases e
  | fill x =>
    intro c A k r σ o τ nd e h u
    simp only [plan] at e; split at e
    · next hx =>
      cases e
      obtain ⟨ρ, i, u⟩ := seq_ok u _ (fun _ _ q => free_ok h hx.1 q)
      obtain ⟨rfl, i⟩ := make_ok i hx.1 u
      exact ⟨_, rfl, i⟩
    · cases e
  | swap x y =>
    intro c A k r σ o τ nd e h u
    simp only [plan] at e; split at e
    · next hx =>
      cases e
      obtain ⟨rfl, i⟩ := swap_ok h hx.1 hx.2.1 hx.2.2.1 u
      exact ⟨_, rfl, i⟩
    · cases e
  | lent x s ih =>
    intro c A k r σ o τ nd e h u
    simp only [plan] at e; split at e
    · next hx =>
      simp only [bind] at e
      obtain ⟨⟨k1, r1⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
      cases r1 with
      | none => simp at e; obtain ⟨rfl, rfl⟩ := e; exact ih nd e1 h u
      | some B =>
        simp only at e
        split at e
        · next hb =>
          cases e
          cases u with
          | seq ua ub =>
            obtain ⟨B', q, i⟩ := ih nd e1 h ua; cases q
            obtain ⟨rfl, i⟩ := look_ok i hx.1 hb ub
            exact ⟨_, rfl, i⟩
          | stop ua n => exact (ih nd e1 h ua).other n
        · cases e
    · cases e

/-- Before the function starts: what it took by value is there, each only once, and nothing else. -/
def Starts (ps : List Nat) (σ : State) : Prop :=
  (∀ v ∈ ps, ∀ i, σ.cell v = some i → σ.alive i = true) ∧
  (∀ u ∈ ps, ∀ v ∈ ps, u ≠ v → ∀ i, σ.cell u = some i → σ.cell v ≠ some i) ∧
  (∀ i, σ.alive i = true → i < σ.next ∧ ∃ v ∈ ps, σ.cell v = some i) ∧ ∀ v i, σ.cell v = some i → i < σ.next

/-- No value is dropped twice or looked at after its end, on any way and for as many turns as there
are, and when the function is left, all of them have been dropped. -/
theorem own_safe {ps s k σ o τ} (e : check ps s = some k) (h : Starts ps σ) (u : Run k σ o τ) :
    o = .ret ∧ ∀ i, τ.alive i = false := by
  unfold check at e
  split at e
  · next nd =>
    obtain ⟨⟨k', r⟩, e₁, rfl⟩ := Option.map_eq_some_iff.1 e
    have lv : ({ inner := ps, outer := [], turn := none } : Ctx).live = ps := List.append_nil ps
    have i : Inv ({ inner := ps, outer := [], turn := none } : Ctx).live (fun _ => .held) σ := by
      rw [lv]
      exact ⟨fun v hv _ => h.1 v hv, fun a ha b hb n _ _ => h.2.1 a ha b hb n, fun i hi => (h.2.2.1 i hi).1, h.2.2.2,
        fun i hi => let ⟨v, hv, c⟩ := (h.2.2.1 i hi).2; ⟨v, hv, rfl, c⟩⟩
    have g := plan_ok _ (by rw [lv]; exact nd) e₁ i u
    -- Behind the last statement comes a return, so nothing gets to the end.
    have last : r = none := by
      simp only [plan, bind] at e₁
      obtain ⟨⟨k1, r1⟩, _, e₂⟩ := Option.bind_eq_some_iff.1 e₁
      cases r1 with
      | none => cases e₂; rfl
      | some B => cases e₂; rfl
    cases o with
    | done => obtain ⟨B, q, _⟩ := g; rw [last] at q; cases q
    | brk => obtain ⟨_, _, q, _⟩ := g; cases q
    | cont => obtain ⟨_, _, q, _⟩ := g; cases q
    | ret => exact ⟨rfl, g⟩
    | bad => exact g.elim
  · cases e
#print axioms own_safe
end Ku.Own
