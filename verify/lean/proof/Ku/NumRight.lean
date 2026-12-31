import Ku.Num
/-! # What is known of numbers is true: proven

`ν` gives each number of the function that is known by name. `Holds s ν`: all that `s` says is so. `Ev ν e n`: `e` may come out
as `n`. What the judge works out from `s` is then true of whatever comes out. -/
namespace Ku.Num
open Ku.Base (NumE Place)
def Holds (s : State) (ν : Key → Int) : Prop :=
  (∀ p ∈ s.span, p.2.1 ≤ ν p.1 ∧ ν p.1 ≤ p.2.2) ∧ ∀ g ∈ s.gap, ν g.1.1 + g.2 ≤ ν g.1.2
theorem lookup_mem [BEq κ] [LawfulBEq κ] {l : List (κ × α)} (h : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    obtain ⟨a, b⟩ := a
    simp only [List.lookup] at h
    split at h
    · rename_i e; simp at h e; simp [h, e]
    · exact List.mem_cons_of_mem _ (ih h)
theorem mem_put [BEq κ] {l : List (κ × α)} (h : x ∈ put l k v) : x = (k, v) ∨ x ∈ l := by
  simp only [put, List.mem_cons, List.mem_filter] at h
  rcases h with h | h <;> simp [h]
theorem max?_mem {l : List Int} (h : l.max? = some m) : m ∈ l := List.max?_mem h
theorem apart_right (h : Holds s ν) (ha : s.apart a b = some d) : ν a + d ≤ ν b := by
  unfold State.apart at ha
  split at ha
  · rename_i e; simp at e ha; subst e; omega
  · have := max?_mem ha
    simp only [List.mem_append, Option.mem_toList, List.mem_filterMap] at this
    rcases this with h1 | ⟨⟨k, d1⟩, hk, h1⟩
    · exact h.2 _ (lookup_mem h1)
    · dsimp only at h1
      split at h1
      · rename_i c
        simp only [Option.map_eq_some_iff] at h1
        obtain ⟨d2, h2, rfl⟩ := h1
        have e1 := h.2 _ hk
        have e2 := h.2 _ (lookup_mem h2)
        simp at c e1 e2
        rw [← c.1]; omega
      · simp at h1
theorem follows_right (h : Holds s ν) (ha : s.follows a b = some d) : ν a + d ≤ ν b := by
  unfold State.follows at ha
  have := max?_mem ha
  simp only [List.mem_append, Option.mem_toList] at this
  rcases this with h1 | h1
  · exact apart_right h h1
  · split at h1
    · rename_i x y hx hy
      have e1 := h.1 _ (lookup_mem hx)
      have e2 := h.1 _ (lookup_mem hy)
      simp at h1 e1 e2; omega
    · simp at h1
theorem part_right (h : Holds s ν) (hd : ν a + d ≤ ν b) : Holds (s.part a b d) ν := by
  unfold State.part
  split
  · exact h
  · split
    · split
      · refine ⟨h.1, fun g hg => ?_⟩
        rcases mem_put hg with rfl | hg
        · exact hd
        · exact h.2 g hg
      · exact h
    · refine ⟨h.1, fun g hg => ?_⟩
      rcases List.mem_cons.1 hg with rfl | hg
      · exact hd
      · exact h.2 g hg
theorem spanOf_right (h : Holds s ν) (hr : s.spanOf k = some r) : r.1 ≤ ν k ∧ ν k ≤ r.2 := by
  unfold State.spanOf at hr
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hr
  obtain ⟨r0, h0, rfl⟩ := hr
  have key : ∀ (l : List ((Key × Key) × Int)) (r : Span), (∀ g ∈ l, ν g.1.1 + g.2 ≤ ν g.1.2) → r.1 ≤ ν k ∧ ν k ≤ r.2 →
      let q := l.foldl (fun r ((a, b), d) =>
        let r := if a == k then (match s.span.lookup b with | some y => (r.1, min r.2 (y.2 - d)) | none => r) else r
        if b == k then (match s.span.lookup a with | some x => (max r.1 (x.1 + d), r.2) | none => r) else r) r
      q.1 ≤ ν k ∧ ν k ≤ q.2 := by
    intro l
    induction l with
    | nil => intro r _ h; exact h
    | cons g l ih =>
      intro r hl hr
      simp only [List.foldl_cons]
      refine ih _ (fun g hg => hl g (List.mem_cons_of_mem _ hg)) ?_
      have hg := hl g (List.mem_cons_self ..)
      obtain ⟨⟨a, b⟩, d⟩ := g
      dsimp only at hg ⊢
      have s1 : (if a == k then (match s.span.lookup b with | some y => (r.1, min r.2 (y.2 - d)) | none => r) else r).1 ≤ ν k ∧
          ν k ≤ (if a == k then (match s.span.lookup b with | some y => (r.1, min r.2 (y.2 - d)) | none => r) else r).2 := by
        split
        · rename_i e; simp at e; subst e
          split
          · rename_i y hy; have := h.1 _ (lookup_mem hy); dsimp only at this ⊢; omega
          · exact hr
        · exact hr
      split
      · rename_i e; simp at e; subst e
        split
        · rename_i x hx; have := h.1 _ (lookup_mem hx); dsimp only at this ⊢; omega
        · exact s1
      · exact s1
  exact key _ _ h.2 (h.1 _ (lookup_mem h0))
/-- Another value for one of them. -/
def upd (ν : Key → Int) (k : Key) (n : Int) : Key → Int := fun j => if j = k then n else ν j
theorem fold_inv {P : β → Prop} {f : β → α → β} {l : List α} {b : β} (hb : P b) (hs : ∀ b, ∀ a ∈ l, P b → P (f b a)) : P (l.foldl f b) := by
  induction l generalizing b with
  | nil => exact hb
  | cons a l ih => exact ih (hs b a (List.mem_cons_self ..) hb) fun b a ha => hs b a (List.mem_cons_of_mem _ ha)
/-- Nothing is said of `k`. -/
def Free (s : State) (k : Key) : Prop := (∀ p ∈ s.span, p.1 ≠ k) ∧ ∀ g ∈ s.gap, g.1.1 ≠ k ∧ g.1.2 ≠ k
theorem free_upd (h : Holds s ν) (hf : Free s k) : Holds s (upd ν k n) := by
  refine ⟨fun p hp => ?_, fun g hg => ?_⟩
  · simp only [upd, ite_eq_right (hf.1 p hp)]; exact h.1 p hp
  · simp only [upd, ite_eq_right (hf.2 g hg).1, ite_eq_right (hf.2 g hg).2]; exact h.2 g hg
theorem part_gap (h : g ∈ (State.part s a b d).gap) : g = ((a, b), d) ∨ g ∈ s.gap := by
  unfold State.part at h
  split at h
  · exact .inr h
  · split at h
    · split at h
      · exact mem_put h
      · exact .inr h
    · exact List.mem_cons.1 h
theorem forget_right (h : Holds s ν) : Holds (s.forget k) ν ∧ Free (s.forget k) k := by
  unfold State.forget
  dsimp only
  have hspan : ∀ p ∈ (s.gap.foldl (fun sp ((a, b), d) => match s.span.lookup k with
    | none => sp
    | some x =>
      let sp := if a == k then (match sp.lookup b with | some y => put sp b (max y.1 (x.1 + d), y.2) | none => sp) else sp
      if b == k then (match sp.lookup a with | some y => put sp a (y.1, min y.2 (x.2 - d)) | none => sp) else sp) s.span), p.2.1 ≤ ν p.1 ∧ ν p.1 ≤ p.2.2 := by
    refine fold_inv (P := fun sp : List (Key × Span) => ∀ p ∈ sp, p.2.1 ≤ ν p.1 ∧ ν p.1 ≤ p.2.2) h.1 ?_
    intro sp g hg hsp
    obtain ⟨⟨a, b⟩, d⟩ := g
    have hg := h.2 _ hg
    dsimp only at hg ⊢
    split
    · exact hsp
    · rename_i x hx
      have hx := h.1 _ (lookup_mem hx)
      dsimp only at hx
      have s1 : ∀ p ∈ (if a == k then (match sp.lookup b with | some y => put sp b (max y.1 (x.1 + d), y.2) | none => sp) else sp), p.2.1 ≤ ν p.1 ∧ ν p.1 ≤ p.2.2 := by
        split
        · rename_i e; simp at e; subst e
          split
          · rename_i y hy; have hy := hsp _ (lookup_mem hy)
            intro p hp
            rcases mem_put hp with rfl | hp
            · dsimp only at hy ⊢; omega
            · exact hsp p hp
          · exact hsp
        · exact hsp
      split
      · rename_i e; simp at e; subst e
        split
        · rename_i y hy; have hy := s1 _ (lookup_mem hy)
          intro p hp
          rcases mem_put hp with rfl | hp
          · dsimp only at hy ⊢; omega
          · exact s1 p hp
        · exact s1
      · exact s1
  have hgap : ∀ g ∈ (s.gap.foldl (fun (t : State) ((a, x), d) => if x == k && a != k then s.gap.foldl (fun (s : State) ((y, b), e) => if y == k && b != k then s.part a b (d + e) else s) t else t)
      { s with gap := s.gap.filter fun ((a, b), _) => a != k && b != k }).gap, (ν g.1.1 + g.2 ≤ ν g.1.2) ∧ g.1.1 ≠ k ∧ g.1.2 ≠ k := by
    refine fold_inv (P := fun t : State => ∀ g ∈ t.gap, (ν g.1.1 + g.2 ≤ ν g.1.2) ∧ g.1.1 ≠ k ∧ g.1.2 ≠ k) ?_ ?_
    · intro g hg
      simp only [List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hg
      exact ⟨h.2 _ hg.1, hg.2⟩
    · intro t g hg ht
      obtain ⟨⟨a, x⟩, d⟩ := g
      have h1 := h.2 _ hg
      dsimp only at h1 ⊢
      split
      · rename_i e; simp at e; obtain ⟨rfl, ha⟩ := e
        refine fold_inv (P := fun t : State => ∀ g ∈ t.gap, (ν g.1.1 + g.2 ≤ ν g.1.2) ∧ g.1.1 ≠ x ∧ g.1.2 ≠ x) ht ?_
        intro t g hg ht
        obtain ⟨⟨y, b⟩, e⟩ := g
        have h2 := h.2 _ hg
        dsimp only at h2 ⊢
        split
        · rename_i c; simp at c; obtain ⟨rfl, hb⟩ := c
          intro g hg
          rcases part_gap hg with rfl | hg
          · exact ⟨by dsimp only; omega, ha, hb⟩
          · exact ht g hg
        · exact ht
      · exact ht
  refine ⟨⟨fun p hp => hspan p (List.mem_filter.1 hp).1, fun g hg => (hgap g hg).1⟩, fun p hp => ?_, fun g hg => (hgap g hg).2⟩
  have := (List.mem_filter.1 hp).2; simpa using this
theorem forget_upd (h : Holds s ν) : Holds (s.forget k) (upd ν k n) := free_upd (forget_right h).1 (forget_right h).2
theorem join_left (h : Holds a ν) : Holds (a.join b) ν := by
  unfold State.join
  refine ⟨fun p hp => ?_, fun g hg => ?_⟩
  · simp only [List.mem_filterMap, Option.map_eq_some_iff] at hp
    obtain ⟨⟨k, x⟩, hx, y, hy, rfl⟩ := hp
    have := h.1 _ hx; dsimp only at this ⊢; omega
  · simp only [List.mem_filterMap] at hg
    obtain ⟨k, _, hk⟩ := hg
    split at hk
    · rename_i x y hx hy
      have := follows_right h hx
      simp only [Option.ite_none_left_eq_some, Option.some.injEq] at hk
      obtain ⟨_, rfl⟩ := hk; dsimp only; omega
    · simp at hk
theorem join_right (h : Holds b ν) : Holds (State.join a b) ν := by
  unfold State.join
  refine ⟨fun p hp => ?_, fun g hg => ?_⟩
  · simp only [List.mem_filterMap, Option.map_eq_some_iff] at hp
    obtain ⟨⟨k, x⟩, hx, y, hy, rfl⟩ := hp
    have := h.1 _ (lookup_mem hy); dsimp only at this ⊢; omega
  · simp only [List.mem_filterMap] at hg
    obtain ⟨k, _, hk⟩ := hg
    split at hk
    · rename_i x y hx hy
      have := follows_right h hy
      simp only [Option.ite_none_left_eq_some, Option.some.injEq] at hk
      obtain ⟨_, rfl⟩ := hk; dsimp only; omega
    · simp at hk
/-- What is known behind is known before too: so what was worked out for a place holds each time that somebody comes there. -/
theorem has_right (h : State.has a b = true) (hb : Holds b ν) : Holds a ν := by
  simp only [State.has, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun p hp => ?_, fun g hg => ?_⟩
  · have := h.1 p hp
    split at this
    · rename_i y hy
      have := hb.1 _ (lookup_mem hy)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at *; omega
    · simp at this
  · have := h.2 g hg
    split at this
    · rename_i e he
      have := follows_right hb he
      simp only [decide_eq_true_eq] at *; omega
    · simp at this
/-! ## What comes out -/
/-- What an operation may give. -/
def Op (op : Nat) (a b n : Int) : Prop := match op with
  | 0 => n = a + b | 1 => n = a - b | 2 => n = a * b
  | 3 => b ≠ 0 → n = a.tdiv b | 4 => n = if b = 0 then a else a.tmod b
  | 5 => n = if a = b then 1 else 0 | 6 => n = if a < b then 1 else 0 | 7 => n = if a ≤ b then 1 else 0
  | 10 => (0 ≤ a → 0 ≤ n ∧ n ≤ a) ∧ (0 ≤ b → 0 ≤ n ∧ n ≤ b)
  | 11 => 0 ≤ a → 0 ≤ b → n = a / 2 ^ b.toNat
  | 12 => 0 ≤ a → 0 ≤ b → b ≤ 16 → n = a * 2 ^ b.toNat
  | _ => True
/-- As `NumE.eval` does it, with the names for numbers in place of memory. -/
def Ev (ν : Key → Int) : NumE → Int → Prop
  | .any, _ => True
  | .lit m, n => n = m
  | .at_ ⟨.var x, []⟩, n => n = ν (.var x)
  | .len ⟨.var x, []⟩, n => n = ν (.len x)
  | .at_ _, _ | .len _, _ => True
  | .cut lo hi a, n => ∃ x, Ev ν a x ∧ n = lo + (x - lo) % (hi - lo + 1)
  | .bin op a b, n => ∃ x, Ev ν a x ∧
    if op = 8 then x = 0 ∧ n = 0 ∨ x ≠ 0 ∧ ∃ y, Ev ν b y ∧ n = if y = 0 then 0 else 1
    else if op = 9 then x ≠ 0 ∧ n = 1 ∨ x = 0 ∧ ∃ y, Ev ν b y ∧ n = if y = 0 then 0 else 1
    else if op = 13 then x ≠ 0 ∧ Ev ν b n
    else ∃ y, Ev ν b y ∧ Op op x y n
theorem cut_same (h : within r (lo, hi) = true) (h1 : r.1 ≤ x) (h2 : x ≤ r.2) : lo + (x - lo) % (hi - lo + 1) = x := by
  simp only [within, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [Int.emod_eq_of_lt] <;> omega
/-- Each `cut` is to a type that has a number in it. -/
def fine : NumE → Bool
  | .cut lo hi a => lo ≤ hi && fine a
  | .bin _ a b => fine a && fine b
  | _ => true
theorem two_pow_le {a b : Nat} (h : a ≤ b) : (2 : Int) ^ a ≤ 2 ^ b := by
  have := Nat.pow_le_pow_right (n := 2) (by decide) h
  exact_mod_cast this
theorem div_low {a b x y : Int} (h0 : 0 ≤ a) (h1 : a ≤ x) (h2 : 0 < y) (h3 : y ≤ b) : a / b ≤ x / y :=
  Int.le_trans (Int.ediv_le_ediv (by omega) h1) (by
    apply Int.le_ediv_of_mul_le h2
    have h4 : 0 ≤ x / b := Int.ediv_nonneg (by omega) (by omega)
    calc x / b * y ≤ x / b * b := Int.mul_le_mul_of_nonneg_left h3 h4
      _ ≤ x := Int.ediv_mul_le x (by omega))
theorem map_shift {o : Option (Key × Int)} {f : Key × Int → Key × Int} (hf : ∀ k d, f (k, d) = (k, d + m)) (h : o.map f = some (k, c)) : o = some (k, c - m) := by
  cases o with
  | none => simp at h
  | some p =>
    obtain ⟨j, d⟩ := p
    simp only [Option.map_some, hf, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq, true_and]; omega
theorem term_bin (h : term s (.bin op a b) = some (k, c)) :
    (op = 0 ∧ ∃ m, b = .lit m ∧ term s a = some (k, c - m)) ∨ (op = 1 ∧ ∃ m, b = .lit m ∧ term s a = some (k, c - -m)) ∨
    (op = 0 ∧ ∃ m, a = .lit m ∧ term s b = some (k, c - m)) := by
  match op with
  | 0 =>
    cases b with
    | lit m => exact .inl ⟨rfl, m, rfl, map_shift (fun _ _ => rfl) (by simpa only [term] using h)⟩
    | _ =>
      cases a with
      | lit m => exact .inr (.inr ⟨rfl, m, rfl, map_shift (fun _ _ => rfl) (by simpa only [term] using h)⟩)
      | _ => simp only [term] at h; simp at h
  | 1 =>
    cases b with
    | lit m => exact .inr (.inl ⟨rfl, m, rfl, map_shift (fun k d => (by rw [Int.sub_eq_add_neg] : (k, d - m) = (k, d + -m))) (by simpa only [term] using h)⟩)
    | _ => simp only [term] at h; simp at h
  | n + 2 => simp only [term] at h; simp at h
theorem both (hs : Holds s ν) : ∀ e : NumE, fine e = true →
    (∀ r n, span s e = some r → Ev ν e n → r.1 ≤ n ∧ n ≤ r.2) ∧ ∀ k c n, term s e = some (k, c) → Ev ν e n → n = ν k + c := by
  intro e
  induction e with
  | any => simp [span, term]
  | lit m =>
    intro _
    refine ⟨fun r n hr hn => ?_, fun k c n ht _ => by simp [term] at ht⟩
    simp only [span, Option.some.injEq] at hr; subst hr
    simp only [Ev] at hn; dsimp only; omega
  | at_ p =>
    intro _
    constructor
    · intro r n hr hn
      unfold span at hr
      split at hr <;> simp_all [Ev]
      exact spanOf_right hs hr
    · intro k c n ht hn
      unfold term at ht
      split at ht <;> simp_all [Ev]
      obtain ⟨rfl, rfl⟩ := ht; omega
  | len p =>
    intro _
    constructor
    · intro r n hr hn
      unfold span at hr
      split at hr <;> simp_all [Ev]
      exact spanOf_right hs hr
    · intro k c n ht hn
      unfold term at ht
      split at ht <;> simp_all [Ev]
      obtain ⟨rfl, rfl⟩ := ht; omega
  | cut lo hi a ih =>
    intro hf
    simp only [fine, Bool.and_eq_true, decide_eq_true_eq] at hf
    have ih := ih hf.2
    constructor
    · intro r n hr hn
      simp only [span] at hr
      simp only [Ev] at hn
      obtain ⟨x, hx, rfl⟩ := hn
      have hm := Int.emod_nonneg (x - lo) (b := hi - lo + 1) (by omega)
      have hl := Int.emod_lt_of_pos (x - lo) (b := hi - lo + 1) (by omega)
      split at hr
      · rename_i r' hr'
        have := ih.1 _ _ hr' hx
        split at hr
        · rename_i hw
          simp only [Option.some.injEq] at hr; subst hr
          rw [cut_same hw this.1 this.2]; exact this
        · simp only [Option.some.injEq] at hr; subst hr; dsimp only; omega
      · simp only [Option.some.injEq] at hr; subst hr; dsimp only; omega
    · intro k c n ht hn
      simp only [term] at ht
      simp only [Ev] at hn
      obtain ⟨x, hx, rfl⟩ := hn
      split at ht
      · rename_i r' hr'
        have := ih.1 _ _ hr' hx
        split at ht
        · rename_i hw
          rw [cut_same hw this.1 this.2]; exact ih.2 _ _ _ ht hx
        · simp at ht
      · simp at ht
  | bin op a b iha ihb =>
    intro hf
    simp only [fine, Bool.and_eq_true] at hf
    have iha := iha hf.1; have ihb := ihb hf.2
    have hterm : ∀ k c n, term s (.bin op a b) = some (k, c) → Ev ν (.bin op a b) n → n = ν k + c := by
      intro k c n ht hn
      simp only [Ev] at hn
      obtain ⟨x, hx, hn⟩ := hn
      rcases term_bin ht with ⟨rfl, m, rfl, h1⟩ | ⟨rfl, m, rfl, h1⟩ | ⟨rfl, m, rfl, h1⟩
      · have := iha.2 _ _ _ h1 hx
        obtain ⟨y, hy, hn⟩ := by simpa using hn
        simp only [Op, Ev] at *; omega
      · have := iha.2 _ _ _ h1 hx
        obtain ⟨y, hy, hn⟩ := by simpa using hn
        simp only [Op, Ev] at *; omega
      · obtain ⟨y, hy, hn⟩ := by simpa using hn
        have := ihb.2 _ _ _ h1 hy
        simp only [Op, Ev] at *; omega
    refine ⟨?_, hterm⟩
    intro r n hr hn
    simp only [Ev] at hn
    obtain ⟨x, hx, hn⟩ := hn
    have ta := iha.2; have tb := ihb.2
    have iha := iha.1; have ihb := ihb.1
    clear hterm hf
    -- The operations whose second part is always worked out.
    have two (h8 : op ≠ 8) (h9 : op ≠ 9) (h13 : op ≠ 13) : ∃ y, Ev ν b y ∧ Op op x y n := by simpa [h8, h9, h13] using hn
    by_cases ht : 5 ≤ op ∧ op ≤ 9
    · have hr : r = (0, 1) := by
        unfold span at hr; dsimp only at hr
        rw [ite_eq_left (by simp [ht])] at hr; simpa using hr.symm
      subst hr
      have : op = 5 ∨ op = 6 ∨ op = 7 ∨ op = 8 ∨ op = 9 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · obtain ⟨y, _, h⟩ := two (by decide) (by decide) (by decide); simp only [Op] at h; subst h; split <;> decide
      · obtain ⟨y, _, h⟩ := two (by decide) (by decide) (by decide); simp only [Op] at h; subst h; split <;> decide
      · obtain ⟨y, _, h⟩ := two (by decide) (by decide) (by decide); simp only [Op] at h; subst h; split <;> decide
      · rcases (by simpa using hn : x = 0 ∧ n = 0 ∨ ¬x = 0 ∧ ∃ y, Ev ν b y ∧ n = if y = 0 then 0 else 1) with ⟨_, rfl⟩ | ⟨_, y, _, rfl⟩
        · decide
        · split <;> decide
      · rcases (by simpa using hn : ¬x = 0 ∧ n = 1 ∨ x = 0 ∧ ∃ y, Ev ν b y ∧ n = if y = 0 then 0 else 1) with ⟨_, rfl⟩ | ⟨_, y, _, rfl⟩
        · decide
        · split <;> decide
    · unfold span at hr; dsimp only at hr
      rw [ite_eq_right (by simp; omega)] at hr
      split at hr
      · -- a + b
        rename_i u v hu hv
        obtain ⟨y, hy, h⟩ := two (by decide) (by decide) (by decide)
        have := iha _ _ hu hx; have := ihb _ _ hv hy
        simp only [Op] at h; simp only [Option.some.injEq] at hr; subst hr; dsimp only; omega
      · -- a - b
        rename_i u v hu hv
        obtain ⟨y, hy, h⟩ := two (by decide) (by decide) (by decide)
        have h1 := iha _ _ hu hx; have h2 := ihb _ _ hv hy
        simp only [Op] at h; simp only [Option.some.injEq] at hr; subst hr
        refine ⟨?_, by dsimp only; omega⟩
        dsimp only
        split
        · rename_i g hg
          split at hg
          · rename_i k c l d hk hl
            simp only [Option.map_eq_some_iff] at hg
            obtain ⟨e, he, rfl⟩ := hg
            have := apart_right hs he; have := ta _ _ _ hk hx; have := tb _ _ _ hl hy; omega
          · simp at hg
        · omega
      · -- a * b
        rename_i u v hu hv
        obtain ⟨y, hy, h⟩ := two (by decide) (by decide) (by decide)
        have h1 := iha _ _ hu hx; have h2 := ihb _ _ hv hy
        simp only [Op] at h
        split at hr
        · rename_i c
          simp only [Bool.and_eq_true, decide_eq_true_eq] at c
          simp only [Option.some.injEq] at hr; subst hr; subst h
          exact ⟨Int.mul_le_mul h1.1 h2.1 (by omega) (by omega), Int.mul_le_mul h1.2 h2.2 (by omega) (by omega)⟩
        · simp at hr
      · -- a / b
        rename_i u v hu hv
        obtain ⟨y, hy, h⟩ := two (by decide) (by decide) (by decide)
        have h1 := iha _ _ hu hx; have h2 := ihb _ _ hv hy
        simp only [Op] at h
        split at hr
        · rename_i c
          simp only [Bool.and_eq_true, decide_eq_true_eq] at c
          simp only [Option.some.injEq] at hr; subst hr
          rw [h (by omega), Int.tdiv_eq_ediv_of_nonneg (by omega)]
          exact ⟨div_low (by omega) h1.1 (by omega) h2.2, div_low (by omega) h1.2 (by omega) h2.1⟩
        · simp at hr
      · -- a % b
        rename_i u v hu hv
        obtain ⟨y, hy, h⟩ := two (by decide) (by decide) (by decide)
        have h1 := iha _ _ hu hx; have h2 := ihb _ _ hv hy
        simp only [Op] at h
        split at hr
        · rename_i c
          simp only [Bool.and_eq_true, decide_eq_true_eq] at c
          simp only [Option.some.injEq] at hr; subst hr
          rw [ite_eq_right (by omega), Int.tmod_eq_emod_of_nonneg (by omega)] at h
          have := Int.emod_nonneg x (b := y) (by omega); have := Int.emod_lt_of_pos x (b := y) (by omega)
          have := Int.mul_ediv_add_emod x y; have := Int.mul_nonneg (show 0 ≤ y by omega) (Int.ediv_nonneg (show 0 ≤ x by omega) (show 0 ≤ y by omega))
          dsimp only; omega
        · simp at hr
      · -- bits of both
        obtain ⟨y, hy, h⟩ := two (by decide) (by decide) (by decide)
        simp only [Op] at h
        have up : ∀ (o : Option Span) z u, (∀ r, o = some r → r.1 ≤ z ∧ z ≤ r.2) → (o.bind fun z => if z.1 ≥ 0 then some z.2 else none) = some u → 0 ≤ z ∧ z ≤ u := by
          intro o z u ho hu
          simp only [Option.bind_eq_some_iff] at hu
          obtain ⟨q, hq, hu⟩ := hu
          have := ho q hq
          split at hu
          · simp only [Option.some.injEq] at hu; omega
          · simp at hu
        have ua := fun u => up _ x u fun r hr => iha r x hr hx
        have ub := fun u => up _ y u fun r hr => ihb r y hr hy
        split at hr
        · rename_i u v hu hv
          have := ua u hu; have := ub v hv; have := h.1 (by omega); have := h.2 (by omega)
          simp only [Option.some.injEq] at hr; subst hr; dsimp only; omega
        · rename_i u hu _
          have := ua u hu; have := h.1 (by omega)
          simp only [Option.some.injEq] at hr; subst hr; dsimp only; omega
        · rename_i u _ hu
          have := ub u hu; have := h.2 (by omega)
          simp only [Option.some.injEq] at hr; subst hr; dsimp only; omega
        · simp at hr
      · -- shifted down
        rename_i u v hu hv
        obtain ⟨y, hy, h⟩ := two (by decide) (by decide) (by decide)
        have h1 := iha _ _ hu hx; have h2 := ihb _ _ hv hy
        simp only [Op] at h
        split at hr
        · rename_i c
          simp only [Bool.and_eq_true, decide_eq_true_eq] at c
          simp only [Option.some.injEq] at hr; subst hr
          rw [h (by omega) (by omega)]
          refine ⟨Int.ediv_nonneg (by omega) (Int.le_of_lt (Int.pow_pos (by decide))), div_low (by omega) h1.2 (Int.pow_pos (by decide)) ?_⟩
          exact two_pow_le (by omega)
        · simp at hr
      · -- shifted up
        rename_i u v hu hv
        obtain ⟨y, hy, h⟩ := two (by decide) (by decide) (by decide)
        have h1 := iha _ _ hu hx; have h2 := ihb _ _ hv hy
        simp only [Op] at h
        split at hr
        · rename_i c
          simp only [Bool.and_eq_true, decide_eq_true_eq] at c
          simp only [Option.some.injEq] at hr; subst hr
          rw [h (by omega) (by omega) (by omega)]
          simp only [shl]
          have p1 : (2 : Int) ^ v.1.toNat ≤ 2 ^ y.toNat := two_pow_le (by omega)
          have p2 : (2 : Int) ^ y.toNat ≤ 2 ^ v.2.toNat := two_pow_le (by omega)
          have p0 : (0 : Int) < 2 ^ v.1.toNat := Int.pow_pos (by decide)
          exact ⟨Int.mul_le_mul h1.1 p1 (by omega) (by omega), Int.mul_le_mul h1.2 p2 (by omega) (by omega)⟩
        · simp at hr
      · simp at hr
theorem span_right (h : Holds s ν) (hf : fine e = true) (hr : span s e = some r) (hn : Ev ν e n) : r.1 ≤ n ∧ n ≤ r.2 := (both h e hf).1 r n hr hn
theorem term_right (h : Holds s ν) (hf : fine e = true) (hr : term s e = some (k, c)) (hn : Ev ν e n) : n = ν k + c := (both h e hf).2 k c n hr hn
/-- **R13: a check that the judge lets go would not have stopped the program.** -/
theorem inside_right (h : Holds s ν) (he : fine e = true) (hm : fine m = true) (hi : inside s e m le = true) (hx : Ev ν e x) (hy : Ev ν m y) :
    0 ≤ x ∧ x + (if le then 0 else 1) ≤ y := by
  unfold inside at hi; dsimp only at hi
  split at hi
  · rename_i a ha
    have h1 := span_right h he ha hx
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hi
    refine ⟨by omega, ?_⟩
    rcases hi.2 with h2 | h2
    · split at h2
      · rename_i b hb
        have := span_right h hm hb hy
        simp only [decide_eq_true_eq] at h2; omega
      · simp at h2
    · split at h2
      · rename_i k c l d hk hl
        have := term_right h he hk hx; have := term_right h hm hl hy
        split at h2
        · rename_i g hg
          have := apart_right h hg
          simp only [decide_eq_true_eq] at h2; omega
        · simp at h2
      · simp at h2
  · simp at hi
/-! ## What is learned -/
/-- If it is so, then somebody gets there, and knows it. -/
def Knows (o : Option State) (ν : Key → Int) : Prop := ∃ s, o = some s ∧ Holds s ν
theorem Knows.bind (h : Knows o ν) (hf : ∀ s, Holds s ν → Knows (f s) ν) : Knows (o.bind f) ν := by
  obtain ⟨s, rfl, h⟩ := h; exact hf s h
theorem set_right (h : Holds s ν) (hf : fine e = true) (hn : Ev ν e n) (hr : r.1 ≤ n ∧ n ≤ r.2) : Knows (s.set e r) ν := by
  unfold State.set
  rw [ite_eq_right (by omega)]
  split
  · rename_i k c hk
    have := term_right h hf hk hn
    refine ⟨_, rfl, fun p hp => ?_, h.2⟩
    rcases mem_put hp with rfl | hp
    · dsimp only; omega
    · exact h.1 p hp
  · exact ⟨s, rfl, h⟩
theorem learnLe_right (h : Holds s ν) (ha : fine a = true) (hb : fine b = true) (hx : Ev ν a x) (hy : Ev ν b y) (hd : x + d ≤ y) :
    Knows (learnLe s a b d) ν := by
  have last : ∀ s2, Holds s2 ν → Knows (some (match term s a, term s b with | some (k, c), some (l, e) => s2.part k l (c + d - e) | _, _ => s2)) ν := by
    intro s2 h2
    split
    · rename_i k c l e hk hl
      have := term_right h ha hk hx; have := term_right h hb hl hy
      exact ⟨_, rfl, part_right h2 (by omega)⟩
    · exact ⟨s2, rfl, h2⟩
  unfold learnLe
  dsimp only [bind, pure]
  cases hu : span s a with
  | none =>
    refine Knows.bind ⟨s, rfl, h⟩ fun s1 h1 => ?_
    exact Knows.bind ⟨s1, rfl, h1⟩ last
  | some u =>
    cases hv : span s b with
    | none =>
      refine Knows.bind ⟨s, rfl, h⟩ fun s1 h1 => ?_
      exact Knows.bind ⟨s1, rfl, h1⟩ last
    | some v =>
      have := span_right h ha hu hx; have := span_right h hb hv hy
      refine Knows.bind (set_right h ha hx (by dsimp only; omega)) fun s1 h1 => ?_
      exact Knows.bind (set_right h1 hb hy (by dsimp only; omega)) last
theorem learnNe_right (h : Holds s ν) (ha : fine a = true) (hb : fine b = true) (hx : Ev ν a x) (hy : Ev ν b y) (hd : x ≠ y) :
    Knows (learnNe s a b) ν := by
  unfold learnNe
  dsimp only [bind, pure]
  split
  · rename_i u v hu hv
    have h1 := span_right h ha hu hx; have h2 := span_right h hb hv hy
    have off : ∀ (x y : Int) (u v : Span), u.1 ≤ x ∧ x ≤ u.2 → v.1 ≤ y ∧ y ≤ v.2 → x ≠ y →
        let r : Span := if (v.1 != v.2) = true then u else (if (u.1 == v.1) = true then u.1 + 1 else u.1, if (u.2 == v.1) = true then u.2 - 1 else u.2)
        r.1 ≤ x ∧ x ≤ r.2 := by
      intro x y u v h1 h2 hd
      dsimp only
      split
      · exact h1
      · rename_i c
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at c
        dsimp only
        constructor
        · split
          · rename_i c2; simp only [beq_iff_eq] at c2; omega
          · omega
        · split
          · rename_i c2; simp only [beq_iff_eq] at c2; omega
          · omega
    exact Knows.bind (set_right h ha hx (off x y u v h1 h2 hd)) fun s1 h' => set_right h' hb hy (off y x v u h2 h1 (Ne.symm hd))
  · exact ⟨s, rfl, h⟩
theorem joinAt_left (h : Knows a ν) : Knows (joinAt a b) ν := by
  obtain ⟨s, rfl, h⟩ := h
  cases b with
  | none => exact ⟨s, rfl, h⟩
  | some t => exact ⟨_, rfl, join_left h⟩
theorem joinAt_right (h : Knows b ν) : Knows (joinAt a b) ν := by
  obtain ⟨s, rfl, h⟩ := h
  cases a with
  | none => exact ⟨s, rfl, h⟩
  | some t => exact ⟨_, rfl, join_right h⟩
theorem lit_ev : Ev ν (.lit m) m := by simp [Ev]
theorem learn5 (s : State) (a b : NumE) (yes : Bool) : ∃ c : Bool, (c = true → b = .lit 0) ∧
    learn s (.bin 5 a b) yes = if c then learn s a (!yes) else if yes then (learnLe s a b 0).bind (learnLe · b a 0) else learnNe s a b := by
  refine ⟨isTest a && (match b with | .lit 0 => true | _ => false), fun h => ?_, by cases yes <;> rfl⟩
  simp only [Bool.and_eq_true] at h
  have := h.2; split at this
  · rfl
  · simp at this
/-- Behind a test it is known how it came out. -/
theorem learn_right : ∀ (e : NumE) (s : State) (yes : Bool) (n : Int), Holds s ν → fine e = true → Ev ν e n → (decide (n ≠ 0) = yes) → Knows (learn s e yes) ν := by
  intro e
  induction e with
  | lit m =>
    intro s yes n h _ hn hy
    simp only [Ev] at hn; subst hn
    unfold learn
    rw [ite_eq_left]
    · exact ⟨s, rfl, h⟩
    · subst hy; simp [bne, BEq.beq]
  | any => intro s yes n h _ _ _; exact ⟨s, by simp [learn], h⟩
  | at_ p => intro s yes n h _ _ _; exact ⟨s, by simp [learn], h⟩
  | len p => intro s yes n h _ _ _; exact ⟨s, by simp [learn], h⟩
  | cut lo hi a _ => intro s yes n h _ _ _; exact ⟨s, by simp [learn], h⟩
  | bin op a b iha ihb =>
    intro s yes n h hf hn hy
    simp only [fine, Bool.and_eq_true] at hf
    simp only [Ev] at hn
    obtain ⟨x, hx, hn⟩ := hn
    have iha := fun s yes h => iha s yes x h hf.1 hx
    have ihb := fun s yes n h => ihb s yes n h hf.2
    have two (h8 : op ≠ 8) (h9 : op ≠ 9) (h13 : op ≠ 13) : ∃ y, Ev ν b y ∧ Op op x y n := by simpa [h8, h9, h13] using hn
    have none_ : learn s (.bin op a b) yes = some s → Knows (learn s (.bin op a b) yes) ν := fun e => ⟨s, e, h⟩
    by_cases h8 : op = 8
    · subst h8
      rcases (by simpa using hn : x = 0 ∧ n = 0 ∨ ¬x = 0 ∧ ∃ y, Ev ν b y ∧ n = if y = 0 then 0 else 1) with ⟨hz, rfl⟩ | ⟨hz, y, hv, rfl⟩
      · subst hy; exact joinAt_left (iha s false h (by simp [hz]))
      · by_cases y0 : y = 0
        · rw [ite_eq_left y0] at hy; subst hy
          exact joinAt_right (Knows.bind (iha s true h (by simp [hz])) fun s1 h1 => ihb s1 false y h1 hv (by simp [y0]))
        · rw [ite_eq_right y0] at hy; subst hy
          exact Knows.bind (iha s true h (by simp [hz])) fun s1 h1 => ihb s1 true y h1 hv (by simp [y0])
    by_cases h9 : op = 9
    · subst h9
      rcases (by simpa using hn : ¬x = 0 ∧ n = 1 ∨ x = 0 ∧ ∃ y, Ev ν b y ∧ n = if y = 0 then 0 else 1) with ⟨hz, rfl⟩ | ⟨hz, y, hv, rfl⟩
      · subst hy; exact joinAt_left (iha s true h (by simp [hz]))
      · by_cases y0 : y = 0
        · rw [ite_eq_left y0] at hy; subst hy
          exact Knows.bind (iha s false h (by simp [hz])) fun s1 h1 => ihb s1 false y h1 hv (by simp [y0])
        · rw [ite_eq_right y0] at hy; subst hy
          exact joinAt_right (Knows.bind (iha s false h (by simp [hz])) fun s1 h1 => ihb s1 true y h1 hv (by simp [y0]))
    by_cases h13 : op = 13
    · subst h13
      obtain ⟨hz, hv⟩ := (by simpa using hn : ¬x = 0 ∧ Ev ν b n)
      have := Knows.bind (iha s true h (by simp [hz])) fun s1 h1 => ihb s1 yes n h1 hv hy
      cases yes <;> exact this
    obtain ⟨y, hv, ho⟩ := two h8 h9 h13
    by_cases h5 : op = 5
    · subst h5
      simp only [Op] at ho
      obtain ⟨c, hc, eq⟩ := learn5 s a b yes
      rw [eq]
      cases c with
      | true =>
        have : y = 0 := by rw [hc rfl] at hv; simpa only [Ev] using hv
        subst this
        refine iha s _ h ?_
        subst hy; subst ho
        by_cases e : x = 0 <;> simp [e]
      | false =>
        by_cases e : x = y
        · rw [ite_eq_left e] at ho; subst ho; subst hy
          exact Knows.bind (learnLe_right (d := 0) h hf.1 hf.2 hx hv (by omega)) fun s1 h1 => learnLe_right h1 hf.2 hf.1 hv hx (by omega)
        · rw [ite_eq_right e] at ho; subst ho; subst hy
          exact learnNe_right h hf.1 hf.2 hx hv e
    by_cases h6 : op = 6
    · subst h6
      simp only [Op] at ho
      by_cases e : x < y
      · rw [ite_eq_left e] at ho; subst ho; subst hy; exact learnLe_right h hf.1 hf.2 hx hv (by omega)
      · rw [ite_eq_right e] at ho; subst ho; subst hy; exact learnLe_right h hf.2 hf.1 hv hx (by omega)
    by_cases h7 : op = 7
    · subst h7
      simp only [Op] at ho
      by_cases e : x ≤ y
      · rw [ite_eq_left e] at ho; subst ho; subst hy; exact learnLe_right h hf.1 hf.2 hx hv (by omega)
      · rw [ite_eq_right e] at ho; subst ho; subst hy; exact learnLe_right h hf.2 hf.1 hv hx (by omega)
    apply none_
    unfold learn; split <;> simp_all
theorem behind_right (h : Holds s ν) (he : fine e = true) (hm : fine m = true) (hx : Ev ν e x) (hy : Ev ν m y) (h0 : 0 ≤ x) (h1 : x + (if le then 0 else 1) ≤ y) :
    Knows (behind s e m le) ν :=
  Knows.bind (learnLe_right h rfl he lit_ev hx (by omega)) fun _ h' => learnLe_right h' he hm hx hy h1
/-! ## A new value -/
theorem core_right (h : Holds s ν) : ∀ (e : NumE) (n : Int), fine e = true → Ev ν e n → Ev ν (give.core s e) n ∧ fine (give.core s e) = true := by
  intro e
  induction e with
  | cut lo hi a ih =>
    intro n hf hn
    have hf' := hf
    simp only [fine, Bool.and_eq_true] at hf'
    unfold give.core
    split
    · rename_i r hr
      split
      · rename_i w
        have hn' := hn
        simp only [Ev] at hn'
        obtain ⟨x, hx, rfl⟩ := hn'
        have := span_right h hf'.2 hr hx
        rw [cut_same w this.1 this.2]
        exact ih x hf'.2 hx
      · exact ⟨hn, hf⟩
    · exact ⟨hn, hf⟩
  | _ => intro n hf hn; exact ⟨hn, hf⟩
/-- What `give` may say of the new value n: with no more than what it is made of, or just that. -/
theorem gaps_right (h : Holds s ν) (hle : n ≤ ν j + c) (hge : below = false → n = ν j + c) :
    ∀ g ∈ (s.gap.map fun ((a, b), d) => (if (a == j && b != k) = true then [((k, b), d - c)] else []) ++ if (b == j && a != k && !below) = true then [((a, k), d + c)] else []).flatten
      ++ if (j != k) = true then ((k, j), -c) :: (if below = true then [] else [((j, k), c)]) else [], upd ν k n g.1.1 + g.2 ≤ upd ν k n g.1.2 := by
  intro g hg
  simp only [List.mem_append, List.mem_flatten, List.mem_map] at hg
  rcases hg with ⟨l, ⟨⟨⟨a, b⟩, d⟩, hm, rfl⟩, hg⟩ | hg
  · have := h.2 _ hm
    simp only [List.mem_append] at hg
    rcases hg with hg | hg
    · split at hg
      · rename_i c1
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at c1
        simp only [List.mem_singleton] at hg; subst hg
        obtain ⟨rfl, c2⟩ := c1
        simp only [upd, ite_eq_right c2, ite_true]; dsimp only at this; omega
      · simp at hg
    · split at hg
      · rename_i c1
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at c1
        simp only [List.mem_singleton] at hg; subst hg
        obtain ⟨⟨rfl, c2⟩, c3⟩ := c1
        have := hge c3
        simp only [upd, ite_eq_right c2, ite_true]; dsimp only at *; omega
      · simp at hg
  · split at hg
    · rename_i c1
      simp only [bne_iff_ne] at c1
      rcases List.mem_cons.mp hg with rfl | hg
      · simp only [upd, ite_eq_right c1, ite_true]; omega
      · split at hg
        · simp at hg
        · rename_i c2
          simp only [List.mem_singleton] at hg; subst hg
          have := hge (by simpa using c2)
          simp only [upd, ite_eq_right c1, ite_true]; omega
    · simp at hg
theorem put_right (h : Holds s ν) (hr : r.1 ≤ ν k ∧ ν k ≤ r.2) : Holds { s with span := put s.span k r } ν := by
  refine ⟨fun p hp => ?_, h.2⟩
  rcases mem_put hp with rfl | hp
  · exact hr
  · exact h.1 p hp
/-- The variable gets this value: what is known fits the new one. -/
theorem give_right (h : Holds s ν) (hf : fine e = true) (hn : Ev ν e n) (hk : ∀ f, full k = some f → f.1 ≤ n ∧ n ≤ f.2) : Holds (give full s k e) (upd ν k n) := by
  have at_ : upd ν k n k = n := by simp [upd]
  unfold give
  extract_lets pos more
  have hpos : ∀ a x, fine a = true → Ev ν a x → pos a = true → 0 ≤ x := by
    intro a x hf hx hp
    dsimp only [pos] at hp
    split at hp
    · rename_i r hr; have := span_right h hf hr hx; simp only [decide_eq_true_eq] at hp; omega
    · simp at hp
  have hmore : ∀ a x, fine a = true → Ev ν a x → more a = true → 0 < x := by
    intro a x hf hx hp
    dsimp only [more] at hp
    split at hp
    · rename_i r hr; have := span_right h hf hr hx; simp only [decide_eq_true_eq] at hp; omega
    · simp at hp
  clear_value pos more
  have hc := core_right h e n hf hn
  generalize give.core s e = e' at hc
  have two : ∀ op a b, e' = .bin op a b → op ≠ 8 → op ≠ 9 → op ≠ 13 → ∃ x y, fine a = true ∧ fine b = true ∧ Ev ν a x ∧ Ev ν b y ∧ Op op x y n := by
    intro op a b he h8 h9 h13
    subst he
    simp only [fine, Bool.and_eq_true] at hc
    have := hc.1
    simp only [Ev] at this
    obtain ⟨x, hx, hn⟩ := this
    obtain ⟨y, hy, ho⟩ := by simpa [h8, h9, h13] using hn
    exact ⟨x, y, hc.2.1, hc.2.2, hx, hy, ho⟩
  split
  rename_i x t below heq
  have hq : ∀ j c, t = some (j, c) → n ≤ ν j + c ∧ (below = false → n = ν j + c) := by
    intro j c ht
    subst ht
    split at heq <;> (simp only [Prod.mk.injEq] at heq; obtain ⟨ht, rfl⟩ := heq)
    · rename_i a b
      obtain ⟨x, y, fa, fb, hx, hy, ho⟩ := two _ _ _ rfl (by decide) (by decide) (by decide)
      simp only [Option.filter_eq_some_iff, Bool.and_eq_true] at ht
      have h1 := term_right h fa ht.1 hx; have h2 := hpos _ _ fa hx ht.2.1; have h3 := hpos _ _ fb hy ht.2.2
      simp only [Op] at ho
      have := ho h2 h3; have := Int.ediv_le_self (2 ^ y.toNat) h2
      exact ⟨by omega, by simp⟩
    · rename_i a b
      obtain ⟨x, y, fa, fb, hx, hy, ho⟩ := two _ _ _ rfl (by decide) (by decide) (by decide)
      simp only [Option.filter_eq_some_iff, Bool.and_eq_true] at ht
      have h1 := term_right h fa ht.1 hx; have h2 := hpos _ _ fa hx ht.2.1; have h3 := hmore _ _ fb hy ht.2.2
      simp only [Op] at ho
      have := ho (by omega); rw [Int.tdiv_eq_ediv_of_nonneg h2] at this; have := Int.ediv_le_self y h2
      exact ⟨by omega, by simp⟩
    · rename_i a b
      obtain ⟨x, y, fa, fb, hx, hy, ho⟩ := two _ _ _ rfl (by decide) (by decide) (by decide)
      simp only [Option.filter_eq_some_iff, Bool.and_eq_true] at ht
      have h1 := term_right h fa ht.1 hx; have h2 := hpos _ _ fa hx ht.2.1; have h3 := hmore _ _ fb hy ht.2.2
      simp only [Op] at ho
      rw [ite_eq_right (by omega), Int.tmod_eq_emod_of_nonneg h2] at ho
      have := Int.mul_ediv_add_emod x y; have := Int.mul_nonneg (show 0 ≤ y by omega) (Int.ediv_nonneg h2 (show 0 ≤ y by omega))
      exact ⟨by omega, by simp⟩
    · rename_i a b
      obtain ⟨x, y, fa, fb, hx, hy, ho⟩ := two _ _ _ rfl (by decide) (by decide) (by decide)
      simp only [Op] at ho
      have one : ∀ (u v : Option (Key × Int)) w, (u <|> v) = some w → u = some w ∨ v = some w := by
        intro u v w e; cases u with
        | none => right; simpa using e
        | some u => left; simpa using e
      have ht := one _ _ _ ht
      simp only [Option.filter_eq_some_iff] at ht
      rcases ht with ht | ht
      · have h1 := term_right h fa ht.1 hx; have h2 := ho.1 (hpos _ _ fa hx ht.2); exact ⟨by omega, by simp⟩
      · have h1 := term_right h fb ht.1 hy; have h2 := ho.2 (hpos _ _ fb hy ht.2); exact ⟨by omega, by simp⟩
    · have := term_right h hf ht hn; exact ⟨by omega, fun _ => this⟩
  extract_lets gap s2
  have h2 : Holds s2 (upd ν k n) := by
    refine fold_inv (P := fun s => Holds s (upd ν k n)) (forget_upd h) ?_
    intro b g hg hb
    refine part_right hb ?_
    dsimp only [gap] at hg
    split at hg
    · simp at hg
    · rename_i j c
      have := hq j c rfl
      exact gaps_right h this.1 this.2 g hg
  have hr : ∀ u, span s e = some u → u.1 ≤ n ∧ n ≤ u.2 := fun u hu => span_right h hf hu hn
  clear_value s2
  split
  · rename_i u f hu hf'
    have := hr u hu; have := hk f hf'
    exact put_right h2 (by rw [at_]; dsimp only; omega)
  · rename_i u hu _
    have := hr u hu
    exact put_right h2 (by rw [at_]; exact this)
  · rename_i f _ hf'
    exact put_right h2 (by rw [at_]; exact hk f hf')
  · exact h2
end Ku.Num
