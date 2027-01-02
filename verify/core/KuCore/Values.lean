import KuCore.Judge
import KuCore.Run
/-! # Values, types and ways: what every later proof stands on -/
namespace KuCore

/-- The type of each object that ever was. An object keeps its type, and its number is not used again. -/
abbrev Tys := Nat → Option Ty

/-- Which functions are of which signature, if they are given something of this type first: the program says it (`Prog.fits`). -/
class Sigs where
  ok : Nat → Ty → Nat → Prop

/-- Something with elements: how many, and of which type. -/
def Ty.items : Ty → Option (Nat × Ty)
  | .arr n t | .list n t => some (n, t)
  | _ => none

/-- The reference `r` is in the value, made by `&mut` if `m`. A slice is a reference to each of its elements. -/
def Val.has : Val → Bool → Addr → Prop
  | .pair a b, m, r => a.has m r ∨ b.has m r
  | .tag _ _ _ v, m, r | .fn _ _ v, m, r => v.has m r
  | .ref k a, m, r => m = k ∧ r = a
  | .slice k a n, m, r => m = k ∧ ∃ i, i < n ∧ r = a.to (elem i)
  | _, _, _ => False

set_option linter.unusedSectionVars false
variable [Sigs]

/-- A value of the type. A reference leads to an object that has such a part, by its type; whether that is still there is not said. -/
def Fits (G : Tys) : Val → Ty → Prop
  | .num n, .int s b => InRange s b n
  | .num n, .bool => n = 0 ∨ n = 1
  | .unit, .unit => True
  | .unit, .arr n _ => n = 0
  | .pair a b, .pair s t => Fits G a s ∧ Fits G b t
  | .pair a b, .arr n t => ∃ m, n = m + 1 ∧ Fits G a t ∧ Fits G b (.arr m t)
  | .pair a b, .list n t => ∃ m, n = m + 1 ∧ Fits G a t ∧ Fits G b (.list m t)
  | .gap m u _, .list n t => m = n ∧ u = t
  | .tag a b c v, .alt s t => a = s ∧ b = t ∧ Fits G v (if c then t else s)
  | .ref k a, .ref m t => k = m ∧ ∃ U, G a.obj = some U ∧ U.sub a.way = some t
  | .slice q a n, .slice m t => q = m ∧ ∃ U q k, G a.obj = some U ∧ U.sub a.way = some q ∧ q.items = some (k, t) ∧ n ≤ k ∧ n < 2 ^ sizeBits
  | .nil, .slice _ _ => True
  | .junk, .int .. => True
  | .junk, .bool => True
  | .junk, .alt .. => True
  | .junk, .ref .. => True
  | .junk, .slice .. => True
  | .junk, .node _ => True
  | .node o, .node n => ∃ j t, G o = some (.slot n j t)
  | .pair a b, .slot n j t => a = .kind n j ∧ Fits G b t
  | .pair a b, .own n t => (a = .mark n ∨ a = .junk) ∧ Fits G b t
  | .junk, .fn .. => True
  | .fn f t v, .fn k n => (Sigs.ok f t n ∧ t.caught = true) ∧ t.owns = false ∧ (k = false → t.plain = true) ∧ Fits G v t
  | _, _ => False

/-- It leads to something without references. -/
def FlatA (G : Tys) (a : Addr) : Prop := ∃ U t, G a.obj = some U ∧ U.sub a.way = some t ∧ t.plain = true

/-! ## Ways -/

theorem sub_append (t : Ty) (v w : List Bool) : t.sub (v ++ w) = (t.sub v).bind (·.sub w) := by
  fun_induction Ty.sub t v <;> simp_all [Ty.sub]
  all_goals
    rename_i h1 h2 h3 h4 _ _
    cases w <;> (unfold Ty.sub; split <;> simp_all)

theorem sub_plain {t u : Ty} {w : List Bool} (h : t.sub w = some u) (p : t.plain = true) : u.plain = true := by
  fun_induction Ty.sub t w <;> simp_all [Ty.plain]

theorem sub_elem (t : Ty) : ∀ (i n : Nat), i < n → (Ty.arr n t).sub (elem i) = some t
  | 0, n + 1, _ => by simp [elem, Ty.sub]
  | i + 1, n + 1, h => by
    have := sub_elem t i n (by omega)
    simpa [elem, Ty.sub, List.replicate_succ] using this

theorem sub_skip (t : Ty) : ∀ (i n : Nat), i ≤ n → (Ty.arr n t).sub (List.replicate i true) = some (.arr (n - i) t)
  | 0, n, _ => by simp [Ty.sub]
  | i + 1, n + 1, h => by
    have := sub_skip t i n (by omega)
    simpa [Ty.sub, List.replicate_succ] using this

theorem list_elem (t : Ty) : ∀ (i n : Nat), i < n → (Ty.list n t).sub (elem i) = some t
  | 0, n + 1, _ => by simp [elem, Ty.sub]
  | i + 1, n + 1, h => by
    have := list_elem t i n (by omega)
    simpa [elem, Ty.sub, List.replicate_succ] using this

theorem list_skip (t : Ty) : ∀ (i n : Nat), i ≤ n → (Ty.list n t).sub (List.replicate i true) = some (.list (n - i) t)
  | 0, n, _ => by simp [Ty.sub]
  | i + 1, n + 1, h => by
    have := list_skip t i n (by omega)
    simpa [Ty.sub, List.replicate_succ] using this

theorem items_elem {q t : Ty} {i n : Nat} (h : q.items = some (n, t)) (l : i < n) : q.sub (elem i) = some t := by
  cases q <;> simp [Ty.items] at h <;> obtain ⟨rfl, rfl⟩ := h
  · exact sub_elem _ _ _ l
  · exact list_elem _ _ _ l

theorem items_skip {q t : Ty} {i n : Nat} (h : q.items = some (n, t)) (l : i ≤ n) : ∃ q', q.sub (List.replicate i true) = some q' ∧ q'.items = some (n - i, t) := by
  cases q <;> simp [Ty.items] at h <;> obtain ⟨rfl, rfl⟩ := h
  · exact ⟨_, sub_skip _ _ _ l, rfl⟩
  · exact ⟨_, list_skip _ _ _ l, rfl⟩

theorem items_plain {q t : Ty} {n : Nat} (h : q.items = some (n, t)) : q.plain = t.plain := by
  cases q <;> simp [Ty.items] at h <;> obtain ⟨rfl, rfl⟩ := h <;> rfl

/-! ## What fits -/

theorem Fits.mono {G G' : Tys} (h : ∀ o U, G o = some U → G' o = some U) {v : Val} {t : Ty} (f : Fits G v t) : Fits G' v t := by
  fun_induction Fits G v t <;> simp_all [Fits]
  all_goals first
    | (obtain ⟨_, U, a, b⟩ := f; exact ⟨U, h _ _ a, b⟩)
    | (obtain ⟨_, U, a, b, c⟩ := f; exact ⟨U, a, b, h _ _ c.1, c.2⟩)
    | (obtain ⟨_, U, q, k, a, b⟩ := f; exact ⟨U, q, k, h _ _ a, b⟩)
    | (obtain ⟨j, u, a⟩ := f; exact ⟨j, u, h _ _ a⟩)
    | (rename_i ih1 ih2
       obtain ⟨m, e, a, b⟩ := f
       exact ⟨m, e, ih1 a, ih2 m b⟩)

theorem FlatA.mono {G G' : Tys} (h : ∀ o U, G o = some U → G' o = some U) {a : Addr} (f : FlatA G a) : FlatA G' a := by
  obtain ⟨U, t, a, b⟩ := f; exact ⟨U, t, h _ _ a, b⟩

/-- There is no enum on the way: what it leads to is always there. -/
def Ty.still : Ty → List Bool → Bool
  | _, [] => true
  | .pair a _, false :: w => a.still w
  | .pair _ b, true :: w => b.still w
  | .arr (_ + 1) t, false :: w => t.still w
  | .arr (n + 1) t, true :: w => (Ty.arr n t).still w
  | .slot _ _ t, true :: w | .own _ t, true :: w => t.still w
  | _, _ => false

theorem still_solid {t : Ty} {w : List Bool} (h : t.still w = true) : t.solid w = true := by
  fun_induction Ty.still t w <;> simp_all [Ty.solid]

/-- The part is there, and has the type of the part. -/
theorem Fits.get {G : Tys} {t u : Ty} {w : List Bool} : ∀ {v : Val}, Fits G v t → t.still w = true → t.sub w = some u → ∃ x, v.get w = some x ∧ Fits G x u := by
  fun_induction Ty.still t w <;> intro v f s h
  · simp [Ty.sub] at h; subst h; exact ⟨v, by simp [Val.get], f⟩
  all_goals try (simp at s; done)
  all_goals
    rename_i ih
    cases v <;> simp [Fits] at f
    simp only [Val.get]
    first | exact ih f.1 s (by simpa [Ty.sub] using h) | exact ih f.2 s (by simpa [Ty.sub] using h)

/-- What is there has the type of the part. -/
theorem Fits.part {G : Tys} {t u : Ty} {w : List Bool} {x : Val} : ∀ {v : Val}, Fits G v t → t.sub w = some u → v.get w = some x → Fits G x u := by
  fun_induction Ty.sub t w <;> intro v f h g
  · simp [Val.get] at h g; subst h; subst g; exact f
  all_goals try (simp at h; done)
  all_goals
    rename_i ih
    cases v <;> simp [Fits] at f
    all_goals first
      | (simp only [Val.get] at g; first | exact ih f.1 h g | exact ih f.2 h g)
      | (rename_i c _
         cases c <;> simp [Val.get] at g
         obtain ⟨rfl, rfl, f⟩ := f; exact ih (by simpa using f) h g)
      | (simp [Val.get] at g; done)

/-- It may be changed for another one of its type: the whole keeps its type. -/
theorem Fits.set {G : Tys} {t u : Ty} {w : List Bool} {x y : Val} (fx : Fits G x u) : ∀ {v : Val}, Fits G v t → t.sub w = some u → v.get w = some y →
    ∃ v', v.set w x = some v' ∧ Fits G v' t ∧ (∀ m r, v'.has m r → v.has m r ∨ x.has m r) ∧ (v.full = true → x.full = true → v'.full = true) := by
  fun_induction Ty.sub t w <;> intro v f h g
  · simp at h; subst h; exact ⟨x, by simp [Val.set], fx, fun _ _ => .inr, fun _ h => h⟩
  all_goals try (simp at h; done)
  all_goals
    rename_i ih
    cases v <;> simp [Fits] at f
    all_goals first
      | (rename_i a b c v
         cases c <;> simp [Val.get] at g
         obtain ⟨rfl, rfl, f⟩ := f
         obtain ⟨v', e, k, r, l⟩ := ih (by simpa using f) h g
         exact ⟨_, by simp [Val.set, e]; rfl, by simpa [Fits] using k, by simpa [Val.has] using r, by simpa [Val.full] using l⟩)
      | (simp only [Val.get] at g
         obtain ⟨v', e, k, r, l⟩ := ih f.1 h g
         refine ⟨.pair v' _, by simp [Val.set, e]; rfl, by simp [Fits]; exact ⟨k, f.2⟩, ?_, ?_⟩
         · intro z q; simp only [Val.has]; rintro (a | a)
           · rcases r z q a with b | b <;> simp [b]
           · simp [a]
         · simp only [Val.full, Bool.and_eq_true]; exact fun a b => ⟨l a.1 b, a.2⟩)
      | (simp only [Val.get] at g
         obtain ⟨v', e, k, r, l⟩ := ih f.2 h g
         refine ⟨.pair _ v', by simp [Val.set, e]; rfl, by simp [Fits]; exact ⟨f.1, k⟩, ?_, ?_⟩
         · intro z q; simp only [Val.has]; rintro (a | a)
           · simp [a]
           · rcases r z q a with b | b <;> simp [b]
         · simp only [Val.full, Bool.and_eq_true]; exact fun a b => ⟨a.1, l a.2 b⟩)
      | (simp [Val.get] at g; done)

theorem get_has {v x : Val} {w : List Bool} {m : Bool} {r : Addr} (h : v.get w = some x) (k : x.has m r) : v.has m r := by
  fun_induction Val.get v w <;> simp_all [Val.has]

theorem get_full {v x : Val} {w : List Bool} (h : v.get w = some x) (k : v.full = true) : x.full = true := by
  fun_induction Val.get v w <;> simp_all [Val.full]

theorem Fits.shape {G : Tys} {t : Ty} {v : Val} (f : Fits G v t) : v.shape t = true := by
  fun_induction Fits G v t
  all_goals first
    | (simp_all [Val.shape]; done)
    | (subst f; rfl)
    | (obtain ⟨m, rfl, a, b⟩ := f
       rename_i ih1 ih2
       simp [Val.shape, ih1 a, ih2 m b])

theorem Fits.like {G : Tys} {t : Ty} : ∀ {v x : Val}, Fits G v t → Fits G x t → v.like x = true := by
  intro v
  induction v generalizing t with
  | pair a b iha ihb =>
    intro x f g
    cases t with
    | pair s u =>
      simp only [Fits] at f
      cases x <;> simp [Fits] at g
      simp only [Val.like, Bool.and_eq_true]
      exact ⟨iha f.1 g.1, ihb f.2 g.2⟩
    | arr n u =>
      simp only [Fits] at f
      obtain ⟨m, e, a, b⟩ := f
      subst e
      cases x <;> simp [Fits] at g
      simp only [Val.like, Bool.and_eq_true]
      exact ⟨iha a g.1, ihb b g.2⟩
    | list n u =>
      cases x <;> simp only [Fits] at g
      · simp only [Fits] at f
        obtain ⟨m, rfl, a, b⟩ := f
        obtain ⟨_, e, a', b'⟩ := g; cases e
        simp only [Val.like, Bool.and_eq_true]
        exact ⟨iha a a', ihb b b'⟩
      · obtain ⟨rfl, rfl⟩ := g; simpa [Val.like] using f.shape
    | slot n j u =>
      simp only [Fits] at f
      obtain ⟨rfl, f⟩ := f
      cases x <;> simp [Fits] at g
      obtain ⟨rfl, g⟩ := g
      simp [Val.like, ihb f g]
    | own n u =>
      simp only [Fits] at f
      obtain ⟨e, f⟩ := f
      cases x <;> simp [Fits] at g
      obtain ⟨e', g⟩ := g
      rcases e with rfl | rfl <;> rcases e' with rfl | rfl <;> simp [Val.like, ihb f g]
    | _ => simp [Fits] at f
  | tag a b c v ih =>
    intro x f g; cases t <;> simp [Fits] at f
    cases x <;> simp [Fits] at g <;> simp_all [Val.like]
  | gap n u c =>
    intro x f g; cases t <;> simp only [Fits] at f
    obtain ⟨rfl, rfl⟩ := f; simpa [Val.like] using g.shape
  | _ => intro x f g; cases t <;> simp [Fits] at f <;> cases x <;> simp [Fits] at g <;> simp_all [Val.like]

/-- Each reference in it leads to something that was made. -/
theorem Fits.typed {G : Tys} {t : Ty} {v : Val} {m : Bool} {r : Addr} (f : Fits G v t) (h : v.has m r) : ∃ U u, G r.obj = some U ∧ U.sub r.way = some u := by
  fun_induction Fits G v t
  all_goals first
    | exact f.elim
    | (rename_i ih; exact ih f.2.2.2 h)
    | (rename_i iha ihb; exact h.elim (iha f.1) (ihb f.2))
    | exact h.elim
    | (obtain ⟨_, rfl⟩ := h; obtain ⟨_, U, g, s⟩ := f; exact ⟨U, _, g, s⟩)
    | (obtain ⟨_, j, l, rfl⟩ := h; obtain ⟨_, U, q, k, g, s, i, _⟩ := f
       exact ⟨U, _, g, by simp only [Addr.to, sub_append, s, Option.bind_some]; exact items_elem i (by omega)⟩)
    | (rename_i iha ihb; obtain ⟨m, rfl, a, b⟩ := f; exact h.elim (iha a) (ihb _ b))
    | (rename_i ih; exact ih f.2.2 h)
    | (rename_i ih; obtain ⟨rfl, f⟩ := f; exact h.elim (fun h => h.elim) (ih f))
    | (rename_i ih; obtain ⟨rfl | rfl, f⟩ := f <;> exact h.elim (fun h => h.elim) (ih f))

theorem Fits.plain {G : Tys} {t : Ty} {v : Val} {m : Bool} {r : Addr} (f : Fits G v t) (p : t.plain = true) : ¬ v.has m r := by
  induction v generalizing t with
  | pair a b iha ihb =>
    cases t <;> simp [Fits] at f <;> simp [Ty.plain] at p <;> simp only [Val.has, not_or]
    · exact ⟨iha f.1 p.1, ihb f.2 p.2⟩
    all_goals first
      | (obtain ⟨m, _, a, b⟩ := f; exact ⟨iha a p, ihb b (by simpa [Ty.plain] using p)⟩)
      | (obtain ⟨rfl, f⟩ := f; exact ⟨id, ihb f p⟩)
      | (obtain ⟨rfl | rfl, f⟩ := f <;> exact ⟨id, ihb f p⟩)
  | tag a b c v ih =>
    cases t <;> simp [Fits] at f; simp [Ty.plain] at p; simp only [Val.has]
    exact ih f.2.2 (by split <;> simp [p])
  | fn f t v ih =>
    cases t <;> simp [Fits] at f; simp [Ty.plain] at p
    exact ih f.2.2.2 (f.2.2.1 p)
  | _ => cases t <;> simp [Fits] at f <;> simp_all [Val.has, Ty.plain]

theorem Fits.flat {G : Tys} {t : Ty} {v : Val} {m : Bool} {r : Addr} (f : Fits G v t) (d : t.deep = false) (h : v.has m r) : FlatA G r := by
  induction v generalizing t with
  | pair a b iha ihb =>
    cases t <;> simp [Fits] at f <;> simp [Ty.deep] at d <;> simp only [Val.has] at h
    · rcases h with h | h
      · exact iha f.1 d.1 h
      · exact ihb f.2 d.2 h
    all_goals first
      | (obtain ⟨m, _, a, b⟩ := f
         rcases h with h | h
         · exact iha a d h
         · exact ihb b (by simpa [Ty.deep] using d) h)
      | (obtain ⟨rfl, f⟩ := f
         rcases h with h | h
         · exact h.elim
         · exact ihb f d h)
      | (obtain ⟨rfl | rfl, f⟩ := f <;>
         exact h.elim (fun h => h.elim) (ihb f d))
  | tag a b c v ih =>
    cases t <;> simp [Fits] at f; simp [Ty.deep] at d
    exact ih f.2.2 (by split <;> simp [d]) h
  | fn f t v ih => cases t <;> simp [Fits] at f; simp [Ty.deep] at d; exact absurd h (f.2.2.2.plain (f.2.2.1 d))
  | ref k a =>
    cases t <;> simp [Fits] at f; simp [Ty.deep] at d; simp [Val.has] at h; obtain ⟨_, rfl⟩ := h
    obtain ⟨_, U, a, b⟩ := f; exact ⟨U, _, a, b, d⟩
  | slice k a n =>
    cases t <;> simp [Fits] at f; simp [Ty.deep] at d; simp [Val.has] at h; obtain ⟨_, j, l, rfl⟩ := h
    obtain ⟨_, U, a, q, b, _, i, _⟩ := f
    exact ⟨U, _, a, by simp only [Addr.to, sub_append, b, Option.bind_some]; exact items_elem i (by omega), d⟩
  | _ => simp [Val.has] at h

/-- Nobody can write references by way of it. -/
theorem Fits.calm {G : Tys} {t : Ty} {v : Val} {m : Bool} {r : Addr} (f : Fits G v t) (d : t.stores = false) (h : v.has m r) : m = false ∨ FlatA G r := by
  induction v generalizing t with
  | pair a b iha ihb =>
    cases t <;> simp [Fits] at f <;> simp [Ty.stores] at d <;> simp only [Val.has] at h
    · rcases h with h | h
      · exact iha f.1 d.1 h
      · exact ihb f.2 d.2 h
    all_goals first
      | (obtain ⟨n, _, a, b⟩ := f
         rcases h with h | h
         · exact iha a d h
         · exact ihb b (by simpa [Ty.stores] using d) h)
      | (obtain ⟨rfl, f⟩ := f
         rcases h with h | h
         · exact h.elim
         · exact ihb f d h)
      | (obtain ⟨rfl | rfl, f⟩ := f <;>
         exact h.elim (fun h => h.elim) (ihb f d))
  | tag a b c v ih =>
    cases t <;> simp [Fits] at f; simp [Ty.stores] at d
    exact ih f.2.2 (by split <;> simp [d]) h
  | fn f t v ih => cases t <;> simp [Fits] at f; simp [Ty.stores] at d; exact absurd h (f.2.2.2.plain (f.2.2.1 d))
  | ref k a =>
    cases t <;> simp [Fits] at f; simp [Ty.stores] at d; simp [Val.has] at h; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨rfl, U, a, b⟩ := f
    cases m
    · exact .inl rfl
    · exact .inr ⟨U, _, a, b, d rfl⟩
  | slice k a n =>
    cases t <;> simp [Fits] at f; simp [Ty.stores] at d; simp [Val.has] at h; obtain ⟨rfl, j, l, rfl⟩ := h
    obtain ⟨rfl, U, a, q, b, _, i, _⟩ := f
    cases m
    · exact .inl rfl
    · exact .inr ⟨U, _, a, by simp only [Addr.to, sub_append, b, Option.bind_some]; exact items_elem i (by omega), d rfl⟩
  | _ => simp [Val.has] at h

/-- What can be copied has no `&mut` in it. -/
theorem Fits.copied {G : Tys} {t : Ty} {v : Val} {m : Bool} {r : Addr} (f : Fits G v t) (d : t.copy = true) (h : v.has m r) : m = false := by
  induction v generalizing t with
  | pair a b iha ihb =>
    cases t <;> simp [Fits] at f <;> simp [Ty.copy] at d <;> simp only [Val.has] at h
    · rcases h with h | h
      · exact iha f.1 d.1 h
      · exact ihb f.2 d.2 h
    all_goals first
      | (obtain ⟨n, _, a, b⟩ := f
         rcases h with h | h
         · exact iha a d h
         · exact ihb b (by simpa [Ty.copy] using d) h)
      | (obtain ⟨rfl, f⟩ := f
         rcases h with h | h
         · exact h.elim
         · exact ihb f d h)
      | (obtain ⟨rfl | rfl, f⟩ := f <;>
         exact h.elim (fun h => h.elim) (ihb f d))
  | tag a b c v ih =>
    cases t <;> simp [Fits] at f; simp [Ty.copy] at d
    exact ih f.2.2 (by split <;> simp [d]) h
  | fn f t v ih => cases t <;> simp [Fits] at f; simp [Ty.copy] at d; exact absurd h (f.2.2.2.plain (f.2.2.1 d))
  | ref k a => cases t <;> simp [Fits] at f; simp [Ty.copy] at d; simp [Val.has] at h; rw [h.1, f.1, d]
  | slice k a n => cases t <;> simp [Fits] at f; simp [Ty.copy] at d; simp [Val.has] at h; rw [h.1, f.1, d]
  | _ => simp [Val.has] at h

/-! ## Numbers -/

theorem wrap_in (s : Bool) (b : Nat) (n : Int) : InRange s b (wrap s b n) := by
  have h : (0 : Int) < 2 ^ b := Int.pow_pos (by decide)
  have := Int.emod_nonneg (n + half s b) (Int.ne_of_gt h)
  have := Int.emod_lt_of_pos (n + half s b) h
  unfold InRange wrap; omega

theorem eval_fits {G : Tys} (s : Bool) (b : Nat) (o : Op) (x y : Int) : Fits G (.num (o.eval s b x y)) (if o.isCmp then .bool else .int s b) := by
  cases o <;> simp [Op.isCmp, Op.eval, Fits, wrap_in] <;> simp only [Op.raw] <;> split <;> simp

/-! ## First values -/

theorem rep_ok {G : Tys} {t : Ty} {f : Nat → Val × Nat} {q : Val → Prop} (hu : q .unit) (hp : ∀ a b, q a → q b → q (.pair a b))
    (h : ∀ k, Fits G (f k).1 t ∧ q (f k).1) : ∀ n k, Fits G (rep f n k).1 (.arr n t) ∧ q (rep f n k).1
  | 0, k => by simp [rep, Fits, hu]
  | n + 1, k => by
    have a := h k
    have b := rep_ok hu hp h n (f k).2
    simp only [rep, Fits]
    exact ⟨⟨n, rfl, a.1, b.1⟩, hp _ _ a.2 b.2⟩

theorem startV_ok {G : Tys} (inp : Nat → Int) : ∀ (t : Ty) (k : Nat), t.starts = true →
    Fits G (startV inp t k).1 t ∧ (startV inp t k).1.full = true ∧ ∀ m r, ¬ (startV inp t k).1.has m r := by
  intro t
  induction t with
  | int s b => intro k _; simp [startV, Fits, Val.full, Val.has, wrap_in]
  | bool => intro k _; simp [startV, Fits, Val.full, Val.has]
  | unit => intro k _; simp [startV, Fits, Val.full, Val.has]
  | pair a b iha ihb =>
    intro k h; simp [Ty.starts] at h
    have x := iha k h.1; have y := ihb (startV inp a k).2 h.2
    simp only [startV, Fits, Val.full, Val.has, Bool.and_eq_true, not_or]
    exact ⟨⟨x.1, y.1⟩, ⟨x.2.1, y.2.1⟩, fun m r => ⟨x.2.2 m r, y.2.2 m r⟩⟩
  | arr n t ih =>
    intro k h; simp [Ty.starts] at h
    have := rep_ok (G := G) (t := t) (f := startV inp t) (q := fun v => v.full = true ∧ ∀ m r, ¬ v.has m r) (by simp [Val.full, Val.has])
      (by intro a b x y; simp only [Val.full, Val.has, Bool.and_eq_true, not_or]; exact ⟨⟨x.1, y.1⟩, fun m r => ⟨x.2 m r, y.2 m r⟩⟩)
      (fun k => ih k h) n k
    simpa [startV] using this
  | list n t => intro k _; simp [startV, Fits, Val.full, Val.has]
  | alt a b iha _ =>
    intro k h; simp [Ty.starts] at h
    have x := iha k h
    simp only [startV, Fits, Val.full, Val.has]
    exact ⟨⟨trivial, trivial, x.1⟩, x.2⟩
  | ref m t => intro k h; simp [Ty.starts] at h
  | slice m t => intro k _; simp [startV, Fits, Val.full, Val.has]
  | node n => intro k h; simp [Ty.starts] at h
  | slot n j t => intro k h; simp [Ty.starts] at h
  | own n t => intro k h; simp [Ty.starts] at h
  | fn b n => intro k h; simp [Ty.starts] at h

theorem junkV_ok {G : Tys} : ∀ (t : Ty), Fits G (junkV t) t := by
  intro t
  induction t with
  | pair a b iha ihb => simp [junkV, Fits, iha, ihb]
  | arr n t ih =>
    have := rep_ok (G := G) (t := t) (f := fun k => (junkV t, k)) (q := fun _ => True) trivial (fun _ _ _ _ => trivial) (fun k => ⟨ih, trivial⟩) n 0
    simpa [junkV] using this.1
  | slot n j t ih => exact ⟨rfl, ih⟩
  | own n t ih => exact ⟨.inr rfl, ih⟩
  | _ => simp [junkV, Fits]

/-! ## Other variants than the one that is there -/

theorem nums_ok {t : Ty} (h : t.nums = true) : t.starts = true ∧ t.plain = true := by
  induction t <;> simp_all [Ty.nums, Ty.starts, Ty.plain]

theorem nums_sub {t u : Ty} {w : List Bool} (h : t.nums = true) (k : t.sub w = some u) : u.nums = true ∧ t.still w = true := by
  fun_induction Ty.sub t w <;> simp_all [Ty.nums, Ty.still]

theorem loose_sub {t u : Ty} {w : List Bool} (h : t.loose = true ∨ t.nums = true) (k : t.sub w = some u) : u.loose = true ∨ u.nums = true := by
  fun_induction Ty.sub t w <;> simp_all [Ty.nums, Ty.loose]

/-- In whatever variant the way ends: what it leads to are integers. -/
theorem lax_ty {G : Tys} {t u q : Ty} {w : List Bool} : ∀ {v : Val}, Fits G v t → t.sub w = some u → v.lax w = some q → q = u ∧ u.nums = true := by
  fun_induction Ty.sub t w <;> intro v f h g
  · simp [Val.lax] at g
  all_goals try (simp at h; done)
  all_goals
    rename_i ih
    cases v <;> simp [Fits] at f
    all_goals first
      | (simp only [Val.lax] at g; first | exact ih f.1 h g | exact ih f.2 h g)
      | (obtain ⟨rfl, rfl, f⟩ := f
         simp only [Val.lax] at g
         split at g
         · rename_i e; subst e; exact ih (by simpa using f) h g
         · split at g
           · simp only [Ty.sub, h, Option.filter_some] at g
             split at g <;> simp at g
             subst g; exact ⟨rfl, ‹_›⟩
           · simp at g)
      | (obtain ⟨rfl, rfl⟩ := f
         simp only [Val.lax] at g
         split at g
         · simp only [Ty.sub, h, Option.filter_some] at g
           split at g <;> simp at g
           subst g; exact ⟨rfl, ‹_›⟩
         · simp at g)
      | (simp [Val.lax] at g; done)

theorem blur_ok {G : Tys} (inp : Nat → Int) {v : Val} : ∀ {t : Ty}, Fits G v t → t.loose = true →
    Fits G (v.blur inp) t ∧ (v.full = true → (v.blur inp).full = true) ∧ ∀ m r, (v.blur inp).has m r → v.has m r := by
  induction v with
  | tag a b c v ih =>
    intro t f l
    cases t <;> simp [Fits] at f
    obtain ⟨rfl, rfl, f⟩ := f
    simp only [Ty.loose, Bool.and_eq_true] at l
    cases c
    · have := startV_ok (G := G) inp a 0 (nums_ok l.1).1
      simp only [Val.blur, Fits, Val.full, Val.has]
      exact ⟨⟨trivial, trivial, this.1⟩, fun _ => this.2.1, fun m r k => absurd k (this.2.2 m r)⟩
    · have := ih (by simpa using f) l.2
      simp only [Val.blur, Fits, Val.full, Val.has]
      exact ⟨⟨trivial, trivial, by simpa using this.1⟩, this.2⟩
  | _ => intro t f _; exact ⟨f, id, fun _ _ => id⟩

/-- A number written into another variant than the one that is there: all is as it was, but for numbers. -/
theorem smudge_ok {G : Tys} (inp : Nat → Int) {q : Ty} {v : Val} : ∀ {t : Ty} {w : List Bool}, Fits G v t → v.lax w = some q →
    Fits G (v.smudge inp w) t ∧ (v.full = true → (v.smudge inp w).full = true) ∧ ∀ m r, (v.smudge inp w).has m r → v.has m r := by
  induction v with
  | pair a b iha ihb =>
    intro t w f g
    by_cases sl : ∃ n j q, t = .slot n j q
    · obtain ⟨n, j, q, rfl⟩ := sl
      obtain ⟨rfl, f⟩ := f
      rcases w with _ | ⟨_ | _, w⟩ <;> simp only [Val.lax] at g
      · simp at g
      · cases w <;> simp [Val.lax] at g
      · obtain ⟨x, y, z⟩ := ihb f g
        exact ⟨⟨rfl, x⟩, fun l => by simp only [Val.smudge, Val.full, Bool.and_eq_true] at l ⊢; exact ⟨l.1, y l.2⟩, fun m r => Or.imp id (z m r)⟩
    by_cases so : ∃ n q, t = .own n q
    · obtain ⟨n, q, rfl⟩ := so
      obtain ⟨e, f⟩ := f
      rcases w with _ | ⟨_ | _, w⟩ <;> simp only [Val.lax] at g
      · simp at g
      · rcases e with rfl | rfl <;> cases w <;> simp [Val.lax] at g
      · obtain ⟨x, y, z⟩ := ihb f g
        exact ⟨⟨e, x⟩, fun l => by simp only [Val.smudge, Val.full, Bool.and_eq_true] at l ⊢; exact ⟨l.1, y l.2⟩, fun m r => Or.imp id (z m r)⟩
    have both : ∃ s u, Fits G a s ∧ Fits G b u ∧ ∀ x y, Fits G x s → Fits G y u → Fits G (.pair x y) t := by
      cases t <;> simp [Fits] at f
      · exact ⟨_, _, f.1, f.2, fun x y h k => ⟨h, k⟩⟩
      all_goals first
        | (obtain ⟨n, e, h, k⟩ := f; exact ⟨_, _, h, k, fun x y h k => ⟨n, e, h, k⟩⟩)
        | exact absurd ⟨_, _, _, rfl⟩ sl
        | exact absurd ⟨_, _, rfl⟩ so
    obtain ⟨s, u, fa, fb, mk⟩ := both
    rcases w with _ | ⟨_ | _, w⟩ <;> simp only [Val.lax] at g
    · simp at g
    · obtain ⟨x, y, z⟩ := iha fa g
      simp only [Val.smudge, Val.full, Val.has, Bool.and_eq_true]
      exact ⟨mk _ _ x fb, fun l => ⟨y l.1, l.2⟩, fun m r => Or.imp (z m r) id⟩
    · obtain ⟨x, y, z⟩ := ihb fb g
      simp only [Val.smudge, Val.full, Val.has, Bool.and_eq_true]
      exact ⟨mk _ _ fa x, fun l => ⟨l.1, y l.2⟩, fun m r => Or.imp id (z m r)⟩
  | tag a b c v ih =>
    intro t w f g
    rcases w with _ | ⟨d, w⟩ <;> simp only [Val.lax] at g
    · simp at g
    · cases t <;> simp [Fits] at f
      obtain ⟨rfl, rfl, f⟩ := f
      split at g
      · rename_i e
        obtain ⟨x, y, z⟩ := ih f g
        simp only [Val.smudge, e, ite_true, Fits, Val.full, Val.has]
        exact ⟨⟨trivial, trivial, x⟩, y, z⟩
      · rename_i e
        split at g
        · rename_i l
          simp only [Val.smudge, e, ite_false]
          exact blur_ok inp (t := .alt a b) ⟨rfl, rfl, f⟩ l
        · simp at g
  | gap n u c => intro t w f _; cases w <;> exact ⟨f, id, fun _ _ => id⟩
  | _ => intro t w _ g; cases w <;> simp [Val.lax] at g

/-- One can look there: it is there, or all is integers. -/
def Val.goes (v : Val) (w : List Bool) : Prop := (∃ x, v.get w = some x) ∨ ∃ q, v.lax w = some q

theorem goes_nil (v : Val) : v.goes [] := .inl ⟨v, by simp [Val.get]⟩
theorem goes_fst {a b : Val} {w : List Bool} : (Val.pair a b).goes (false :: w) ↔ a.goes w := by simp [Val.goes, Val.get, Val.lax]
theorem goes_snd {a b : Val} {w : List Bool} : (Val.pair a b).goes (true :: w) ↔ b.goes w := by simp [Val.goes, Val.get, Val.lax]
theorem goes_in {a b : Ty} {c : Bool} {v : Val} {w : List Bool} : (Val.tag a b c v).goes (c :: w) ↔ v.goes w := by simp [Val.goes, Val.get, Val.lax]
theorem goes_out {a b : Ty} {c d : Bool} {v : Val} {w : List Bool} (h : d ≠ c) :
    (Val.tag a b c v).goes (d :: w) ↔ (Ty.alt a b).loose = true ∧ ∃ q, (Ty.alt a b).sub (d :: w) = some q ∧ q.nums = true := by
  simp only [Val.goes, Val.get, Val.lax, h, ite_false]
  split <;> simp_all [Option.filter_eq_some_iff]

theorem goes_gap {n : Nat} {t : Ty} {c d : Bool} {w : List Bool} :
    (Val.gap n t c).goes (d :: w) ↔ t.nums = true ∧ ∃ q, (Ty.list n t).sub (d :: w) = some q ∧ q.nums = true := by
  simp only [Val.goes, Val.get, Val.lax]
  split <;> simp_all [Option.filter_eq_some_iff]

/-- Among integers every way goes. -/
theorem goes_loose {G : Tys} {u : Ty} (un : u.nums = true) {v : Val} : ∀ {t : Ty} {w : List Bool}, Fits G v t → v.full = true → t.loose = true ∨ t.nums = true → t.sub w = some u → v.goes w := by
  induction v with
  | tag a b c v ih =>
    intro t w f l h k
    cases t <;> simp [Fits] at f
    obtain ⟨rfl, rfl, f⟩ := f
    simp only [Ty.nums, Bool.false_eq_true, or_false] at h
    rcases w with _ | ⟨d, w⟩
    · exact goes_nil _
    · by_cases e : d = c
      · subst e
        refine goes_in.2 (ih f l ?_ ?_)
        · simp only [Ty.loose, Bool.and_eq_true] at h
          cases d <;> simp [h]
        · cases d <;> simpa [Ty.sub] using k
      · exact (goes_out e).2 ⟨h, u, k, un⟩
  | _ =>
    intro t w f l h k
    have n : t.nums = true := by
      rcases h with h | h
      · cases t <;> simp [Ty.loose] at h
        · rfl
        · simp_all [Fits, Val.full]
      · exact h
    obtain ⟨x, g, _⟩ := f.get (nums_sub n k).2 k
    exact .inl ⟨x, g⟩

theorem goes_list {G : Tys} {t u : Ty} (tn : t.nums = true) (un : u.nums = true) {v : Val} :
    ∀ {n : Nat} {w : List Bool}, Fits G v (.list n t) → v.full = true → (Ty.list n t).sub w = some u → v.goes w := by
  induction v with
  | pair a b iha ihb =>
    intro n w f l k
    simp only [Fits] at f
    obtain ⟨m, rfl, fa, fb⟩ := f
    simp only [Val.full, Bool.and_eq_true] at l
    rcases w with _ | ⟨_ | _, w⟩
    · exact goes_nil _
    · obtain ⟨x, g, _⟩ := fa.get (nums_sub tn k).2 k
      exact goes_fst.2 (.inl ⟨x, g⟩)
    · exact goes_snd.2 (ihb fb l.2 k)
  | gap n q c =>
    intro m w f _ k
    obtain ⟨rfl, rfl⟩ := f
    rcases w with _ | ⟨d, w⟩
    · exact goes_nil _
    · exact goes_gap.2 ⟨tn, u, k, un⟩
  | _ => intro n w f; simp [Fits] at f

theorem goes_solid {G : Tys} {t u : Ty} {w : List Bool} : ∀ {v : Val}, Fits G v t → v.full = true → t.solid w = true → t.sub w = some u → v.goes w := by
  fun_induction Ty.solid t w <;> intro v f l s h
  · exact goes_nil _
  all_goals try (simp at s; done)
  all_goals first
    | (simp only [Bool.and_eq_true, h, Option.any_some] at s
       first | exact goes_loose s.2 f l (.inl s.1) h | exact goes_list s.1 s.2 f l h)
    | (rename_i ih
       cases v <;> simp [Fits] at f <;> simp [Val.full] at l
       first
         | exact goes_fst.2 (ih f.1 l.1 s (by simpa [Ty.sub] using h))
         | exact goes_snd.2 (ih f.2 l.2 s (by simpa [Ty.sub] using h)))

/-- Where one can look, one can look at each part, as long as there is no enum on the way. -/
theorem goes_still {G : Tys} {t u q : Ty} {w w' : List Bool} : ∀ {v : Val}, Fits G v t → t.sub w = some u → v.goes w → u.still w' = true → u.sub w' = some q → v.goes (w ++ w') := by
  fun_induction Ty.sub t w <;> intro v f h g s k
  · simp at h; subst h; obtain ⟨x, e, _⟩ := f.get s k; exact .inl ⟨x, e⟩
  all_goals try (simp at h; done)
  all_goals
    rename_i ih
    cases v <;> simp [Fits] at f
    all_goals first
      | exact goes_fst.2 (ih f.1 h (goes_fst.1 g) s k)
      | exact goes_snd.2 (ih f.2 h (goes_snd.1 g) s k)
      | (obtain ⟨rfl, rfl⟩ := f
         obtain ⟨l, x, e, n⟩ := goes_gap.1 g
         simp only [Ty.sub, h, Option.some.injEq] at e; subst e
         exact goes_gap.2 ⟨l, q, by simp [Ty.sub, sub_append, h, k], (nums_sub n k).1⟩)
      | (rcases g with ⟨_, g⟩ | ⟨_, g⟩ <;> simp [Val.get, Val.lax] at g; done)
      | (rename_i a b c v
         obtain ⟨rfl, rfl, f⟩ := f
         simp only [List.cons_append]
         cases c
         all_goals first
           | exact goes_in.2 (ih (by simpa using f) h (goes_in.1 g) s k)
           | (obtain ⟨l, x, e, n⟩ := (goes_out (by simp)).1 g
              simp only [Ty.sub, h, Option.some.injEq] at e; subst e
              exact (goes_out (by simp)).2 ⟨l, q, by simp [Ty.sub, sub_append, h, k], (nums_sub n k).1⟩))

/-- As long as no enum that matters is on the way, if all has a value. -/
theorem goes_part {G : Tys} {t u q : Ty} {w w' : List Bool} : ∀ {v : Val}, Fits G v t → v.full = true → t.sub w = some u → v.goes w → u.solid w' = true → u.sub w' = some q → v.goes (w ++ w') := by
  fun_induction Ty.sub t w <;> intro v f l h g s k
  · simp at h; subst h; exact goes_solid f l s k
  all_goals try (simp at h; done)
  all_goals
    rename_i ih
    cases v <;> simp [Fits] at f <;> simp [Val.full] at l
    all_goals first
      | exact goes_fst.2 (ih f.1 l.1 h (goes_fst.1 g) s k)
      | exact goes_snd.2 (ih f.2 l.2 h (goes_snd.1 g) s k)
      | (obtain ⟨rfl, rfl⟩ := f
         obtain ⟨l, x, e, n⟩ := goes_gap.1 g
         simp only [Ty.sub, h, Option.some.injEq] at e; subst e
         exact goes_gap.2 ⟨l, q, by simp [Ty.sub, sub_append, h, k], (nums_sub n k).1⟩)
      | (rename_i a b c v
         obtain ⟨rfl, rfl, f⟩ := f
         simp only [List.cons_append]
         cases c
         all_goals first
           | exact goes_in.2 (ih (by simpa using f) l h (goes_in.1 g) s k)
           | (obtain ⟨l, x, e, n⟩ := (goes_out (by simp)).1 g
              simp only [Ty.sub, h, Option.some.injEq] at e; subst e
              exact (goes_out (by simp)).2 ⟨l, q, by simp [Ty.sub, sub_append, h, k], (nums_sub n k).1⟩))

/-- Another value was put at `w`: who looked elsewhere still can, and who looked into it if no other variant matters there. -/
theorem set_goes {G : Tys} {t u q : Ty} {w : List Bool} {x y : Val} (fx : Fits G x u) (lx : x.full = true) : ∀ {v v' : Val} {r : List Bool}, Fits G v t → t.sub w = some u →
    v.get w = some y → v.set w x = some v' → t.sub r = some q → v.goes r → (∀ r', r = w ++ r' → u.solid r' = true) → v'.goes r := by
  fun_induction Ty.sub t w <;> intro v v' r f h g s ty go sol
  · simp at h; subst h
    simp [Val.set] at s; subst s
    exact goes_solid fx lx (sol r rfl) ty
  all_goals try (simp at h; done)
  all_goals
    rename_i ih
    rcases r with _ | ⟨d, r⟩
    · exact goes_nil _
    cases v <;> simp [Fits] at f
    all_goals first
      | (simp only [Val.get] at g
         simp only [Val.set, Option.map_eq_some_iff] at s
         obtain ⟨z, s, rfl⟩ := s
         cases d <;> first
           | exact goes_fst.2 (ih f.1 h g s (by simpa [Ty.sub] using ty) (goes_fst.1 go) fun r' e => sol r' (by simp [e]))
           | exact goes_snd.2 (ih f.2 h g s (by simpa [Ty.sub] using ty) (goes_snd.1 go) fun r' e => sol r' (by simp [e]))
           | exact goes_fst.2 (goes_fst.1 go)
           | exact goes_snd.2 (goes_snd.1 go))
      | (rename_i a b c v
         obtain ⟨rfl, rfl, f⟩ := f
         cases c <;> simp [Val.get] at g
         simp only [Val.set, ite_true, Option.map_eq_some_iff] at s
         obtain ⟨z, s, rfl⟩ := s
         cases d <;> first
           | exact goes_in.2 (ih (by simpa using f) h g s (by simpa [Ty.sub] using ty) (goes_in.1 go) fun r' e => sol r' (by simp [e]))
           | exact (goes_out (by simp)).2 ((goes_out (by simp)).1 go))
      | (simp [Val.get] at g; done)

theorem blur_goes {G : Tys} (inp : Nat → Int) {q : Ty} {v : Val} : ∀ {t : Ty} {r : List Bool}, Fits G v t → t.loose = true → t.sub r = some q → v.goes r → (v.blur inp).goes r := by
  induction v with
  | tag a b c v ih =>
    intro t r f l k g
    cases t <;> simp [Fits] at f
    obtain ⟨rfl, rfl, f⟩ := f
    have l' := l
    simp only [Ty.loose, Bool.and_eq_true] at l'
    rcases r with _ | ⟨d, r⟩
    · exact goes_nil _
    cases c <;> simp only [Val.blur] <;> cases d
    · have := startV_ok (G := G) inp a 0 (nums_ok l'.1).1
      obtain ⟨x, e, _⟩ := this.1.get (nums_sub l'.1 (by simpa [Ty.sub] using k)).2 (by simpa [Ty.sub] using k)
      exact goes_in.2 (.inl ⟨x, e⟩)
    · exact (goes_out (by simp)).2 ((goes_out (by simp)).1 g)
    · exact (goes_out (by simp)).2 ((goes_out (by simp)).1 g)
    · exact goes_in.2 (ih (by simpa using f) l'.2 (by simpa [Ty.sub] using k) (goes_in.1 g))
  | _ => intro t r _ _ _ g; exact g

theorem smudge_goes {G : Tys} (inp : Nat → Int) {q z : Ty} {v : Val} : ∀ {t : Ty} {w r : List Bool}, Fits G v t → v.lax w = some z → t.sub r = some q → v.goes r → (v.smudge inp w).goes r := by
  induction v with
  | pair a b iha ihb =>
    intro t w r f g k go
    rcases r with _ | ⟨d, r⟩
    · exact goes_nil _
    rcases w with _ | ⟨e, w⟩
    · simp [Val.lax] at g
    by_cases sl : ∃ n j q, t = .slot n j q
    · obtain ⟨n, j, q, rfl⟩ := sl
      obtain ⟨rfl, f⟩ := f
      cases e <;> simp only [Val.lax] at g
      · cases w <;> simp [Val.lax] at g
      · cases d
        · simp [Ty.sub] at k
        · exact goes_snd.2 (ihb f g k (goes_snd.1 go))
    by_cases so : ∃ n q, t = .own n q
    · obtain ⟨n, q, rfl⟩ := so
      obtain ⟨e', f⟩ := f
      cases e <;> simp only [Val.lax] at g
      · rcases e' with rfl | rfl <;> cases w <;> simp [Val.lax] at g
      · cases d
        · simp [Ty.sub] at k
        · exact goes_snd.2 (ihb f g k (goes_snd.1 go))
    have both : ∃ s u, Fits G a s ∧ Fits G b u ∧ (d = false → s.sub r = some q) ∧ (d = true → u.sub r = some q) := by
      cases t <;> simp [Fits] at f
      · exact ⟨_, _, f.1, f.2, fun e => by subst e; simpa [Ty.sub] using k, fun e => by subst e; simpa [Ty.sub] using k⟩
      all_goals try exact absurd ⟨_, _, _, rfl⟩ sl
      all_goals try exact absurd ⟨_, _, rfl⟩ so
      all_goals obtain ⟨n, rfl, h, k'⟩ := f; exact ⟨_, _, h, k', fun e => by subst e; simpa [Ty.sub] using k, fun e => by subst e; simpa [Ty.sub] using k⟩
    obtain ⟨s, u, fa, fb, ka, kb⟩ := both
    cases e <;> cases d <;> simp only [Val.smudge] <;> simp only [Val.lax] at g
    · exact goes_fst.2 (iha fa g (ka rfl) (goes_fst.1 go))
    · exact goes_snd.2 (goes_snd.1 go)
    · exact goes_fst.2 (goes_fst.1 go)
    · exact goes_snd.2 (ihb fb g (kb rfl) (goes_snd.1 go))
  | tag a b c v ih =>
    intro t w r f g k go
    have f' := f
    cases t <;> simp [Fits] at f
    obtain ⟨rfl, rfl, f⟩ := f
    rcases w with _ | ⟨e, w⟩ <;> simp only [Val.lax] at g
    · simp at g
    split at g
    · rename_i ec
      subst ec
      simp only [Val.smudge, ite_true]
      rcases r with _ | ⟨d, r⟩
      · exact goes_nil _
      by_cases dc : d = e
      · subst dc; exact goes_in.2 (ih f g (by cases d <;> simpa [Ty.sub] using k) (goes_in.1 go))
      · exact (goes_out dc).2 ((goes_out dc).1 go)
    · rename_i ec
      split at g
      · simp only [Val.smudge, ec, ite_false]; exact blur_goes inp f' ‹_› k go
      · simp at g
  | gap n u c => intro t w r _ _ _ go; cases w <;> exact go
  | _ => intro t w r _ g; cases w <;> simp [Val.lax] at g

/-! ## Ways that stay -/

/-- Behind a way that stays one comes again to where one could go on: this is how a reference is made by way of another. -/
theorem solid_append {t u q : Ty} {v w : List Bool} (h : t.solid v = true) (k : t.sub v = some u) (s : u.solid w = true) (e : u.sub w = some q) : t.solid (v ++ w) = true := by
  fun_induction Ty.solid t v
  · simp [Ty.sub] at k; subst k; exact s
  all_goals try (simp at h; done)
  all_goals first
    | (simp only [Bool.and_eq_true, k, Option.any_some] at h
       simp only [List.cons_append, Ty.solid, h.1, Bool.true_and]
       rw [← List.cons_append, sub_append, k]
       simp [e, (nums_sub h.2 e).1])
    | (rename_i ih
       simp only [List.cons_append, Ty.solid]
       exact ih h (by simpa [Ty.sub] using k))

theorem list_sub {t u : Ty} (h : t.nums = true) : ∀ {n : Nat} {w : List Bool}, (Ty.list n t).sub w = some u → u.nums = true ∨ ∃ k, u = .list k t
  | n, [], k => by simp [Ty.sub] at k; exact .inr ⟨n, k.symm⟩
  | n + 1, false :: w, k => .inl (nums_sub h (by simpa [Ty.sub] using k)).1
  | n + 1, true :: w, k => list_sub h (n := n) (w := w) (by simpa [Ty.sub] using k)
  | 0, _ :: _, k => by simp [Ty.sub] at k

/-- And the rest of such a way is one. -/
theorem solid_tail {t u q : Ty} {v w : List Bool} (h : t.solid (v ++ w) = true) (k : t.sub v = some u) (e : u.sub w = some q) : u.solid w = true := by
  fun_induction Ty.solid t v
  · simp [Ty.sub] at k; subst k; exact h
  iterate 6
    · rename_i ih
      simp only [List.cons_append, Ty.solid] at h
      exact ih h (by simpa [Ty.sub] using k)
  · simp only [List.cons_append, Ty.solid, Bool.and_eq_true] at h
    rw [← List.cons_append, sub_append, k] at h
    simp only [Option.bind_some, e, Option.any_some] at h
    rcases loose_sub (.inl h.1) k with l | l
    · cases u <;> simp [Ty.loose] at l <;> rcases w with _ | ⟨_, w⟩ <;> simp [Ty.solid, Ty.sub] at e ⊢
      all_goals simp [Ty.loose, l, Ty.sub, e, h.2]
    · exact still_solid (nums_sub l e).2
  · simp only [List.cons_append, Ty.solid, Bool.and_eq_true] at h
    rw [← List.cons_append, sub_append, k] at h
    simp only [Option.bind_some, e, Option.any_some] at h
    rcases list_sub h.1 k with l | ⟨_, rfl⟩
    · exact still_solid (nums_sub l e).2
    · rcases w with _ | ⟨_, w⟩ <;> simp [Ty.solid, e, h.1, h.2]
  · unfold Ty.sub at k; split at k <;> simp_all
    rename_i x; first | exact (x _ _ _ _ rfl rfl rfl rfl).elim | (rename_i x _; exact (x _ _ _ _ rfl rfl rfl rfl).elim) | exact (x _ _ _ rfl rfl rfl).elim

theorem get_append (v : Val) (a b : List Bool) : v.get (a ++ b) = (v.get a).bind (·.get b) := by
  fun_induction Val.get v a
  all_goals try (simp [Val.get, *]; done)

/-- What a list is: so many elements are there, and where it ends there is the room that is left. -/
theorem list_ok {G : Tys} {t : Ty} {v : Val} : ∀ {k : Nat}, Fits G v (.list k t) → ∃ c n, v.list = some (c, n, t) ∧ c + n = k
    ∧ (∀ i, i < c → ∃ x, v.get (elem i) = some x ∧ Fits G x t) ∧ ∃ b, v.get (List.replicate c true) = some (.gap n t b) := by
  induction v with
  | pair a b iha ihb =>
    intro k f
    simp only [Fits] at f
    obtain ⟨m, rfl, fa, fb⟩ := f
    obtain ⟨c, n, e, s, el, b', z⟩ := ihb fb
    refine ⟨c + 1, n, by simp [Val.list, e], by omega, fun i h => ?_, b', by simpa [List.replicate_succ, Val.get] using z⟩
    cases i with
    | zero => exact ⟨a, by simp [elem, Val.get], fa⟩
    | succ i => simpa [elem, List.replicate_succ, Val.get] using el i (by omega)
  | gap n u b =>
    intro k f
    obtain ⟨rfl, rfl⟩ := f
    exact ⟨0, n, rfl, by omega, fun i h => absurd h (by omega), b, by simp [Val.get]⟩
  | _ => intro k f; simp [Fits] at f

/-! ## What a closure has -/

theorem parts_has : ∀ {v w : Val} {i : Nat} {m : Bool} {r : Addr}, v.parts[i]? = some w → w.has m r → v.has m r := by
  intro v
  induction v with
  | pair a b _ ih =>
    intro w i m r e h
    cases i with
    | zero => simp [Val.parts] at e; subst e; exact .inl h
    | succ i => simp only [Val.parts, List.getElem?_cons_succ] at e; exact .inr (ih e h)
  | _ => intro w i m r e; simp [Val.parts] at e

/-- Its parts are values of the parts of the type, and of each it is known what the references in it can be. -/
theorem parts_fits {G : Tys} : ∀ {t : Ty} {v : Val}, t.caught = true → Fits G v t → v.full = true → v.parts.length = t.parts.length ∧
    ∀ (i : Nat) (w : Val), v.parts[i]? = some w → ∃ u, t.parts[i]? = some u ∧ Fits G w u ∧ w.full = true ∧ (u.isFn || u.isView || !u.stores) = true := by
  intro t
  induction t with
  | pair a b _ ih =>
    intro v h f l
    cases v <;> simp only [Fits] at f
    rename_i x y
    simp only [Ty.caught, Bool.and_eq_true] at h
    simp only [Val.full, Bool.and_eq_true] at l
    obtain ⟨len, get⟩ := ih h.2 f.2 l.2
    refine ⟨by simp [Val.parts, Ty.parts, len], fun i w e => ?_⟩
    cases i with
    | zero => simp [Val.parts] at e; subst e; exact ⟨a, by simp [Ty.parts], f.1, l.1, h.1⟩
    | succ i => simp only [Val.parts, List.getElem?_cons_succ] at e; simpa [Ty.parts] using get i w e
  | unit => intro v _ f _; cases v <;> simp only [Fits] at f; exact ⟨rfl, fun i w e => by simp [Val.parts] at e⟩
  | _ => intro v h; simp [Ty.caught] at h

/-- All references in a reference or a slice lead to one object, and by one way. -/
theorem Fits.single {G : Tys} {u : Ty} {w : Val} {m k : Bool} {a c : Addr} (f : Fits G w u) (h : u.isView = true) (x : w.has m a) (y : w.has k c) : m = k ∧ a.obj = c.obj := by
  cases u <;> simp [Ty.isView] at h <;> cases w <;> simp only [Fits] at f <;> simp only [Val.has] at x y
  · exact ⟨x.1.trans y.1.symm, by rw [x.2, y.2]⟩
  · obtain ⟨rfl, i, _, rfl⟩ := x; obtain ⟨rfl, j, _, rfl⟩ := y; exact ⟨rfl, rfl⟩

/-! ## What has an owner -/

theorem copy_owns {t : Ty} (h : t.copy = true) : t.owns = false := by
  induction t <;> simp_all [Ty.copy, Ty.owns]

/-- What stays when it is taken has no owner. -/
theorem again_owns {t : Ty} (h : t.again = true) : t.owns = false := by
  simp only [Ty.again, Bool.or_eq_true] at h
  rcases h with h | h
  · exact copy_owns h
  · cases t <;> simp_all [Ty.owns, Ty.isFn]

theorem nums_owns {t : Ty} (h : t.nums = true) : t.owns = false := by
  induction t <;> simp_all [Ty.nums, Ty.owns]

theorem plain_stores {t : Ty} (h : t.plain = true) : t.stores = false := by
  induction t <;> simp_all [Ty.plain, Ty.stores]

/-- There is nothing with an owner where the type has none. -/
theorem Fits.owns {G : Tys} {t : Ty} {v : Val} (f : Fits G v t) (h : t.owns = false) : v.owns = false := by
  fun_induction Fits G v t
  all_goals first
    | exact f.elim
    | rfl
    | (rename_i ih; exact ih f.2.2.2 f.2.1)
    | (rename_i iha ihb; simp [Ty.owns] at h; simp [Val.owns, iha f.1 h.1, ihb f.2 h.2])
    | (rename_i iha ihb; obtain ⟨m, rfl, a, b⟩ := f; simp only [Ty.owns] at h; simp [Val.owns, iha a h, ihb m b (by simpa [Ty.owns] using h)])
    | (simp [Ty.owns] at h; done)
    | (rename_i ih; obtain ⟨rfl, f⟩ := f; simp only [Ty.owns] at h; simp [Val.owns, ih f h])
    | (rename_i ih; obtain ⟨rfl, rfl, f⟩ := f; simp only [Ty.owns, Bool.or_eq_false_iff] at h; exact ih f (by split <;> simp [h.1, h.2]))

theorem rep_owns {f : Nat → Val × Nat} (h : ∀ k, (f k).1.owns = false) : ∀ n k, (rep f n k).1.owns = false
  | 0, k => rfl
  | n + 1, k => by simp [rep, Val.owns, h k, rep_owns h n (f k).2]

theorem startV_owns (inp : Nat → Int) : ∀ (t : Ty) (k : Nat), (startV inp t k).1.owns = false := by
  intro t
  induction t with
  | pair a b iha ihb => intro k; simp [startV, Val.owns, iha, ihb]
  | arr n t ih => intro k; exact rep_owns ih n k
  | alt a b iha _ => intro k; simp [startV, Val.owns, iha]
  | _ => intro k; rfl

theorem junkV_owns : ∀ (t : Ty), (junkV t).owns = false := by
  intro t
  induction t with
  | pair a b iha ihb => simp [junkV, Val.owns, iha, ihb]
  | arr n t ih => exact rep_owns (fun _ => ih) n 0
  | slot n j t ih => simp [junkV, Val.owns, ih]
  | own n t ih => simp [junkV, Val.owns, ih]
  | _ => rfl

theorem get_owns {v x : Val} {w : List Bool} (h : v.get w = some x) (k : v.owns = false) : x.owns = false := by
  fun_induction Val.get v w <;> simp_all [Val.owns]

theorem set_owns {v x u : Val} {w : List Bool} (h : v.set w x = some u) (k : v.owns = false) (l : x.owns = false) : u.owns = false := by
  fun_induction Val.set v w x generalizing u
  · simp at h; subst h; exact l
  all_goals try (simp at h; done)
  all_goals
    rename_i ih
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨y, e, rfl⟩ := h
    simp_all [Val.owns]

theorem blur_owns (inp : Nat → Int) {v : Val} (k : v.owns = false) : (v.blur inp).owns = false := by
  fun_induction Val.blur inp v <;> simp_all [Val.owns, startV_owns]

theorem smudge_owns (inp : Nat → Int) {v : Val} {w : List Bool} (k : v.owns = false) : (v.smudge inp w).owns = false := by
  fun_induction Val.smudge inp v w <;> simp_all [Val.owns]
  exact blur_owns inp (by simpa [Val.owns] using k)

/-- Where a value was there is its room, and nothing in it. -/
theorem hollow_ok {G : Tys} {t : Ty} {v : Val} (f : Fits G v t) : Fits G v.hollow t ∧ v.hollow.owns = false ∧ ∀ m r, ¬ v.hollow.has m r := by
  refine ⟨?_, ?_, ?_⟩
  · fun_induction Fits G v t
    all_goals first
      | exact f.elim
      | trivial
      | (rename_i iha ihb; exact ⟨iha f.1, ihb f.2⟩)
      | (rename_i iha ihb; obtain ⟨m, rfl, a, b⟩ := f; exact ⟨m, rfl, iha a, ihb m b⟩)
      | (rename_i ih; obtain ⟨rfl, f⟩ := f; exact ⟨rfl, ih f⟩)
      | (rename_i ih; obtain ⟨_, f⟩ := f; exact ⟨.inr (by rcases ‹_ ∨ _› with rfl | rfl <;> rfl), ih f⟩)
      | exact f
  · clear f; fun_induction Val.hollow v <;> simp_all [Val.owns]
  · clear f; intro m r; fun_induction Val.hollow v <;> simp_all [Val.has]

end KuCore
