import KuCore.Judge
import KuCore.Run
/-! # Values, types and ways: what every later proof stands on -/
namespace KuCore

/-- The type of each object that ever was. An object keeps its type, and its number is not used again. -/
abbrev Tys := Nat → Option Ty

/-- The reference `r` is in the value, made by `&mut` if `m`. -/
def Val.has : Val → Bool → Addr → Prop
  | .pair a b, m, r => a.has m r ∨ b.has m r
  | .ref k a, m, r => m = k ∧ r = a
  | .slice k a _, m, r => m = k ∧ r = a
  | _, _, _ => False

/-- A value of the type. A reference leads to an object that has such a part, by its type; whether that is still there is not said. -/
def Fits (G : Tys) : Val → Ty → Prop
  | .num n, .int s b => InRange s b n
  | .num n, .bool => n = 0 ∨ n = 1
  | .unit, .unit => True
  | .unit, .arr n _ => n = 0
  | .pair a b, .pair s t => Fits G a s ∧ Fits G b t
  | .pair a b, .arr n t => ∃ m, n = m + 1 ∧ Fits G a t ∧ Fits G b (.arr m t)
  | .ref k a, .ref m t => k = m ∧ ∃ U, G a.obj = some U ∧ U.sub a.way = some t
  | .slice q a n, .slice m t => q = m ∧ ∃ U k, G a.obj = some U ∧ U.sub a.way = some (.arr k t) ∧ n ≤ k ∧ n < 2 ^ sizeBits
  | .nil, .slice _ _ => True
  | .junk, .int .. => True
  | .junk, .bool => True
  | .junk, .ref .. => True
  | .junk, .slice .. => True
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

/-! ## What fits -/

theorem Fits.mono {G G' : Tys} (h : ∀ o U, G o = some U → G' o = some U) {v : Val} {t : Ty} (f : Fits G v t) : Fits G' v t := by
  fun_induction Fits G v t <;> simp_all [Fits]
  · rename_i ih1 ih2
    obtain ⟨m, e, a, b⟩ := f
    exact ⟨m, e, ih1 a, ih2 m b⟩
  · obtain ⟨_, U, a, b⟩ := f; exact ⟨U, h _ _ a, b⟩
  · obtain ⟨_, U, a, b⟩ := f; exact ⟨U, h _ _ a, b⟩

theorem FlatA.mono {G G' : Tys} (h : ∀ o U, G o = some U → G' o = some U) {a : Addr} (f : FlatA G a) : FlatA G' a := by
  obtain ⟨U, t, a, b⟩ := f; exact ⟨U, t, h _ _ a, b⟩

/-- The part is there, and has the type of the part. -/
theorem Fits.get {G : Tys} {t u : Ty} {w : List Bool} : ∀ {v : Val}, Fits G v t → t.sub w = some u → ∃ x, v.get w = some x ∧ Fits G x u := by
  fun_induction Ty.sub t w <;> intro v f h
  · simp at h; subst h; exact ⟨v, by simp [Val.get], f⟩
  all_goals try (simp at h; done)
  all_goals
    rename_i ih
    cases v <;> simp [Fits] at f
    simp only [Val.get]
    first | exact ih f.1 h | exact ih f.2 h

/-- It may be changed for another one of its type: the whole keeps its type. -/
theorem Fits.set {G : Tys} {t u : Ty} {w : List Bool} {x : Val} (fx : Fits G x u) : ∀ {v : Val}, Fits G v t → t.sub w = some u →
    ∃ v', v.set w x = some v' ∧ Fits G v' t ∧ (∀ m r, v'.has m r → v.has m r ∨ x.has m r) ∧ (v.full = true → x.full = true → v'.full = true) := by
  fun_induction Ty.sub t w <;> intro v f h
  · simp at h; subst h; exact ⟨x, by simp [Val.set], fx, fun _ _ => .inr, fun _ h => h⟩
  all_goals try (simp at h; done)
  all_goals
    rename_i ih
    cases v <;> simp [Fits] at f
    first
      | obtain ⟨v', e, k, r, l⟩ := ih f.1 h
        refine ⟨.pair v' _, by simp [Val.set, e]; rfl, by simp [Fits]; exact ⟨k, f.2⟩, ?_, ?_⟩
        · intro z q; simp only [Val.has]; rintro (a | a)
          · rcases r z q a with b | b <;> simp [b]
          · simp [a]
        · simp only [Val.full, Bool.and_eq_true]; exact fun a b => ⟨l a.1 b, a.2⟩
      | obtain ⟨v', e, k, r, l⟩ := ih f.2 h
        refine ⟨.pair _ v', by simp [Val.set, e]; rfl, by simp [Fits]; exact ⟨f.1, k⟩, ?_, ?_⟩
        · intro z q; simp only [Val.has]; rintro (a | a)
          · simp [a]
          · rcases r z q a with b | b <;> simp [b]
        · simp only [Val.full, Bool.and_eq_true]; exact fun a b => ⟨a.1, l a.2 b⟩

theorem get_has {v x : Val} {w : List Bool} {m : Bool} {r : Addr} (h : v.get w = some x) (k : x.has m r) : v.has m r := by
  fun_induction Val.get v w <;> simp_all [Val.has]

theorem get_full {v x : Val} {w : List Bool} (h : v.get w = some x) (k : v.full = true) : x.full = true := by
  fun_induction Val.get v w <;> simp_all [Val.full]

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
    | _ => simp [Fits] at f
  | _ => intro x f g; cases t <;> simp [Fits] at f <;> cases x <;> simp [Fits] at g <;> simp_all [Val.like]

theorem Fits.plain {G : Tys} {t : Ty} {v : Val} {m : Bool} {r : Addr} (f : Fits G v t) (p : t.plain = true) : ¬ v.has m r := by
  induction v generalizing t with
  | pair a b iha ihb =>
    cases t <;> simp [Fits] at f <;> simp [Ty.plain] at p <;> simp only [Val.has, not_or]
    · exact ⟨iha f.1 p.1, ihb f.2 p.2⟩
    · obtain ⟨m, _, a, b⟩ := f; exact ⟨iha a p, ihb b (by simpa [Ty.plain] using p)⟩
  | _ => cases t <;> simp [Fits] at f <;> simp_all [Val.has, Ty.plain]

theorem Fits.flat {G : Tys} {t : Ty} {v : Val} {m : Bool} {r : Addr} (f : Fits G v t) (d : t.deep = false) (h : v.has m r) : FlatA G r := by
  induction v generalizing t with
  | pair a b iha ihb =>
    cases t <;> simp [Fits] at f <;> simp [Ty.deep] at d <;> simp only [Val.has] at h
    · rcases h with h | h
      · exact iha f.1 d.1 h
      · exact ihb f.2 d.2 h
    · obtain ⟨m, _, a, b⟩ := f
      rcases h with h | h
      · exact iha a d h
      · exact ihb b (by simpa [Ty.deep] using d) h
  | ref k a =>
    cases t <;> simp [Fits] at f; simp [Ty.deep] at d; simp [Val.has] at h; obtain ⟨_, rfl⟩ := h
    obtain ⟨_, U, a, b⟩ := f; exact ⟨U, _, a, b, d⟩
  | slice k a n =>
    cases t <;> simp [Fits] at f; simp [Ty.deep] at d; simp [Val.has] at h; obtain ⟨_, rfl⟩ := h
    obtain ⟨_, U, a, k, b, _⟩ := f; exact ⟨U, _, a, b, by simpa [Ty.plain] using d⟩
  | _ => simp [Val.has] at h

/-- Nobody can write references by way of it. -/
theorem Fits.calm {G : Tys} {t : Ty} {v : Val} {m : Bool} {r : Addr} (f : Fits G v t) (d : t.stores = false) (h : v.has m r) : m = false ∨ FlatA G r := by
  induction v generalizing t with
  | pair a b iha ihb =>
    cases t <;> simp [Fits] at f <;> simp [Ty.stores] at d <;> simp only [Val.has] at h
    · rcases h with h | h
      · exact iha f.1 d.1 h
      · exact ihb f.2 d.2 h
    · obtain ⟨n, _, a, b⟩ := f
      rcases h with h | h
      · exact iha a d h
      · exact ihb b (by simpa [Ty.stores] using d) h
  | ref k a =>
    cases t <;> simp [Fits] at f; simp [Ty.stores] at d; simp [Val.has] at h; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨rfl, U, a, b⟩ := f
    cases m
    · exact .inl rfl
    · exact .inr ⟨U, _, a, b, d rfl⟩
  | slice k a n =>
    cases t <;> simp [Fits] at f; simp [Ty.stores] at d; simp [Val.has] at h; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨rfl, U, a, k, b, _⟩ := f
    cases m
    · exact .inl rfl
    · exact .inr ⟨U, _, a, b, by simpa [Ty.plain] using d rfl⟩
  | _ => simp [Val.has] at h

/-- What can be copied has no `&mut` in it. -/
theorem Fits.copied {G : Tys} {t : Ty} {v : Val} {m : Bool} {r : Addr} (f : Fits G v t) (d : t.copy = true) (h : v.has m r) : m = false := by
  induction v generalizing t with
  | pair a b iha ihb =>
    cases t <;> simp [Fits] at f <;> simp [Ty.copy] at d <;> simp only [Val.has] at h
    · rcases h with h | h
      · exact iha f.1 d.1 h
      · exact ihb f.2 d.2 h
    · obtain ⟨n, _, a, b⟩ := f
      rcases h with h | h
      · exact iha a d h
      · exact ihb b (by simpa [Ty.copy] using d) h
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
  | ref m t => intro k h; simp [Ty.starts] at h
  | slice m t => intro k _; simp [startV, Fits, Val.full, Val.has]

theorem junkV_ok {G : Tys} : ∀ (t : Ty), Fits G (junkV t) t := by
  intro t
  induction t with
  | pair a b iha ihb => simp [junkV, Fits, iha, ihb]
  | arr n t ih =>
    have := rep_ok (G := G) (t := t) (f := fun k => (junkV t, k)) (q := fun _ => True) trivial (fun _ _ _ _ => trivial) (fun k => ⟨ih, trivial⟩) n 0
    simpa [junkV] using this.1
  | _ => simp [junkV, Fits]

end KuCore
