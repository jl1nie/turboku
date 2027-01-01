import Ku.GWays
/-! # G 11: what is changed by one name, and looked at by another one

`Apart` is asked for at each write, and it says that nobody who is looked at leads into what turns into something else then. Whoever is called
cannot see that: two parameters may lead to one thing. So it is promised when the function begins, for all that it says of itself that it
changes (`Sum.writes`), and the judge looks at the same where it is called (`clash`, `below`). Here: **the promise goes on from the caller to the
callee** (`Enters.clear`), and is what a write needs (`clear_apart`). For functions that have no variables of others. -/
namespace Ku.G
open Ku.Base Ku.Judge Ku.Cover Ku.Event Ku.Event.Revised
set_option autoImplicit true

/-- This loan leads here, or to what it is in. -/
def Reaches (g : Call) (ρ : Env) (q : Loan) (o : Nat) (way : List Sel) : Prop := ∃ b w0 rest, Way g ρ q b o w0 ∧ way = w0 ++ rest ∧ (b = true → ∃ i r, rest = .idx i :: r)
/-- **The promise.** -/
structure Clear (c : Cx) (g : Call) : Prop where
  one : ∀ x d k k', c.exact (.out x d) = true → g.outs x d k → g.outs x d k' → k = k' ∧ d < 2
  noin : ∀ x d l m, g.firm x d l → (.out x d, m) ∉ g.inner
  /-- where somebody else may have led to, there nothing on the way turns into something else -/
  hard : ∀ x d k, g.outs x d k → Hard g k.o → (g.hot (.out x d) → Plain g.S.D (g.T k.o).ty k) ∧ ∀ m, (.out x d, m) ∉ g.inner
  base : ∀ p ∈ c.said.writes, ∀ (q : Loan) (ρ : Env) (o : Nat) (way : List Sel), q.loc = p.1 → (c.exact q.loc = true → q.way = p.2.1) → (∃ x' d', q.loc = .out x' d') → ¬ Hard g o → Reaches g ρ q o way →
    ∀ x d k0, g.hot (.out x d) → g.outs x d k0 → k0.o = o → ¬(q.loc = .out x d ∧ c.exact q.loc = true) →
    ∀ e k1 rb tw, (e = [] ∨ k0.s.isSome = true ∧ ∃ i, e = [.idx i]) → Und way (k0.way ++ e) rb → k0.way ++ e = k1 ++ rb → tyAt g.S.D (g.T k0.o).ty k1 = some tw → ∀ m ∈ marksOf g.S.D tw rb, m ∉ p.2.2
  /-- what the caller is promised of what was there before -/
  hit : (∀ o, o < g.start → Hard g o → ∀ w, g.hit o w) ∧ ∀ p ∈ c.said.writes, ∀ x d k, p.1 = .out x d → g.outs x d k → ∀ w, g.hit k.o w
  spare : ∀ r, g.safe r → r.o < g.start ∧ ¬ Hard g r.o ∧ RefT g.S g.T r ∧ Spared c g r
  other : ∀ p ∈ c.said.writes, ∀ (q : Loan) (ρ : Env) (o : Nat) (way : List Sel), q.loc = p.1 → (c.exact q.loc = true → q.way = p.2.1) → (∃ x' d', q.loc = .out x' d') → ¬ Hard g o → Reaches g ρ q o way →
    ∀ x d k0, g.hot (.out x d) → g.outs x d k0 → k0.o = o → q.loc ≠ .out x d → ∀ w r, Und way (k0.way ++ w) r → ∀ m, (.out x d, m) ∈ g.inner → m ∉ p.2.2

/-- Nobody but a variable leads into an enum or a list by way of these. To be looked up in what the judge says of a program. -/
def Inward (c : Cx) : Prop := ∀ l m, (l, m) ∈ c.said.inner → ¬ Still l
/-- Where there is more than one thing, no way is told. To be looked up, too. -/
def Flat (c : Cx) : Prop := ∀ p ∈ c.said.writes, c.exact p.1 = false → p.2.1 = []

section
variable {c : Cx} {g : Call} {ρ : Env} {st : St} {k : Nat} {d : List Nat}
/-- What a loan of this call leads to. -/
theorem from_cases {l : Loc} {k0 : Ref} (h : From g ρ l k0) : (∃ x, l = .var x ∧ ρ.lookup x = some k0.o ∧ k0.way = [] ∧ k0.s = none) ∨ (∃ x d, l = .out x d ∧ g.outs x d k0) ∨
    (∃ x d l', l = .out x d ∧ g.firm x d l' ∧ Firm g k0) ∨ (Still l ∧ Hard g k0.o ∧ Plain g.S.D (g.T k0.o).ty k0) := by
  cases l with
  | var x => exact .inl ⟨x, rfl, h⟩
  | glob n => obtain ⟨h1, h2, h3, h4⟩ := h; exact .inr (.inr (.inr ⟨trivial, .inl (h1 ▸ h2), plain_nil h3 h4⟩))
  | out x d => exact h.elim (fun h => .inr (.inl ⟨x, d, rfl, h⟩)) fun ⟨l, h1, _, _, h2⟩ => .inr (.inr (.inl ⟨x, d, l, rfl, h1.firm, h2⟩))
  | node => exact .inr (.inr (.inr ⟨trivial, .inr (.inr h.1), h.2⟩))
  | text => exact .inr (.inr (.inr ⟨trivial, .inr (.inl h.1), plain_nil h.2.1 h.2.2⟩))
  | raw => exact h.elim
/-- Whatever somebody else may have led to, no reference that is looked at goes into an enum there. -/
theorem Clear.plain (cl : Clear c g) (ht : TypCore c g ρ st) (vars : ∀ x o, ρ.lookup x = some o → ¬ Hard g o) {a : Loan} {r : Ref} (h : Tells g ρ a r) (hot : g.hot a.loc) (hard : Hard g r.o) :
    insides a.way = [] ∧ Plain g.S.D (g.T r.o).ty r := by
  obtain ⟨⟨k0, t, r0, h1, h2, h3, h4, h5, h6⟩, h7, h8⟩ := h
  have nil : mineOf g a.loc = false → (∀ m, (a.loc, m) ∉ g.inner) → insides a.way = [] := fun hm hn => List.eq_nil_iff_forall_not_mem.mpr fun m hi => hn m (h8 hm m hi)
  have key : insides a.way = [] ∧ Plain g.S.D (g.T k0.o).ty k0 := by
    rcases from_cases h1 with ⟨x, e, g1, _⟩ | ⟨x, e, e1, g1⟩ | ⟨x, e, l', e1, g1, g2⟩ | ⟨g1, _, g2⟩
    · exact absurd (h2 ▸ hard) (vars x _ g1)
    · obtain ⟨g2, g3⟩ := cl.hard x e k0 g1 (h2 ▸ hard)
      exact ⟨nil (by rw [e1]; rfl) fun m => by rw [e1]; exact g3 m, g2 (e1 ▸ hot)⟩
    · exact ⟨nil (by rw [e1]; rfl) fun m => by rw [e1]; exact cl.noin x e l' m g1, g2.2⟩
    · exact ⟨h7 g1, g2⟩
  rw [h2] at key
  exact ⟨key.1, plain_from h3 h4 h5 h6 key.1 key.2⟩

theorem not_hard {S : World} (ht : TypCore c g ρ st) (live : Live S g k ρ st d) (solo : ∀ x o, ρ.lookup x = some o → g.mine x = true) : ∀ x o, ρ.lookup x = some o → ¬ Hard g o := by
  intro x o hx h
  let s : Ref := ⟨o, [], false, none, 0, false⟩
  have from_ : From g ρ (.var x) s := ⟨hx, rfl, rfl⟩
  have no : ∀ l, From g ρ l s → l = .var x := fun l h => mine_from_unique ht live (solo x o hx) from_ h rfl
  rcases h with h | h | h
  · cases no (.glob o) ⟨rfl, h, rfl, rfl⟩
  · cases no .text ⟨h, rfl, rfl⟩
  · cases no .node ⟨h, plain_nil rfl rfl⟩
/-- What it says of itself when it changes this. -/
theorem told_writes {q : Loan} {es : List Nat} (clo : ∀ x y, cloB c (.out x y) = false) (h : Ku.Cover.Told c q (.of es)) (e : q.loc = .out x y) :
    (q.loc, (if c.exact q.loc = true then q.way else []), es) ∈ c.said.writes := by
  cases es with
  | nil =>
    have hof : Hit.of [] = .value := rfl
    rw [hof] at h
    rcases h with h | h | h | h
    · cases h
    · rw [e] at h; cases h
    · rw [e, clo] at h; cases h
    · exact h
  | cons m es =>
    have hof : Hit.of (m :: es) = .turn (m :: es) := rfl
    rw [hof] at h
    rcases h with h | h | h | h
    · cases h
    · rw [e] at h; cases h
    · rw [e, clo] at h; cases h
    · exact h
/-- **What a write needs.** -/
theorem clear_apart {S : World} {q : Loan} {es : List Nat} (cl : Clear c g) (ht : TypCore c g ρ st) (live : Live S g k ρ st d)
    (solo : ∀ x o, ρ.lookup x = some o → g.mine x = true) (clo : ∀ x y, cloB c (.out x y) = false) (told : (∃ x y, q.loc = .out x y) → Ku.Cover.Told c q (.of es)) : Apart c g ρ q es := by
  have vars := not_hard ht live solo
  have uniq : ∀ x a, From g ρ (.var x) a → ∀ l b, From g ρ l b → b.o = a.o → l = .var x := fun x a h l b h' e => mine_from_unique ht live (solo x _ h.1) h h' e
  have reach : ∀ {a : Base.At}, Way g ρ q false a.o a.way → Reaches g ρ q a.o a.way := fun h => ⟨false, _, [], h, by simp, fun e => by cases e⟩
  have high : ∀ {a : Base.At}, Way g ρ q false a.o a.way → a.o < g.start → Hard g a.o ∨ ∃ x d k, q.loc = .out x d ∧ g.outs x d k ∧ k.o = a.o := by
    rintro a ⟨k0, _, _, h1, h2, _⟩ lt
    rcases from_cases h1 with ⟨x, _, g1, _⟩ | ⟨x, d, e, g1⟩ | ⟨_, _, _, _, _, g1⟩ | ⟨_, g1, _⟩
    · have := live.locals x _ g1
      rw [solo x _ g1, if_pos rfl] at this; omega
    · exact .inr ⟨x, d, k0, e, g1, h2⟩
    · exact .inl (h2 ▸ g1.1)
    · exact .inl (h2 ▸ g1)
  have novar : ∀ {a : Base.At}, Way g ρ q false a.o a.way → a.o < g.start → ∀ x, q.loc ≠ .var x := by
    rintro a ⟨k0, _, _, h1, h2, _⟩ lt x e
    rw [e] at h1
    have := live.locals x _ h1.1
    rw [solo x _ h1.1, if_pos rfl] at this; omega
  refine ⟨fun a hw lt _ => ⟨?_, novar hw lt⟩, fun a tw hw et r hr => ?_, fun x a _ h l b h' e => uniq x a h l b h' e, fun x a h b h' e => uniq x a h _ b h' e, fun x a _ h l b _ h' e => uniq x a h l b h' e, cl.one, cl.noin, ?_, ?_⟩
  · rcases high hw lt with h | ⟨x, d, k0, e, h1, h2⟩
    · exact cl.hit.1 _ lt h _
    · rw [← h2]; exact cl.hit.2 _ (told_writes clo (told ⟨_, _, e⟩) e) x d k0 e h1 _
  · obtain ⟨h1, h2, h3, h4⟩ := cl.spare r hr
    refine ⟨h3, fun eo e he k1 rb hu hk ht m hm => ?_⟩
    rcases high hw (eo ▸ h1) with h | ⟨x, d, k0, e1, _⟩
    · exact absurd (eo ▸ h) h2
    · rw [et]; exact h4 _ (told_writes clo (told ⟨_, _, e1⟩) e1) q ρ a.o a.way tw rfl (fun e => by simp [e]) (reach hw) eo e he k1 rb hu hk ht m hm
  · intro mine a hw x d k0 hot ho ho' ne e k1 rb tw he hu hk htw m hm hes
    by_cases hh : Hard g k0.o
    · have := (cl.hard x d k0 ho hh).1 hot e he
      rw [hk, marks_app htw, List.append_eq_nil_iff] at this
      rw [this.2] at hm; simp at hm
    · obtain ⟨kq, t, r, h1, h2, _⟩ := id hw
      rcases from_cases h1 with ⟨x, e1, g1, _⟩ | ⟨x', d', e1, g1⟩ | ⟨_, _, _, _, _, g2⟩ | ⟨_, g1, _⟩
      · rw [e1] at mine; exact absurd (solo x _ g1) (by simpa [mineOf] using mine)
      · have tw_ := told_writes clo (told ⟨_, _, e1⟩) e1
        exact cl.base _ tw_ q ρ a.o a.way rfl (fun e => by simp [e]) ⟨_, _, e1⟩ (ho' ▸ hh) (reach hw) x d k0 hot ho ho' ne e k1 rb tw he hu hk htw m hm hes
      · exact hh (ho' ▸ h2 ▸ g2.1)
      · exact hh (ho' ▸ h2 ▸ g1)
  · intro mine a hw l b ne ml hot tl hb e r he hu m hm hes
    have hin := tl.2.2 ml m hm
    obtain ⟨⟨k0, t, r0, h1, h2, h3, _⟩, h7, _⟩ := id tl
    rcases from_cases h1 with ⟨x, e1, g1, _⟩ | ⟨x, d, e1, g1⟩ | ⟨x, d, l', e1, g1, _⟩ | ⟨g1, _, _⟩
    · rw [e1] at ml; exact absurd (solo x _ g1) (by simpa [mineOf] using ml)
    · by_cases hh : Hard g k0.o
      · exact (cl.hard x d k0 g1 hh).2 m (e1 ▸ hin)
      · obtain ⟨kq, t', r', i1, i2, _⟩ := id hw
        rcases from_cases i1 with ⟨y, e2, g2, _⟩ | ⟨x', d', e2, g2⟩ | ⟨_, _, _, _, _, g3⟩ | ⟨_, g2, _⟩
        · rw [e2] at mine; exact absurd (solo y _ g2) (by simpa [mineOf] using mine)
        · have tw_ := told_writes clo (told ⟨_, _, e2⟩) e2
          exact cl.other _ tw_ q ρ a.o a.way rfl (fun e => by simp [e]) ⟨_, _, e2⟩ (hb ▸ h2 ▸ hh) (reach hw) x d k0 (e1 ▸ hot) g1 (h2.trans hb) (fun e => ne (e1.trans e.symm)) (r0 ++ e) r
            (by rw [← List.append_assoc, ← h3]; exact hu) m (e1 ▸ hin) hes
        · exact hh (by rw [h2, hb, ← i2]; exact g3.1)
        · exact hh (by rw [h2, hb, ← i2]; exact g2)
    · exact cl.noin x d l' m g1 (e1 ▸ hin)
    · rw [h7 g1] at hm; simp at hm
#print axioms clear_apart
end
end Ku.G
