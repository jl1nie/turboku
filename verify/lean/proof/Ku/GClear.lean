import Ku.GApart
/-! # G 12: the promise goes on to who is called -/
namespace Ku.G
open Ku.Base Ku.Judge Ku.Cover Ku.Event Ku.Event.Revised
set_option autoImplicit true
variable {c c' : Cx} {g : Call} {ρ : Env} {st : St}

theorem sees_same {D : Defs} {k k' : Ref} (h : Sees D t k u) (h' : Sees D t k' u') (e : k.way = k'.way) (e' : k.s.isSome = k'.s.isSome) : u = u' := by
  obtain ⟨v, h1, h2⟩ := h; obtain ⟨v', h3, h4⟩ := h'
  rw [e, h3] at h1; cases h1; rw [e'] at h2
  cases e : k'.s.isSome <;> rw [e] at h2 h4
  · exact h2.trans h4.symm
  · obtain ⟨x, h5, h6⟩ := h2; obtain ⟨y, h7, h8⟩ := h4; rw [h5] at h7; cases h7; exact h6.trans h8.symm
theorem sees_arr {D : Defs} {k : Ref} (h : Sees D t k u) (e : k.s.isSome = true) : ∃ e', u = .arr 0 e' := by
  obtain ⟨v, _, h2⟩ := h; rw [e] at h2; obtain ⟨x, _, h2⟩ := h2; exact ⟨x, h2⟩
/-- **A way of the callee, where a way of the caller ends, is a way of the caller.** -/
theorem way_then {x : Loan} {kq : Ref} (h : Way g ρ x kq.s.isSome kq.o kq.way) (hsee : Sees g.S.D (g.T kq.o).ty kq u) (hal : Along g.S.D b u pw r) (hs : kq.s.isSome = true → r = [] → b = true) :
    Way g ρ { x with way := S.join x.way pw } b kq.o (kq.way ++ r) := by
  obtain ⟨k1, t, r1, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨k1, t, r1 ++ r, h1, h2, by rw [h3, List.append_assoc], fun e e' => ?_, h5, ?_⟩
  · obtain ⟨e1, e2⟩ := List.append_eq_nil_iff.mp e'
    exact hs (h4 e e1) e2
  · by_cases e : kq.s.isSome = true ∧ r = []
    · obtain ⟨e1, rfl⟩ := e
      obtain ⟨e', rfl⟩ := sees_arr hsee e1
      have hp : pw = [] := by simpa [Along, endOf] using hal
      have hb := hs e1 rfl
      subst hp; rw [join_nil, List.append_nil, hb]; rw [e1] at h6; exact h6
    · by_cases e1 : k1.s.isSome = true ∧ r1 = []
      · obtain ⟨e1, rfl⟩ := e1
        have e2 := h4 e1 rfl
        have : t = u := sees_same h5 hsee (by simpa using h3.symm) (by rw [e1, e2])
        subst this
        obtain ⟨e', rfl⟩ := sees_arr h5 e1
        have hp : x.way = [] := by simpa [Along, endOf] using h6
        rw [hp]; simpa [S.join] using hal
      · obtain ⟨v, g1, g2⟩ := hsee
        refine along_join h6 (fun hq => ?_) (v := v) (sees_at h5 (by rw [← h3]; exact g1) fun hk => ?_) ?_
        · rw [hq] at g2; obtain ⟨x, _, rfl⟩ := g2
          cases r with
          | nil => exact absurd ⟨hq, rfl⟩ e
          | cons z r => obtain ⟨i, rfl⟩ := along_idx hal; exact ⟨i, r, rfl⟩
        · obtain ⟨e', rfl⟩ := sees_arr h5 hk
          cases r1 with
          | nil => exact absurd ⟨hk, rfl⟩ e1
          | cons z r1 => obtain ⟨i, rfl⟩ := along_idx h6; exact ⟨i, r1, rfl⟩
        · split at g2
          · rename_i hq; rw [hq]; obtain ⟨x, g3, rfl⟩ := g2; exact ⟨x, g3, hal⟩
          · rename_i hq; rw [if_neg hq]; rw [← g2]; exact hal
/-- Two loans of one thing begin at one reference. -/
theorem exact_from (cl : Clear c g) {l : Loc} {k1 k2 : Ref} (he : c.exact l = true) (h1 : From g ρ l k1) (h2 : From g ρ l k2) (n1 : ¬ Hard g k1.o) (n2 : ¬ Hard g k2.o) : k1.o = k2.o ∧ k1.way = k2.way ∧ k1.s = k2.s := by
  rcases from_cases h1 with ⟨x, rfl, g1, g2, g3⟩ | ⟨x, d, rfl, g1⟩ | ⟨_, _, _, _, _, g1⟩ | ⟨_, g1, _⟩
  · obtain ⟨i1, i2, i3⟩ := h2
    rw [g1] at i1; exact ⟨Option.some.inj i1, g2.trans i2.symm, g3.trans i3.symm⟩
  · rcases from_cases h2 with ⟨_, e, _⟩ | ⟨_, _, e, i1⟩ | ⟨_, _, _, _, _, i1⟩ | ⟨_, i1, _⟩
    · cases e
    · cases e; rw [(cl.one _ _ _ _ he g1 i1).1]; exact ⟨rfl, rfl, rfl⟩
    · exact absurd i1.1 n2
    · exact absurd i1 n2
  · exact absurd g1.1 n1
  · exact absurd g1 n1
/-- **What the judge compares, of two loans of one thing**: what is written is where the other one goes through. -/
theorem near_marks (cl : Clear c g) {z y : Loan} {k0 : Ref} (e : z.loc = y.loc) (he : c.exact z.loc = true) (hz : Reaches g ρ z k0.o way) (hy : Tells g ρ y k0) (hard : ¬ Hard g k0.o) (hu : Und way (k0.way ++ w) rb) :
    meets z.way y.way = true ∧ ∀ k1 tw, (w = [] ∨ k0.s.isSome = true ∧ ∃ i, w = [.idx i]) → k0.way ++ w = k1 ++ rb → tyAt g.S.D (g.T k0.o).ty k1 = some tw → ∀ m ∈ marksOf g.S.D tw rb, m ∈ insides (y.way.drop z.way.length) := by
  obtain ⟨b, w0, rest, ⟨k1, t, ra, h1, h2, h3, h4, h5, h6⟩, h7, h8⟩ := hz
  obtain ⟨⟨k2, t', r2, i1, i2, i3, i4, i5, i6⟩, _, _⟩ := hy
  obtain ⟨_, j2, j3⟩ := exact_from cl he h1 (e ▸ i1) (h2 ▸ hard) (i2 ▸ hard)
  have : t = t' := sees_same h5 i5 j2 (by rw [j3])
  subst this
  obtain ⟨z', ra', rest', f1, f2, f3, f4⟩ := along_fix h6 h8
  have hu' : Und (ra' ++ rest') (r2 ++ w) rb := by
    rw [h7, h3, i3, ← j2, List.append_assoc, List.append_assoc, f2] at hu; exact und_app hu
  obtain ⟨rb0, hu0⟩ := und_pre hu'
  refine ⟨by rw [meets_comm, ← f4]; exact meets_und hu0 i6 f1, fun kk tw hw hk ht m hm => ?_⟩
  have hk' : k1.way ++ (r2 ++ w) = kk ++ rb := by rw [← hk, i3, j2, List.append_assoc]
  obtain ⟨x, e1, e2⟩ : ∃ x, kk = k1.way ++ x ∧ r2 ++ w = x ++ rb := by
    rcases app_or hk'.symm with h | ⟨x, e1, e2⟩
    · exact h
    · have l1 := und_len hu hk
      rw [h7, h3] at l1; simp only [List.length_append] at l1
      have : x = [] := by have := congrArg List.length e1; simp at this; exact List.eq_nil_of_length_eq_zero (by omega)
      subst this; exact ⟨[], by simpa using e1.symm, by simpa using e2.symm⟩
  have len := und_len hu' e2
  have htx : tyAt g.S.D t x = some tw := by
    refine sees_at i5 (by rw [← j2, ← e1]; exact ht) fun hs => ?_
    obtain ⟨e', rfl⟩ := sees_arr i5 hs
    have nx : x ≠ [] := by
      rintro rfl
      simp at len
      have hra : ra = [] ∧ rest = [] := by
        have := congrArg List.length f2; simp only [List.length_append] at this
        exact ⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩
      obtain ⟨i, r, h9⟩ := h8 (h4 (by rw [j3]; exact hs) hra.1)
      rw [hra.2] at h9; cases h9
    cases x with
    | nil => exact absurd rfl nx
    | cons a x =>
      cases r2 with
      | cons z r2 => obtain ⟨i, rfl⟩ := along_idx i6; injection e2 with e2 _; exact ⟨i, x, by rw [e2]⟩
      | nil =>
        rcases hw with rfl | ⟨_, i, rfl⟩
        · simp at e2
        · injection e2 with e2 _; exact ⟨i, x, by rw [e2]⟩
  obtain ⟨x', rb', tw', g1, g2, g3, g4⟩ := und_up hu' e2 htx hm
  have := (exact_marks i6 f1 hw g1 g2 g3 g4).2
  rw [f3] at this; exact this
/-! ## From the caller to the callee -/
theorem refs_one {S : World} {T : Objs} {v : Val} {t : Ty} {r r' : Ref} (h : Fits S H T v t) (ht : (∃ u m, t = .lent u m) ∨ ∃ u m, t = .slice u m) (hr : r ∈ refs v) (hr' : r' ∈ refs v) : r = r' := by
  have one : ∀ {o w wr s b n}, r ∈ refs (.ref o w wr s b n) → r' ∈ refs (.ref o w wr s b n) → r = r' := by
    intro o w wr s b n h1 h2
    unfold refs at h1 h2; split at h1 <;> simp_all
  rcases ht with ⟨u, m, rfl⟩ | ⟨u, m, rfl⟩ <;> cases h <;> first | exact one hr hr' | (simp [refs] at hr; done) | (rename_i h; rcases h with h | h <;> cases h; done) | (rename_i h; simp [Ty.int] at h; done) | (rename_i h _ _ _; rcases h with h | h <;> cases h)
theorem stands_tells {l : Loan} {b : List Loan} {first : Nat → Ref → Prop} (h : Stands c g ρ st first l b) (e : l.loc = .out x d) (ho : outsAt st first x d k) :
    ∃ a, Tells g ρ a k ∧ (g.hot a.loc ∨ Firm g k → There st k) ∧ ({ a.then_ l with w := a.w && l.w } : Loan) ∈ b := by
  unfold Stands at h; rw [e] at h
  obtain ⟨m, rfl, h1, _⟩ := h
  obtain ⟨a, ha, h2, h3⟩ := h1 k ho
  exact ⟨a, h2, h3, List.mem_map_of_mem ha⟩

section
variable {k k' : Nat} {f : Fact} {d : List Nat} {l : List Nat} {vs : List Val} {used : List (Loc × List Loan)} {B : Loan → List Loan}
local notation "g'" => entryCall c c' g st l vs
theorem Enters.hard (h : Enters c c' g k ρ st f d k' l vs used B) {o : Nat} (lt : o < st.objs.length) : Hard g' o ↔ Hard g o := by unfold Hard; rw [h.ty_old lt]; exact Iff.rfl
/-- What it looks at is known by a loan here, that is looked at. -/
theorem Enters.looks (h : Enters c c' g k ρ st f d k' l vs used B) {x e : Nat} {r : Ref} (hs : (g').hot (.out x e)) (ho : outsAt st (firstOf l vs) x e r) :
    ∃ y, (Loc.out x e, B { loc := .out x e, w := true }) ∈ used ∧ y ∈ B { loc := .out x e, w := true } ∧ Tells g ρ y r ∧ g.hot y.loc := by
  obtain ⟨hb, h2⟩ := h.uses.touch _ (h.hot_uses (fun _ e => by cases e) hs)
  obtain ⟨a, h3, _, h4⟩ := stands_tells h2 rfl ho
  exact ⟨_, hb, h4, tells_same h3 rfl (join_nil _), h.typ.hot _ (h.uses.seen _ hb _ h4).1.1⟩
/-- What it writes is written here. -/
theorem Enters.writes (h : Enters c c' g k ρ st f d k' l vs used B) (flat : Flat c') : ∀ p ∈ c'.said.writes, ∀ (q : Loan) (ρ0 : Env) (o : Nat) (way : List Sel), q.loc = p.1 → (c'.exact q.loc = true → q.way = p.2.1) →
    (∃ x' d', q.loc = .out x' d') → ¬ Hard g' o → Reaches g' ρ0 q o way → o < st.objs.length ∧ ∃ z ∈ B { loc := p.1, way := p.2.1, w := true }, Reaches g ρ z o way := by
  intro p hp q ρ0 o way e1 e2 ⟨x', d', e3⟩ hh ⟨b, w0, rest, ⟨kq, u, r, h1, h2, h3, h4, h5, h6⟩, h7, h8⟩
  rw [e3] at h1
  have h1 : outsAt st (firstOf l vs) x' d' kq := h1.elim id fun ⟨_, _, _, _, h1⟩ => absurd (h2 ▸ h1.1) hh
  have old := h.outs_old h1
  rw [show (g').T o = g.T o from h.ty_old (h2 ▸ old), ← h2] at h5
  have h5 : Sees g.S.D (g.T kq.o).ty kq u := h5
  obtain ⟨a, g1, _, g2⟩ := stands_tells (h.uses.apart p hp).1 (e1 ▸ e3) h1
  refine ⟨h2 ▸ old, _, g2, ?_⟩
  cases he : c'.exact q.loc with
  | true =>
    have := way_then g1.1 h5 h6 (b := b) fun hs hr => h4 hs hr
    refine ⟨b, kq.way ++ r, rest, ?_, by rw [h7, h3], h8⟩
    rw [e2 he] at this; rw [← h2]; exact this
  | false =>
    have hp0 := flat p hp (e1 ▸ he)
    have : ({ a.then_ { loc := p.1, way := p.2.1, w := true } with w := a.w && true } : Loan).way = a.way := by show S.join a.way p.2.1 = a.way; rw [hp0]; exact join_nil _
    refine ⟨kq.s.isSome, kq.way, r ++ rest, ?_, by rw [h7, h3, List.append_assoc], fun hs => ?_⟩
    · have w := g1.1; rw [← h2]; unfold Way at w ⊢; rw [this]; exact w
    · obtain ⟨e', rfl⟩ := sees_arr h5 hs
      cases r with
      | cons z r => obtain ⟨i, rfl⟩ := along_idx h6; exact ⟨i, r ++ rest, rfl⟩
      | nil => exact h8 (h4 hs rfl)
/-- Two places here, for one thing: both are behind parameters. -/
theorem Enters.two (h : Enters c c' g k ρ st f d k' l vs used B) (solo : ∀ x o, ρ.lookup x = some o → g.mine x = true) : ∀ {z y : Loan} {o : Nat} {way : List Sel} {k0 : Ref}, Reaches g ρ z o way → Tells g ρ y k0 → k0.o = o →
    ¬ Hard g k0.o → z.loc ≠ y.loc → (∃ v e, z.loc = .out v e) ∧ ∃ v e, y.loc = .out v e := by
  intro z y o way k0 hz hy e hh ne
  obtain ⟨_, _, _, ⟨k1, _, _, h1, h2, _⟩, _⟩ := hz
  obtain ⟨⟨k2, _, _, i1, i2, _⟩, _⟩ := hy
  have same : k1.o = k2.o := h2.trans (e.symm.trans i2.symm)
  constructor
  · rcases from_cases h1 with ⟨v, e1, g1, g2⟩ | ⟨v, e, e1, _⟩ | ⟨v, e, _, e1, _⟩ | ⟨_, g1, _⟩
    · exact absurd (e1.trans (mine_from_unique h.typ h.live (solo v _ g1) (x := v) (a := k1) ⟨g1, g2⟩ i1 same.symm).symm) ne
    · exact ⟨v, e, e1⟩
    · exact ⟨v, e, e1⟩
    · exact absurd (e ▸ h2 ▸ g1) hh
  · rcases from_cases i1 with ⟨v, e1, g1, g2⟩ | ⟨v, e, e1, _⟩ | ⟨v, e, _, e1, _⟩ | ⟨_, g1, _⟩
    · exact absurd ((mine_from_unique h.typ h.live (solo v _ g1) (x := v) (a := k2) ⟨g1, g2⟩ h1 same).trans e1.symm) ne
    · exact ⟨v, e, e1⟩
    · exact ⟨v, e, e1⟩
    · exact absurd (i2 ▸ g1) hh
/-- **Who is called gets the promise that it needs, if the caller has one.** -/
theorem Enters.clear (h : Enters c c' g k ρ st f d k' l vs used B) (cl : Clear c g) (solo : ∀ x o, ρ.lookup x = some o → g.mine x = true) (clo : ∀ x y, cloB c (.out x y) = false)
    (inward : Inward c) (flat : Flat c') (pas : Passed c c'.said B) (wro : Wrote c c'.said B) (Bw : ∀ l w, (B { l with w := w }).map (fun a => (a.loc, a.way)) = (B l).map fun a => (a.loc, a.way)) : Clear c' g' := by
  have vars := not_hard h.typ h.live solo
  have hT : ∀ {o}, o < st.objs.length → (g').T o = g.T o := fun lt => h.ty_old lt
  have hard' : ∀ {o}, o < st.objs.length → (Hard g' o ↔ Hard g o) := fun lt => h.hard lt
  have looks : ∀ {x e r}, (g').hot (.out x e) → outsAt st (firstOf l vs) x e r → _ := fun h1 h2 => h.looks h1 h2
  have mem : ∀ {x e r}, outsAt st (firstOf l vs) x e r → r.o < st.objs.length := fun ho => h.outs_old ho
  have elsewhere : ∀ {y : Loan} {r : Ref}, Tells g ρ y r → ¬ Hard g r.o → (∃ x, y.loc = .var x ∧ ρ.lookup x = some r.o) ∨ ∃ x e k0, y.loc = .out x e ∧ g.outs x e k0 ∧ k0.o = r.o := by
    intro y r ht hh
    obtain ⟨⟨k0, _, _, h1, h2, _⟩, _⟩ := ht
    rcases from_cases h1 with ⟨x, e, g1, _⟩ | ⟨x, e, e1, g1⟩ | ⟨_, _, _, _, _, g1⟩ | ⟨_, g1, _⟩
    · exact .inl ⟨x, e, h2 ▸ g1⟩
    · exact .inr ⟨x, e, k0, e1, g1, h2⟩
    · exact absurd (h2 ▸ g1.1) hh
    · exact absurd (h2 ▸ g1) hh
  -- And no reference into an enum goes to where somebody else may have led.
  have inner0 : ∀ x e r, outsAt st (firstOf l vs) x e r → Hard g r.o → ∀ m, (.out x e, m) ∉ c'.said.inner := by
    intro x e r ho hh m hm
    obtain ⟨h1, h2⟩ := h.uses.inner _ hm
    obtain ⟨a, h3, _, h4⟩ := stands_tells h1 rfl ho
    have h5 := h2 _ h4
    have h6 := pas _ hm _ h4
    have h5 : (∀ n, a.loc ≠ .glob n) ∧ a.loc ≠ .node ∧ a.loc ≠ .text := h5
    have h6 : mineB c a.loc = true ∨ (a.loc, m) ∈ c.said.inner := h6
    obtain ⟨⟨k0, _, _, g1, g2, _⟩, _⟩ := h3
    rcases from_cases g1 with ⟨y, e1, i1, _⟩ | ⟨y, e, e1, i1⟩ | ⟨y, e, l', e1, i1, _⟩ | ⟨i1, _, _⟩
    · exact vars y _ i1 (g2 ▸ hh)
    · rcases h6 with h6 | h6
      · rw [e1] at h6; cases h6
      · exact (cl.hard y e k0 i1 (g2 ▸ hh)).2 m (e1 ▸ h.typ.inner ▸ h6)
    · rcases h6 with h6 | h6
      · rw [e1] at h6; cases h6
      · exact cl.noin y e l' m i1 (e1 ▸ h.typ.inner ▸ h6)
    · cases e : a.loc <;> rw [e] at i1 h5 <;> simp [Still] at i1 h5
  have writes := h.writes flat
  have two := @Enters.two c c' g ρ st k k' f d l vs used B h solo
  -- What the caller was promised for its own parameter.
  have up : ∀ p ∈ c'.said.writes, ∀ {z y : Loan} {way : List Sel} {k0 : Ref} {w k1 rb : List Sel} {tw : Ty} {m : Nat}, z ∈ B { loc := p.1, way := p.2.1, w := true } → m ∈ p.2.2 → Reaches g ρ z k0.o way → Tells g ρ y k0 → g.hot y.loc → ¬ Hard g k0.o →
      (∃ v e, z.loc = .out v e) → (∃ v e, y.loc = .out v e) → ¬(z.loc = y.loc ∧ c.exact z.loc = true) → (w = [] ∨ k0.s.isSome = true ∧ ∃ i, w = [.idx i]) → Und way (k0.way ++ w) rb → k0.way ++ w = k1 ++ rb → tyAt g.S.D (g.T k0.o).ty k1 = some tw → m ∈ marksOf g.S.D tw rb →
      m ∈ insides y.way := by
    intro p hp z y way k0 w k1 rb tw m hz hes hr ht hoty hh zo ⟨v, e5, g1⟩ ne hw hu hk htw hm
    obtain ⟨k2, t2, r2, i1, i2, i3, i4, i5, i6⟩ := id ht.1
    rcases way_split (k0 := k2) i3 i4 i5 i6 hw hk htw hm with h1 | ⟨w1, rb1, h1, h2, h3⟩
    · exact h1
    · exfalso
      obtain ⟨v', e', g0⟩ := zo
      have tw_ := told_writes clo (wro p hp z hz) g0
      have hk2 : g.outs v e5 k2 := by
        rcases from_cases i1 with ⟨_, e, _⟩ | ⟨_, _, e, i⟩ | ⟨_, _, _, _, _, i⟩ | ⟨_, i, _⟩
        · rw [g1] at e; cases e
        · rw [g1] at e; cases e; exact i
        · exact absurd (i2 ▸ i.1) hh
        · exact absurd (i2 ▸ i) hh
      exact cl.base _ tw_ z ρ k0.o way rfl (fun e => by rw [if_pos e]) ⟨_, _, g0⟩ hh hr v e5 k2 (g1 ▸ hoty) hk2 i2 (fun h => ne ⟨h.1.trans g1.symm, h.2⟩) w1 k1 rb1 tw h1
        (by rw [h2]; exact und_cut (hk ▸ hu) (und_len hu hk)) h2 (by rw [i2]; exact htw) m h3 hes
  refine ⟨?_, ?_, ?_, ?_, ⟨fun o _ ho _ => .inl ho, fun p hp x d k e ho _ => .inr ⟨p, hp, x, d, k, e, ho, rfl⟩⟩, fun r hr => ?_, ?_⟩
  rotate_right 2
  · obtain ⟨h1, h2, h3, _, h5⟩ := hr
    exact ⟨h1, fun h => h2 ((hard' h1).mp h), (by unfold RefT at h3 ⊢; rw [hT h1]; exact h3), h5⟩
  rotate_left 1
  · intro x e r r' he h1 h2
    match e with
    | 0 => exact h1.elim
    | 1 =>
      refine ⟨?_, by omega⟩
      obtain ⟨j, v, i1, i2, i3⟩ := h1
      obtain ⟨j', v', i4, i5, i6⟩ := h2
      have : j = j' := (List.getElem?_inj (List.getElem?_eq_some_iff.mp i1).1 h.gives.nodup).mp (i1.trans i4.symm)
      subst this; rw [i2] at i5; cases i5
      refine refs_one (h.gives.fits j x v i1 i2).1 ?_ i3 i6
      simp only [Cx.exact] at he
      cases ht : c'.f.types.getD x .void <;> simp [ht] at he
      · exact .inl ⟨_, _, rfl⟩
      · exact .inr ⟨_, _, rfl⟩
    | _ + 2 => simp [Cx.exact] at he
  · exact firm_noin h.tab (fun p hp => (h.uses.inner p hp).1) pas inward h.typ.inner cl.noin
  · intro x e r ho hh
    have hh := (hard' (mem ho)).mp hh
    refine ⟨fun hot => ?_, inner0 x e r ho hh⟩
    obtain ⟨y, _, _, h3, h4⟩ := looks hot ho
    rw [hT (mem ho)]; exact (cl.plain h.typ vars h3 h4 hh).2
  · intro p hp q ρ0 o way e1 e2 e3 hg hr x e k0 hot ho ho' ne w k1 rb tw hw hu hk htw m hm hes
    obtain ⟨old, z, hz, hr'⟩ := writes p hp q ρ0 o way e1 e2 e3 hg hr
    have hh : ¬ Hard g k0.o := fun h1 => hg ((hard' old).mpr (ho' ▸ h1))
    obtain ⟨y, hu1, hy, ht, hoty⟩ := looks hot ho
    rw [hT (mem ho)] at htw
    subst ho'
    have nocl := (h.uses.apart p hp).2 _ hu1 z hz y hy
    have told := wro p hp z hz
    have hesT : (p.2.2.isEmpty) = false := by cases e : p.2.2 <;> simp_all
    have hitT : ∀ {L : List Nat}, m ∈ L → L.any p.2.2.contains = true := fun hL => List.any_eq_true.mpr ⟨m, hL, by simpa using hes⟩
    by_cases el : z.loc = y.loc
    · -- By one name here.
      by_cases ex : c.exact z.loc = true
      · obtain ⟨hmeet, hin⟩ := near_marks cl el ex hr' ht hh hu
        have hin := hin k1 tw hw hk htw m hm
        by_cases en : Loc.out x e = p.1
        · have hx' : c'.exact p.1 = false := by
            cases e9 : c'.exact p.1 with
            | false => rfl
            | true => exact absurd ⟨by rw [e1, en], by rw [e1]; exact e9⟩ ne
          have := nocl.2 en hx'
          simp only [below, el, beq_self_eq_true, Bool.true_and, hmeet, Bool.or_true] at this
          rw [← el, if_pos ex, hitT hin] at this; cases this
        · have := nocl.1 en
          have h9 : (insides y.way).any p.2.2.contains = true := hitT (by
            obtain ⟨s, h1, h2⟩ := List.mem_filterMap.mp hin
            exact List.mem_filterMap.mpr ⟨s, List.mem_of_mem_drop h1, h2⟩)
          simp [clash, el, hmeet, h9, hesT] at this
      · have ex : c.exact z.loc = false := by simpa using ex
        have out2 : ∃ v e, y.loc = .out v e := by
          rcases elsewhere ht hh with ⟨v, g1, _⟩ | ⟨v, e5, _, g1, _, _⟩
          · rw [el, g1] at ex; simp [Cx.exact] at ex
          · exact ⟨v, e5, g1⟩
        have h1 := up p hp hz hes hr' ht hoty hh (el ▸ out2) out2 (fun h => by rw [h.2] at ex; cases ex) hw hu hk htw hm
        by_cases en : Loc.out x e = p.1
        · have hx' : c'.exact p.1 = false := by
            cases e9 : c'.exact p.1 with
            | false => rfl
            | true => exact absurd ⟨by rw [e1, en], by rw [e1]; exact e9⟩ ne
          have := nocl.2 en hx'
          simp only [below, el, beq_self_eq_true, Bool.true_and] at this
          rw [← el, ex] at this; simp [hitT h1] at this
        · have := nocl.1 en
          rw [el] at ex
          simp [clash, el, ex, hitT h1, hesT] at this
    · obtain ⟨o1, v, e5, g1⟩ := two hr' ht rfl hh el
      have h1 := up p hp hz hes hr' ht hoty hh o1 ⟨v, e5, g1⟩ (fun h => el h.1) hw hu hk htw hm
      obtain ⟨v', e', g0⟩ := o1
      have tw_ := told_writes clo told g0
      obtain ⟨⟨k2, t2, r2, i1, i2, i3, i4, i5, i6⟩, _, i7⟩ := ht
      have hk2 : g.outs v e5 k2 := by
        rcases from_cases i1 with ⟨_, e, _⟩ | ⟨_, _, e, i⟩ | ⟨_, _, _, _, _, i⟩ | ⟨_, i, _⟩
        · rw [g1] at e; cases e
        · rw [g1] at e; cases e; exact i
        · exact absurd (i2 ▸ i.1) hh
        · exact absurd (i2 ▸ i) hh
      exact cl.other _ tw_ z ρ k0.o way rfl (fun e => by rw [if_pos e]) ⟨_, _, g0⟩ hh hr' v e5 k2 (g1 ▸ hoty) hk2 i2 (fun e => el (e.trans g1.symm)) (r2 ++ w) rb
        (by rw [← List.append_assoc, ← i3]; exact hu) m (g1 ▸ i7 (by rw [g1]; rfl) m h1) hes
  · intro p hp q ρ0 o way e1 e2 e3 hg hr x e k0 hot ho ho' ne w rb hu m hin hes
    obtain ⟨old, z, hz, hr'⟩ := writes p hp q ρ0 o way e1 e2 e3 hg hr
    have hh : ¬ Hard g k0.o := fun h1 => hg ((hard' old).mpr (ho' ▸ h1))
    obtain ⟨y, hu1, hy, ht, hoty⟩ := looks hot ho
    subst ho'
    have en : Loc.out x e ≠ p.1 := fun h => ne (e1.trans h.symm)
    have nocl := ((h.uses.apart p hp).2 _ hu1 z hz y hy).1 en
    have told := wro p hp z hz
    have hesT : (p.2.2.isEmpty) = false := by cases e : p.2.2 <;> simp_all
    have deep : c'.said.inner.any (fun (u, e') => u == Loc.out x e && p.2.2.contains e') = true := List.any_eq_true.mpr ⟨_, hin, by simpa using hes⟩
    by_cases el : z.loc = y.loc
    · by_cases ex : c.exact z.loc = true
      · have hmeet := (near_marks cl el ex hr' ht hh hu).1
        simp only [clash, hesT, deep] at nocl
        simp [el, hmeet] at nocl
      · have ex : c.exact z.loc = false := by simpa using ex
        simp only [clash, hesT, deep] at nocl
        rw [el] at ex; simp [el, ex] at nocl
    · obtain ⟨⟨v', e', g0⟩, v, e5, g1⟩ := two hr' ht rfl hh el
      have tw_ := told_writes clo told g0
      -- The same place, looked up for what it has inside.
      obtain ⟨a, ha, hae⟩ : ∃ a ∈ B { loc := .out x e }, a.loc = y.loc := by
        have : (y.loc, y.way) ∈ (B { loc := .out x e, w := true }).map fun a => (a.loc, a.way) := List.mem_map_of_mem hy
        rw [Bw { loc := .out x e } true] at this
        obtain ⟨a, h1, h2⟩ := List.mem_map.mp this
        exact ⟨a, h1, congrArg Prod.fst h2⟩
      have hin' : (y.loc, m) ∈ g.inner := by
        rcases pas _ hin a ha with h6 | h6
        · rw [hae, g1] at h6; cases h6
        · rw [h.typ.inner, ← hae]; exact h6
      obtain ⟨⟨k2, t2, r2, i1, i2, i3, i4, i5, i6⟩, _, i7⟩ := ht
      have hk2 : g.outs v e5 k2 := by
        rcases from_cases i1 with ⟨_, e, _⟩ | ⟨_, _, e, i⟩ | ⟨_, _, _, _, _, i⟩ | ⟨_, i, _⟩
        · rw [g1] at e; cases e
        · rw [g1] at e; cases e; exact i
        · exact absurd (i2 ▸ i.1) hh
        · exact absurd (i2 ▸ i) hh
      exact cl.other _ tw_ z ρ k0.o way rfl (fun e => by rw [if_pos e]) ⟨_, _, g0⟩ hh hr' v e5 k2 (g1 ▸ hoty) hk2 i2 (fun e => el (e.trans g1.symm)) (r2 ++ w) rb
        (by rw [← List.append_assoc, ← i3]; exact hu) m (g1 ▸ hin') hes
#print axioms Enters.clear
end
end Ku.G
