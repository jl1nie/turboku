import Ku.Gone
/-! # A reference is made -/
namespace Ku.Cover
set_option autoImplicit true
open Ku.Base Ku.Judge
variable {c : Cx} {g : Call} {ρ : Env} {st st' : St} {f f1 f2 : Fact} {a : Base.At} {r : Found} {t : Ty}
/-- Others may be good for nothing now; the rest is known as before, but for numbers. -/
structure Lent (f f' : Fact) : Prop where
  size : f'.vs.size = f.vs.size
  vs : ∀ x, LessV (f.vs.getD x {}) (f'.vs.getD x {})
  outs : ∀ l u, (l, u) ∈ f.outs → ∃ u', (l, u') ∈ f'.outs ∧ LessV u u'
  marks : f'.marks = f.marks
  flags : ∀ p ∈ f'.flags, p ∈ f.flags
  rest : f'.stale = f.stale ∧ f'.old = f.old ∧ f'.renew = f.renew ∧ f'.fresh = f.fresh ∧ f'.last = f.last
  asked : f'.asked = f.asked ∨ f'.asked = none
theorem Lent.refl : Lent f f := ⟨rfl, fun _ => .refl, fun _ u h => ⟨u, h, .refl⟩, rfl, fun _ h => h, ⟨rfl, rfl, rfl, rfl, rfl⟩, .inl rfl⟩
theorem Lent.trans (h : Lent f f1) (k : Lent f1 f2) : Lent f f2 := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := h.rest; obtain ⟨s1, s2, s3, s4, s5⟩ := k.rest
  refine ⟨k.size.trans h.size, fun x => (h.vs x).trans (k.vs x), fun l u hu => ?_, k.marks.trans h.marks, fun p hp => h.flags p (k.flags p hp), ⟨s1.trans r1, s2.trans r2, s3.trans r3, s4.trans r4, s5.trans r5⟩, ?_⟩
  · obtain ⟨u1, h1, h2⟩ := h.outs l u hu; obtain ⟨u2, h3, h4⟩ := k.outs l u1 h1; exact ⟨u2, h3, h2.trans h4⟩
  · rcases k.asked with e | e
    · rw [e]; exact h.asked
    · exact .inr e
theorem Less.lent (h : Less f f1) : Lent f f1 := ⟨h.size, h.vs, h.outs, h.marks, h.flags, ⟨h.rest.1, h.rest.2.1, h.rest.2.2.1, h.rest.2.2.2.1, h.rest.2.2.2.2.2⟩, h.asked⟩
theorem Acted.lent (h : Acted c q es f f1) : Lent f f1 :=
  ⟨h.size, fun x => (h.vs x).1, fun l u hu => by obtain ⟨u', h1, h2, _⟩ := h.outs l u hu; exact ⟨u', h1, h2⟩, h.marks, fun p hp => (h.flags p hp).1, h.rest, h.asked.symm.imp And.left id⟩
theorem Lent.cov (h : Lent f f1) (hc : Cov g ρ st f) (hn : ∃ ν, numOf ρ st ν ∧ Num.Holds f1.nums ν) : Cov g ρ st f1 :=
  have k : Less f { f1 with nums := f.nums } := ⟨h.size, h.vs, h.outs, h.marks, h.flags, ⟨h.rest.1, h.rest.2.1, h.rest.2.2.1, h.rest.2.2.2.1, rfl, h.rest.2.2.2.2⟩, h.asked⟩
  have k := k.cov hc
  ⟨k.size, k.there, k.vars, k.outs, k.marks, k.made, k.classes, k.flags, k.stale, hn, k.last, k.asked, k.since⟩
/-! ## Where it leads -/
theorem along_all (h : Along D false t w s) (ht : tyAt D t s = some v) : Along D true t (w ++ endOf D true v) s := by
  induction s generalizing t w with
  | nil => simp only [tyAt, Option.some.injEq] at ht; subst ht; simp only [Along] at h ⊢; rw [h]; cases t <;> simp [endOf]
  | cons y s ih =>
    cases w with
    | nil => simp [Along] at h
    | cons x w =>
      obtain ⟨h1, u, h2, h3⟩ := h
      simp only [tyAt, h2, Option.bind] at ht
      exact ⟨h1, u, h2, ih h3 ht⟩
theorem idx_any {D : Defs} : tySel D v (.idx i) = tySel D v (.idx j) := by cases v <;> rfl
/-- Seen as a slice of all of it. -/
theorem way_all {l : Loan} (h : Way g ρ l false o way) (ht : tyAt g.S.D (g.T o).ty way = some v) : Way g ρ { l with way := l.way ++ endOf g.S.D true v } true o way := by
  obtain ⟨k, u, s, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨k, u, s, h1, h2, h3, fun _ _ => rfl, h5, along_all h6 ?_⟩
  obtain ⟨v0, h7, h8⟩ := h5
  rw [h3, tyAt_app', h7] at ht
  simp only [Option.bind] at ht
  cases e : k.s.isSome with
  | false => rw [e] at h8; simp at h8; rw [h8]; exact ht
  | true =>
    rw [e] at h8; simp only [ite_true] at h8
    obtain ⟨e0, h9, rfl⟩ := h8
    cases s with
    | nil => have := h4 e rfl; cases this
    | cons z s =>
      cases hw : l.way with
      | nil => rw [hw] at h6; simp [Along] at h6
      | cons x w =>
        rw [hw] at h6
        obtain ⟨_, u', h11, _⟩ := h6
        cases z <;> simp only [tySel] at h11 <;> try simp at h11
        simp only [tyAt] at ht ⊢
        rw [idx_any (j := 0), h9] at ht
        exact ht
/-- The first step on the way by nodes. -/
theorem reach_first {r k : Ref} (h : Reach st r k) : k = r ∨ ∃ (b : Obj) (l : Ref), st.objs[r.o]? = some b ∧ b.arena.isSome = true ∧ l ∈ refs b.val ∧ Reach st l k := by
  induction h with
  | here => exact .inl rfl
  | @on k b l _ h2 h3 h4 ih =>
    rcases ih with rfl | ⟨b0, l0, g1, g2, g3, g4⟩
    · exact .inr ⟨b, l, h2, h3, h4, .here⟩
    · exact .inr ⟨b0, l0, g1, g2, g3, .on g4 h2 h3 h4⟩
/-- What is looked at so: the thing itself, or some of its elements. -/
inductive Shows (st : St) (a : Base.At) : View → Bool → Option (Nat × Nat) → Prop
  | one : Shows st a .one false none
  | sub : as = .one ∨ as = .all ∨ as = .cut → a.s = some (i, n) → i ≤ i' → i' + n' ≤ i + n → Shows st a as true (some (i', n'))
  | all : as = .all ∨ as = .cut → st.read a = .ok v → count v = .ok n → i' + n' ≤ n → Shows st a as false (some (i', n'))
/-- **A reference that is made leads to what is there.** -/
theorem shows_there (h : Found' g ρ st a r t b) (hs : Shows st a as b s) (hx : as = .one ∨ ∃ n u, t = .arr n u ∨ t = .list n u ∨ b = true) : There st ⟨a.o, a.way, w, s, born, false⟩ := by
  obtain ⟨v, h1, h2, h3⟩ := h.here
  have lead : Leads st ⟨a.o, a.way, w, s, born, false⟩ := by
    refine ⟨v, h1, h2, fun i n e j hj => ?_⟩
    dsimp only at e
    cases hs with
    | one => cases e
    | sub _ e1 e2 e3 =>
      cases e
      obtain ⟨i0, n0, e1, e2, e3⟩ : ∃ i0 n0, a.s = some (i0, n0) ∧ i0 ≤ i ∧ i + n ≤ i0 + n0 := ⟨_, _, e1, e2, e3⟩
      rw [e1] at h3; dsimp only at h3
      obtain ⟨_, _, h4⟩ := h3
      obtain ⟨y, h5, h6⟩ := h4 (i + j - i0) (by omega)
      exact ⟨y, by rw [← h5]; congr 2; omega, h6⟩
    | all e0 e1 e2 e3 =>
      cases e
      rw [h1] at e1; cases e1
      cases hq : a.s with
      | some _ => rw [hq] at h3; exact h3.elim
      | none =>
        rw [hq] at h3; dsimp only at h3
        rcases hx with rfl | ⟨n0, u, hx⟩
        · rcases e0 with e0 | e0 <;> cases e0
        have fin : ∀ {l : List Val} {m : Nat}, m ≤ l.length → (∀ (i : Nat) x, i < m → l[i]? = some x → x ≠ .none) → n = n → i + j < m → ∃ y, nth l (i + j) .outside = .ok y ∧ y ≠ .none := by
          intro l m h4 h5 _ h6
          have : i + j < l.length := by omega
          exact ⟨l[i + j], by unfold nth; rw [List.getElem?_eq_getElem this], h5 _ _ h6 (List.getElem?_eq_getElem this)⟩
        rcases hx with rfl | rfl | hx
        · cases h3.2 with
          | none e => cases e
          | arr h4 h5 =>
            simp only [count, Got.ok.injEq] at e2
            simp only [Val.sel]
            exact fin (Nat.le_refl _) (fun i x _ hx => (h5 x (List.mem_of_getElem? hx)).some) rfl (by omega)
          | int h => rcases h with h | h | h <;> simp [Ty.int] at h
          | junk h => rcases h with h | h | h <;> simp [Ty.int] at h
          | code h => rcases h with h | h <;> simp at h
        · cases h3.2 with
          | none e => cases e
          | list h4 h5 h6 =>
            simp only [count, Got.ok.injEq] at e2
            simp only [Val.sel]
            exact fin h5 (fun i x hi hx => (h6 i x (.inr (.inl hi)) hx).some) rfl (by omega)
          | int h => rcases h with h | h | h <;> simp [Ty.int] at h
          | junk h => rcases h with h | h | h <;> simp [Ty.int] at h
          | code h => rcases h with h | h <;> simp at h
        · cases hx
  intro k hk
  rcases reach_first hk with rfl | ⟨b0, l, g1, g2, g3, g4⟩
  · exact lead
  · exact h.good b0 g1 g2 l g3 k g4
/-- **And it is told.** `hi`: what was said of each place. -/
theorem shows_tells (hD : g.S.D = c.D) (h : Found' g ρ st a r t b) (hs : Shows st a as b s) (hx : as = .one ∨ ∃ n u, t = .arr n u ∨ t = .list n u ∨ b = true)
    (hi : ∀ l ∈ (viewed c.D as r).at_, (Still l.loc → insides l.way = []) ∧ (mineOf g l.loc = false → ∀ m ∈ insides l.way, (l.loc, m) ∈ g.inner)) :
    ∃ l ∈ (viewed c.D as r).at_, Tells g ρ l ⟨a.o, a.way, w, s, born, false⟩ := by
  obtain ⟨l, h1, h2⟩ := h.loan
  have key : ∃ l ∈ (viewed c.D as r).at_, Way g ρ l s.isSome a.o a.way := by
    cases hs with
    | one => exact ⟨l, h1, h2⟩
    | sub e0 e1 _ _ =>
      refine ⟨l, ?_, h2⟩
      have hb := h.bare_
      rcases e0 with rfl | rfl | rfl
      · exact h1
      all_goals (unfold viewed; dsimp only; split <;> (try split) <;> simp_all)
    | all e0 _ _ _ =>
      have ht := here_ty h.here
      have h3 := way_all h2 ht
      rw [hD] at h3
      rcases hx with rfl | ⟨n0, u, hx⟩
      · rcases e0 with e0 | e0 <;> cases e0
      have same : endOf c.D true t = [] → Way g ρ l true a.o a.way := fun e => by rw [e, List.append_nil] at h3; exact h3
      have vw : (viewed c.D as r).at_ = match r.ty with | .list _ t => if r.bare || c.D.numbers Defs.deep t then r.at_ else r.at_.map fun l => { l with way := l.way ++ [.run] } | _ => r.at_ := by
        rcases e0 with rfl | rfl <;> (unfold viewed; dsimp only; cases r.ty <;> dsimp only <;> (try split) <;> simp_all)
      rw [vw, h.ty, h.bare_]
      rcases hx with rfl | rfl | hx
      · exact ⟨l, h1, same rfl⟩
      · dsimp only
        by_cases hn : c.D.numbers Defs.deep u = true
        · rw [ite_eq_left (by simp [hn])]; exact ⟨l, h1, same (by simp [endOf, hn])⟩
        · rw [ite_eq_right (by simp [hn])]
          have : endOf c.D true (.list n0 u) = [.run] := by simp [endOf, hn]
          rw [this] at h3
          exact ⟨_, List.mem_map.mpr ⟨l, h1, rfl⟩, h3⟩
      · cases hx
  obtain ⟨l, h3, h4⟩ := key
  exact ⟨l, h3, h4, hi l h3⟩
/-! ## The judge does so -/
/-- What is known of each place where a reference leads. -/
def Firmly (c : Cx) (l : Loan) : Prop := (Still l.loc → insides l.way = []) ∧ (mineB c l.loc = false → ∀ m ∈ insides l.way, (l.loc, m) ∈ c.said.inner)
theorem tri_lendAt {w : Bool} {by_ : List Nat} {l : Loan} : Tri c (fun w => Lent f w.f) (lendAt (if w then .value else .read) by_ l) fun _ w => Lent f w.f ∧ (Still l.loc → insides l.way = []) := by
  unfold lendAt
  refine tri_bind (usableAt_f (F := fun f' => Lent f f')) fun _ => tri_bind (Q := fun _ w => Lent f w.f) ?_ fun _ => ?_
  · cases w
    · exact tri_act_read fun _ _ h k => k.trans h.lent
    · refine tri_act (F := fun f' => Lent f f') fun now f1 h => ?_
      · exact h.trans (acted (c := c) (q := l) (es := []) (f := f1) now by_).lent
  · unfold lone
    refine tri_ite (fun _ => tri_err) fun h => tri_pure fun _ hw => ⟨hw, fun hs => ?_⟩
    cases e : l.loc <;> rw [e] at hs h <;> simp only [Still] at hs <;> simpa using h
theorem tri_insider {l : Loan} : Tri c (fun w => Lent f w.f) (insider l) fun _ w => Lent f w.f ∧ (mineB c l.loc = false → ∀ m ∈ insides l.way, (l.loc, m) ∈ c.said.inner) := by
  unfold insider
  refine by_mineB (tri_ite (fun _ => ?_) fun h => tri_pure fun _ hw => ⟨hw, fun e => absurd e (by simpa using h)⟩)
  exact tri_tell (fun s => ⟨fun _ h => h, fun _ h => mem_un.mpr (.inl h), fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => by first | exact h | exact mem_un.mpr (.inl h) | cases h⟩) fun w h hu => ⟨h, fun _ m hm => hu.inner _ (mem_un.mpr (.inr (List.mem_map.mpr ⟨m, hm, rfl⟩)))⟩
/-- **A reference is made**: what is told of it, and what is known behind it. -/
theorem tri_lend {p : Place} {w : Bool} {as : View} {b : Bool} (hb : Tab c g ρ st) (ht : Typ c g ρ st) (hc : Cov g ρ st f) (hr : Rooted g ρ p.root) (hs : wayTy g.S.D (rootTy c p.root, false) p.way = some (t, b))
    (hi : ∀ i, .elem i ∈ p.way → okIdx c i) (hu : ∀ x, p.root = .var x → (f.vs.getD x {}).has = .full) :
    Tri c (fun w => w.f = f) (lend p w false as) fun G w' => Lent f w'.f ∧ ∃ r, Finds g ρ st p r t b ∧ (∀ l ∈ (viewed c.D as r).at_, Firmly c l) ∧ G.v.has = .full ∧ G.marks = [] ∧
      ∀ l ∈ (viewed c.D as r).at_, ∃ l' ∈ G.v.loans, l'.loc = l.loc ∧ l'.way = l.way := by
  unfold lend
  refine tri_bind (tri_find hb ht hc hr hs hi hu) fun r => by_read ?_
  have hw : ∀ r : Found, (if (w && as != .other && !false) = true then Hit.value else Hit.read) = if (w && as != .other) then .value else .read := fun _ => by simp
  refine tri_bind (Q := fun _ w' => (Lent f w'.f ∧ ∀ l ∈ (viewed c.D as r).at_, (Still l.loc → insides l.way = [])) ∧ Finds g ρ st p r t b) ?_ fun _ => ?_
  · have T : Tri c (fun w' => Lent f w'.f) ((viewed c.D as r).at_.forM (lendAt (if (w && as != .other && !false) = true then .value else .read) (viewed c.D as r).by_)) fun _ w' => Lent f w'.f ∧ ∀ l ∈ (viewed c.D as r).at_, (Still l.loc → insides l.way = []) := by
      rw [hw r]; exact tri_forM fun l _ => tri_lendAt
    exact (tri_pull (P := fun w' => Lent f w'.f) T fun h => T.post fun _ _ h' => ⟨h', h⟩).pre fun w h => ⟨by rw [h.1]; exact .refl, h.2⟩
  · let p0 : Prop := (∀ l ∈ (viewed c.D as r).at_, (Still l.loc → insides l.way = [])) ∧ Finds g ρ st p r t b
    have T : Tri c (fun w' => Lent f w'.f) ((viewed c.D as r).at_.forM insider) fun _ w' => Lent f w'.f ∧ ∀ l ∈ (viewed c.D as r).at_, (mineB c l.loc = false → ∀ m ∈ insides l.way, (l.loc, m) ∈ c.said.inner) := tri_forM fun l _ => tri_insider
    refine tri_bind ((tri_pull (p := p0) (P := fun w' => Lent f w'.f) T fun h => T.post (Q' := fun _ w' => (Lent f w'.f ∧ ∀ l ∈ (viewed c.D as r).at_, (mineB c l.loc = false → ∀ m ∈ insides l.way, (l.loc, m) ∈ c.said.inner)) ∧ p0) fun _ _ h' => ⟨h', h⟩).pre fun w h => ⟨h.1.1, h.1.2, h.2⟩) fun _ => ?_
    refine by_get fun w0 => ?_
    unfold ages
    refine tri_bind (Q := fun _ w' => w' = w0 ∧ (Lent f w'.f ∧ ∀ l ∈ (viewed c.D as r).at_, (mineB c l.loc = false → ∀ m ∈ insides l.way, (l.loc, m) ∈ c.said.inner)) ∧ p0) (by_read (by_get fun w1 => tri_pure fun w' h => h.2)) fun _ => tri_pure fun w' h => ?_
    obtain ⟨_, ⟨h1, h2⟩, h3, h4⟩ := h
    exact ⟨h1, r, h4, fun l hl => ⟨h3 l hl, h2 l hl⟩, rfl, rfl, fun l hl => ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, rfl, rfl⟩⟩
/-! ## The machine does so -/
/-- What the types allow to be seen of it. -/
def Seeable (as : View) (b : Bool) (t : Ty) : Prop := as = .one ∨ (as = .all ∨ as = .cut) ∧ ∃ n u, t = .arr n u ∨ t = .list n u ∨ b = true
/-- **What is made leads to what is there, and it is told.** -/
theorem lend_val {p : Place} {w : Bool} {as : View} {b : Bool} {G : Got} (ht : Typ c g ρ st) (F : Finds g ρ st p r t b) (hv : Seeable as b t) (hl : ∀ l ∈ (viewed c.D as r).at_, Firmly c l) (hh : G.v.has = .full)
    (hG : ∀ l ∈ (viewed c.D as r).at_, ∃ l' ∈ G.v.loans, l'.loc = l.loc ∧ l'.way = l.way) (ok : (Part.lend p w as).make st ρ .none = .ok (v, st')) : Same st st' ∧ v ≠ .none ∧ Val' g ρ st v G.v := by
  simp only [Part.make, bind, St.find] at ok
  obtain ⟨⟨a, s1⟩, h1, ok⟩ := Got.bind_ok ok; obtain ⟨x, h2, ok⟩ := Got.bind_ok ok
  rcases F with F | ⟨a', s1', hs, h3, F⟩
  · rw [F] at h1; cases h1
  rw [h1] at h3; cases h3
  dsimp only at ok
  have h2' := h2; rw [hs.read] at h2'
  -- Nothing but numbers that nobody knows is asked for.
  have key : ∃ s born, Same st st' ∧ v = .ref a.o a.way w s born false ∧ (Shows st a as b s ∨ Zero a ∧ s = some (0, 0)) := by
    have whole : ∀ s0, a.s = some s0 → b = true := fun s0 e => by
      rcases F with F | F
      · obtain ⟨_, _, _, h⟩ := F.here; cases b
        · rw [e] at h; exact h.elim
        · rfl
      · exact F.1
    have alone : a.s = none → b = false := fun e => by
      rcases F with F | F
      · obtain ⟨_, _, _, h⟩ := F.here; cases b
        · rfl
        · rw [e] at h; exact h.elim
      · rw [F.2.2.2] at e; cases e
    have zero : ∀ i n, a.s = some (i, n) → (∀ i' n', i ≤ i' → i' + n' ≤ i + n → (as = .one ∨ as = .all ∨ as = .cut) → Shows st a as b (some (i', n'))) := fun i n e i' n' h4 h5 h6 => by
      cases whole _ e; exact .sub h6 e h4 h5
    rcases hv with rfl | ⟨rfl | rfl, _⟩ <;> dsimp only at ok
    · simp only [Got.ok.injEq, Prod.mk.injEq] at ok; obtain ⟨rfl, rfl⟩ := ok
      refine ⟨_, _, hs, rfl, .inl ?_⟩
      cases e : a.s with
      | none => cases alone e; exact .one
      | some q => exact zero q.1 q.2 e q.1 q.2 (Nat.le_refl _) (Nat.le_refl _) (.inl rfl)
    · obtain ⟨⟨i, n⟩, h6, ok⟩ := Got.bind_ok ok
      simp only [Got.ok.injEq, Prod.mk.injEq] at ok; obtain ⟨rfl, rfl⟩ := ok
      refine ⟨_, _, hs, rfl, .inl ?_⟩
      cases e : a.s with
      | none =>
        rw [e] at h6; obtain ⟨m, h7, h8⟩ := Got.bind_ok h6; cases h8
        cases alone e; exact .all (.inl rfl) h2' h7 (by omega)
      | some q => rw [e] at h6; cases h6; exact zero i n e i n (Nat.le_refl _) (Nat.le_refl _) (.inr (.inl rfl))
    · obtain ⟨⟨i, n⟩, h6, ok⟩ := Got.bind_ok ok
      simp only [Got.ok.injEq, Prod.mk.injEq] at ok; obtain ⟨rfl, rfl⟩ := ok
      refine ⟨_, _, (hs.trans same_coin).trans same_coin, rfl, .inl ?_⟩
      have n1 : ∀ x y : Nat, x % (n + 1) + y % (n - x % (n + 1) + 1) ≤ n := fun x y => by
        have := Nat.mod_lt x (show 0 < n + 1 by omega); have := Nat.mod_lt y (show 0 < n - x % (n + 1) + 1 by omega); omega
      cases e : a.s with
      | none =>
        rw [e] at h6; obtain ⟨m, h7, h8⟩ := Got.bind_ok h6; cases h8
        cases alone e; exact .all (.inr rfl) h2' h7 (by have := n1 (s1.coin.1) (s1.coin.2.coin.1); omega)
      | some q => rw [e] at h6; cases h6; exact zero i n e _ _ (by omega) (by have := n1 (s1.coin.1) (s1.coin.2.coin.1); omega) (.inr (.inr rfl))
  obtain ⟨s, born, k1, rfl, k2⟩ := key
  refine ⟨k1, by simp, ⟨(fun e => by rw [hh] at e; cases e), (fun _ => by simp), fun _ r0 hr => ?_, by simp [codesOf], fun _ r0 hr => ?_⟩⟩
  all_goals
    have hr' := refs_one hr
    have hx : as = .one ∨ ∃ n u, t = .arr n u ∨ t = .list n u ∨ b = true := hv.imp id And.right
    have hi : ∀ l ∈ (viewed c.D as r).at_, (Still l.loc → insides l.way = []) ∧ (mineOf g l.loc = false → ∀ m ∈ insides l.way, (l.loc, m) ∈ g.inner) := fun l h => by
      obtain ⟨h4, h5⟩ := hl l h
      refine ⟨h4, fun e => by rw [ht.inner]; exact h5 (by rw [← e]; cases l.loc <;> simp only [mineB, mineOf, ht.mine])⟩
    rcases F with F | ⟨rfl, F⟩
    · rcases k2 with k2 | ⟨⟨z1, z2, z3⟩, rfl⟩
      · have F' : Found' g ρ st a r t b := ⟨by obtain ⟨v, g1, g2⟩ := F.here; exact ⟨v, by rw [← hs.read]; exact g1, g2⟩, F.ty, F.bare_, F.loan, fun b hb hn k hk => hs.there.mp (F.good b (by rw [hs.objs]; exact hb) hn k hk)⟩
        obtain ⟨l, g1, g2⟩ := shows_tells (w := w) (born := born) ht.D F' k2 hx hi
        obtain ⟨l', g3, g4, g5⟩ := hG l g1
        have g6 : Tells g ρ l' r0 := by rw [hr']; unfold Tells Way at g2 ⊢; rw [g4, g5]; exact g2
        first
          | exact ⟨l', g3, g6⟩
          | exact ⟨l', g3, g6, fun _ => by rw [hr']; exact shows_there F' k2 hx⟩
      · rw [z1, z2] at hr; simp [refs] at hr
    · obtain ⟨z1, z2, z3⟩ := F
      have : s = some (0, 0) := by
        rcases k2 with k2 | ⟨_, k2⟩
        · cases k2 with
          | sub _ e1 e2 e3 =>
            rw [z3] at e1; cases e1
            congr 2 <;> omega
        · exact k2
      rw [z1, z2, this] at hr; simp [refs] at hr
end Ku.Cover
