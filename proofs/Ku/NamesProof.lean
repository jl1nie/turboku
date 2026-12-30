import Ku.Names
/-! # What passes the check of names does not break -/
namespace Ku
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! ## The table of types -/
section types
variable {T : Types}
theorem has_refl (t : Nat) : T.has t t = true := by simp [Types.has]
theorem has_cases {t u : Nat} (h : T.has t u = true) : t = u ∨ (t < T.n ∧ u < T.n) := by
  simp only [Types.has, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with h | h
  · exact .inl h
  · exact .inr h.1
theorem parts_lt {t i u : Nat} (h : (T.parts t)[i]? = some u) : t < T.n := by
  unfold Types.parts at h
  unfold Types.n
  by_cases hl : t < T.defs.length
  · exact hl
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hl)] at h
    simp at h
theorem isEnum_lt {t : Nat} (h : T.isEnum t = true) : t < T.n := by
  unfold Types.isEnum at h
  unfold Types.n
  by_cases hl : t < T.defs.length
  · exact hl
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hl)] at h
    simp at h
theorem elem_lt {t u : Nat} (h : T.elem t = some u) : t < T.n := by
  unfold Types.elem at h
  unfold Types.n
  by_cases hl : t < T.defs.length
  · exact hl
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hl)] at h
    simp at h
structure TGood (T : Types) : Prop where
  part : ∀ {t i u w : Nat}, (T.parts t)[i]? = some u → T.has u w = true → T.has t w = true
  dpart : ∀ {t i u : Nat}, (T.parts t)[i]? = some u → T.deep u = true → T.deep t = true
  slot : ∀ {t s u : Nat}, T.has t s = true → T.elem s = some u → T.nf u = true → T.deep t = true
theorem tgood (h : T.good = true) : TGood T := by
  unfold Types.good at h
  rw [List.all_eq_true] at h
  refine ⟨?_, ?_, ?_⟩
  · intro t i u w hu hw
    have ht := parts_lt hu
    have h1 := h t (List.mem_range.2 ht)
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at h1
    have h2 := h1.1 u (List.mem_of_getElem? hu)
    have hwn : w < T.n := by
      rcases has_cases hw with e | e
      · exact e ▸ h2.1.1
      · exact e.2
    rcases h2.2 w hwn with h3 | h3
    · simp [h3] at hw
    · exact h3
  · intro t i u hu hd
    have ht := parts_lt hu
    have h1 := h t (List.mem_range.2 ht)
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at h1
    have h2 := h1.1 u (List.mem_of_getElem? hu)
    rcases h2.1.2 with h3 | h3
    · simp [h3] at hd
    · exact h3
  · intro t s u hs he hn
    have hsn := elem_lt he
    have ht : t < T.n := by
      rcases has_cases hs with e | e
      · exact e ▸ hsn
      · exact e.1
    have h1 := h t (List.mem_range.2 ht)
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at h1
    rcases h1.2 s hsn with h3 | h3
    · simp [h3] at hs
    · rw [he] at h3
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at h3
      rcases h3 with h3 | h3
      · simp [h3] at hn
      · exact h3
theorem turns_iff {t : Nat} : T.turns t = true ↔ ∃ e, T.isEnum e = true ∧ T.has t e = true := by
  unfold Types.turns
  rw [List.any_eq_true]
  constructor
  · rintro ⟨e, _, h⟩
    rw [Bool.and_eq_true] at h
    exact ⟨e, h⟩
  · rintro ⟨e, h1, h2⟩
    exact ⟨e, List.mem_range.2 (isEnum_lt h1), by rw [h1, h2]; rfl⟩
theorem TGood.tpart (G : TGood T) {t i u : Nat} (h : (T.parts t)[i]? = some u) (hu : T.turns u = true) : T.turns t = true := by
  obtain ⟨e, h1, h2⟩ := turns_iff.1 hu
  exact turns_iff.2 ⟨e, h1, G.part h h2⟩
theorem TGood.npart (G : TGood T) {t i u : Nat} (h : (T.parts t)[i]? = some u) (hu : T.nf u = true) : T.nf t = true := by
  unfold Types.nf at *
  rw [Bool.or_eq_true] at *
  rcases hu with hu | hu
  · exact .inl (G.tpart h hu)
  · exact .inr (G.dpart h hu)
theorem walk_has (G : TGood T) : ∀ (r : List Nat) {t u : Nat}, T.walk t r = some u → T.has t u = true
  | [], t, u, h => by
    simp only [Types.walk, Option.some.injEq] at h
    exact h ▸ has_refl t
  | i :: r, t, u, h => by
    simp only [Types.walk] at h
    split at h
    · next v hv => exact G.part hv (walk_has G r h)
    · cases h
theorem walk_app : ∀ (r r' : List Nat) (t : Nat), T.walk t (r ++ r') = (T.walk t r).bind fun u => T.walk u r'
  | [], r', t => by simp [Types.walk]
  | i :: r, r', t => by
    simp only [List.cons_append, Types.walk]
    split
    · exact walk_app r r' _
    · rfl
end types

/-! ## What always holds -/
abbrev PSet := Loc → Prop
def Base.isG (b : Base) : Prop := ∃ n, b = .g n
def LeB : Base → Base → Prop
  | .g _, _ => True
  | .l a, .l b => a ≤ b
  | .l _, .g _ => False
def tyAt (pr : Prog) (st : State) (x : Loc) : Option Nat :=
  match x.base with
  | .g n => match pr.gty n with
    | some t => pr.types.walk t x.path
    | none => none
  | .l id => pr.types.walk (st.tyL id) x.path
/-- An address that may be used: every enum that it goes through is guarded and has the same version. -/
structure PtrOK (pr : Prog) (st : State) (P : PSet) (q : Ptr) (t : Nat) : Prop where
  ty : tyAt pr st q.loc = some t
  live : st.liveB q.loc.base = true
  gs : ∀ g ∈ q.guards, st.gen g.1 = g.2 ∧ P g.1
structure CellOK (pr : Prog) (st : State) (s : Loc) (c : Ptr) : Prop where
  gs : c.guards = []
  live : st.liveB c.loc.base = true
  le : LeB c.loc.base s.base
  ty : ∃ S U, tyAt pr st s = some S ∧ pr.types.elem S = some U ∧ tyAt pr st c.loc = some U ∧
    (pr.types.nf U = true → c.loc.base.isG ∨ c.loc.base = s.base ∨
      ∃ i j, s.base = .l i ∧ c.loc.base = .l j ∧ j ∈ st.lex i)
/-- `P` are the enums that have a name for what is inside. -/
structure Good (pr : Prog) (st : State) (P : PSet) : Prop where
  mem : ∀ s c, st.cell s = some c → st.liveB s.base = true → CellOK pr st s c
  dead : ∀ i, st.next ≤ i → st.live i = false
  fresh : ∀ x i, x.base = .l i → st.next ≤ i → st.cell x = none
  prot : ∀ q, P q → ∃ i T, q.base = .l i ∧ st.live i = true ∧ tyAt pr st q = some T ∧ pr.types.isEnum T = true
/-- What does not change until a statement ends. -/
structure Step (st st' : State) (P : PSet) : Prop where
  next : st.next ≤ st'.next
  live : ∀ i, i < st.next → st'.live i = st.live i
  ty : ∀ i, i < st.next → st'.tyL i = st.tyL i
  lex : ∀ i, i < st.next → st'.lex i = st.lex i
  dead : ∀ i, st.next ≤ i → st'.live i = false
  gen : ∀ q, P q → st'.gen q = st.gen q
def Outcome (pr : Prog) (st : State) (P : PSet) : Res → Prop
  | .bad => False
  | .out => True
  | .ok st' => Good pr st' P ∧ Step st st' P
/-- Later, as seen by the places before number `b`. -/
structure Later (st : State) (P : PSet) (b : Nat) (st' : State) (P' : PSet) : Prop where
  next : b ≤ st'.next
  live : ∀ i, i < b → st'.live i = st.live i
  ty : ∀ i, i < b → st'.tyL i = st.tyL i
  lex : ∀ i, i < b → st'.lex i = st.lex i
  gen : ∀ q, P q → P' q ∧ st'.gen q = st.gen q
  new : ∀ q, P' q → P q ∨ ∃ i, q.base = .l i ∧ b ≤ i
def ArgsOK (pr : Prog) (F : Nat → Val → State → PSet → Nat → Prop) (st : State) (P : PSet) : List PTy → List Val → Prop
  | [], [] => True
  | .view t :: ps, .ptr q :: vs => (PtrOK pr st P q t ∧ (pr.types.deep t = true → q.loc.base.isG) ∧
      ∀ x, P x → ¬ Loc.Le q.loc x) ∧ ArgsOK pr F st P ps vs
  | .fn k :: ps, .clo e b :: vs => F k (.clo e b) st P st.next ∧ ArgsOK pr F st P ps vs
  | _, _ => False
/-- A closure that may be called: made at a time before `b`, it does not break whenever it is called (within `n` steps),
    and does not change what is guarded. -/
def FOK (pr : Prog) : Nat → Nat → Val → State → PSet → Nat → Prop
  | 0, _, _, _, _, _ => True
  | n+1, k, v, st, P, b => FOK pr n k v st P b ∧
    ∀ e body, v = .clo e body → ∀ st' P' vs, Later st P b st' P' → Good pr st' P' →
      ArgsOK pr (FOK pr n) st' P' (pr.sig k) vs → Outcome pr st' P' (run pr n (e ++ vs) body st')

def RootOK (pr : Prog) (Γ : List Ent) (ρ : List Val) (t : Nat) (w : Loc) : Root → Prop
  | .glob g => w.base = .g g
  | .loc p => ∃ i, ρ[p]? = some (.place i) ∧ w.base = .l i
  | .par p => ∃ q t', ρ[p]? = some (.ptr q) ∧ Γ[p]? = some (.par t') ∧ Loc.Le q.loc w ∧
      (pr.types.deep t = true → w.base.isG)
  | .unk L => w.base.isG ∨ (0 < L ∧ ∃ i, w.base = .l i ∧
      (∀ (j i' : Nat), L ≤ j + 1 → ρ[j]? = some (.place i') → i ≤ i') ∧
      (pr.types.nf t = true → ∃ p, p < L ∧ ρ[p]? = some (.place i)))
def Hit (Γ : List Ent) (ρ : List Val) (w : Loc) : Root → Prop
  | .glob g => w.base = .g g
  | .loc p => ∃ i, ρ[p]? = some (.place i) ∧ w.base = .l i
  | .par p => ∃ q t', ρ[p]? = some (.ptr q) ∧ Γ[p]? = some (.par t') ∧ Loc.Le q.loc w
  | .unk L => w.base.isG ∨ ∃ p i, p < L ∧ ρ[p]? = some (.place i) ∧ w.base = .l i
/-- Changing what `E` says does not change what is guarded. -/
def Avoid (pr : Prog) (Γ : List Ent) (ρ : List Val) (st : State) (P : PSet) (E : List Eff) : Prop :=
  ∀ e ∈ E, ∀ q, P q → ∀ w, Loc.Le w q → tyAt pr st w = some e.ty → ¬ Hit Γ ρ w e.root

def EntOK (pr : Prog) (n cur B : Nat) (Γ : List Ent) (ρ : List Val) (st : State) (P : PSet) (p : Nat) : Ent → Val → Prop
  | .place t, v => ∃ i, v = .place i ∧ st.live i = true ∧ st.tyL i = t ∧ st.lex i = places (ρ.take p) ∧
      (∀ (j i' : Nat), j < p → ρ[j]? = some (.place i') → i' < i) ∧
      (∀ (j : Nat) q i', j < p → ρ[j]? = some (.ptr q) → q.loc.base = .l i' → i' < i) ∧ (cur ≤ p → B ≤ i)
  | .par t, v => ∃ q, v = .ptr q ∧ PtrOK pr st P q t ∧ (pr.types.deep t = true → q.loc.base.isG) ∧
      ∀ i, q.loc.base = .l i → i < B
  | .view x, v => ∃ q, v = .ptr q ∧ PtrOK pr st P q x.ty ∧ RootOK pr Γ ρ x.ty q.loc x.root ∧
      (x.org = .plain → q.guards = []) ∧ (∀ p, x.root = .par p → x.org ≠ .plain)
  | .fn k, v => (∃ e b, v = .clo e b) ∧ FOK pr n k v st P B
structure EnvOK (pr : Prog) (n cur B : Nat) (Γ : List Ent) (ρ : List Val) (st : State) (P : PSet) : Prop where
  len : ρ.length = Γ.length
  b : B ≤ st.next
  ent : ∀ p x, Γ[p]? = some x → ∃ v, ρ[p]? = some v ∧ EntOK pr n cur B Γ ρ st P p x v
def SoundAt (pr : Prog) (n : Nat) : Prop :=
  ∀ cur B Γ ρ s E st P, chk pr cur Γ s = some E → EnvOK pr n cur B Γ ρ st P → Good pr st P →
    Avoid pr Γ ρ st P E → Outcome pr st P (run pr n ρ s st)

/-! ## Small lemmas -/
theorem Loc.Le.refl (a : Loc) : Loc.Le a a := ⟨rfl, List.prefix_refl _⟩
theorem Loc.Le.trans {a b c : Loc} (h : Loc.Le a b) (h' : Loc.Le b c) : Loc.Le a c :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩
theorem Loc.le_sub (a : Loc) (i : Nat) : Loc.Le a (a.sub i) := ⟨rfl, List.prefix_append _ _⟩
theorem tyAt_same {pr : Prog} {st st' : State} {x : Loc} (h : ∀ i, x.base = .l i → st'.tyL i = st.tyL i) :
    tyAt pr st' x = tyAt pr st x := by
  unfold tyAt
  split
  · rfl
  · next i hi => rw [h i hi]
theorem tyAt_sub {pr : Prog} {st : State} {x : Loc} {t i u : Nat} (h : tyAt pr st x = some t)
    (hu : (pr.types.parts t)[i]? = some u) : tyAt pr st (x.sub i) = some u := by
  unfold tyAt Loc.sub at *
  simp only
  split at h
  · next n hn =>
    split at h
    · next t' ht => simp only [hn, ht, walk_app, h, Option.bind_some, Types.walk, hu]
    · cases h
  · next id hn => simp only [hn, walk_app, h, Option.bind_some, Types.walk, hu]
theorem tyAt_le {pr : Prog} (G : TGood pr.types) {st : State} {w q : Loc} {t u : Nat} (hl : Loc.Le w q)
    (hw : tyAt pr st w = some u) (hq : tyAt pr st q = some t) : pr.types.has u t = true := by
  obtain ⟨hb, r, hr⟩ := hl
  unfold tyAt at *
  rw [← hr] at hq
  rw [← hb] at hq
  split at hw
  · next n hn =>
    simp only [hn] at hq
    split at hw
    · next t' ht =>
      simp only [ht, walk_app, hw, Option.bind_some] at hq
      exact walk_has G r hq
    · cases hw
  · next id hn =>
    simp only [hn, walk_app, hw, Option.bind_some] at hq
    exact walk_has G r hq
theorem Step.refl {pr : Prog} {st : State} {P : PSet} (g : Good pr st P) : Step st st P :=
  ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, g.dead, fun _ _ => rfl⟩
theorem Step.trans {a b c : State} {P : PSet} (h : Step a b P) (h' : Step b c P) : Step a c P where
  next := Nat.le_trans h.next h'.next
  live i hi := (h'.live i (Nat.lt_of_lt_of_le hi h.next)).trans (h.live i hi)
  ty i hi := (h'.ty i (Nat.lt_of_lt_of_le hi h.next)).trans (h.ty i hi)
  lex i hi := (h'.lex i (Nat.lt_of_lt_of_le hi h.next)).trans (h.lex i hi)
  dead i hi := by
    by_cases hb : i < b.next
    · rw [h'.live i hb]; exact h.dead i hi
    · exact h'.dead i (Nat.le_of_not_lt hb)
  gen q hq := (h'.gen q hq).trans (h.gen q hq)
theorem Outcome.bind {pr : Prog} {st : State} {P : PSet} {r : Res} {f : State → Res} (h : Outcome pr st P r)
    (hf : ∀ s, Good pr s P → Step st s P → Outcome pr s P (f s)) : Outcome pr st P (r.bind f) := by
  cases r with
  | bad => exact h
  | out => trivial
  | ok s =>
    have h1 := hf s h.1 h.2
    simp only [Res.bind]
    cases hr : f s with
    | bad => rw [hr] at h1; exact h1
    | out => trivial
    | ok s' => rw [hr] at h1; exact ⟨h1.1, h.2.trans h1.2⟩
theorem Later.trans {a b c : State} {P Q R : PSet} {n m : Nat} (hm : n ≤ m) (h : Later a P n b Q) (h' : Later b Q m c R) :
    Later a P n c R where
  next := Nat.le_trans hm h'.next
  live i hi := (h'.live i (Nat.lt_of_lt_of_le hi hm)).trans (h.live i hi)
  ty i hi := (h'.ty i (Nat.lt_of_lt_of_le hi hm)).trans (h.ty i hi)
  lex i hi := (h'.lex i (Nat.lt_of_lt_of_le hi hm)).trans (h.lex i hi)
  gen q hq := ⟨(h'.gen q (h.gen q hq).1).1, (h'.gen q (h.gen q hq).1).2.trans (h.gen q hq).2⟩
  new q hq := by
    rcases h'.new q hq with h1 | ⟨i, h1, h2⟩
    · exact h.new q h1
    · exact .inr ⟨i, h1, Nat.le_trans hm h2⟩
theorem Later.refl {st : State} {P : PSet} {b : Nat} (h : b ≤ st.next) : Later st P b st P :=
  ⟨h, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ hq => ⟨hq, rfl⟩, fun _ hq => .inl hq⟩
theorem Step.later {st st' : State} {P : PSet} {b : Nat} (h : Step st st' P) (hb : b ≤ st.next) : Later st P b st' P where
  next := Nat.le_trans hb h.next
  live i hi := h.live i (Nat.lt_of_lt_of_le hi hb)
  ty i hi := h.ty i (Nat.lt_of_lt_of_le hi hb)
  lex i hi := h.lex i (Nat.lt_of_lt_of_le hi hb)
  gen q hq := ⟨hq, h.gen q hq⟩
  new _ hq := .inl hq
theorem FOK.later {pr : Prog} : ∀ {n k v st P b st' P' b'}, FOK pr n k v st P b → b ≤ b' → Later st P b st' P' →
    FOK pr n k v st' P' b'
  | 0, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _+1, _, _, _, _, _, _, _, _, h, hb, hl =>
    ⟨FOK.later h.1 hb hl, fun e body hv s Q vs h1 h2 h3 => h.2 e body hv s Q vs (hl.trans hb h1) h2 h3⟩
theorem FOK.down {pr : Prog} {n k v st P b} (h : FOK pr (n+1) k v st P b) : FOK pr n k v st P b := h.1
theorem places_mem {ρ : List Val} {i : Nat} (h : i ∈ places ρ) : ∃ p : Nat, ρ[p]? = some (.place i) := by
  unfold places at h
  rw [List.mem_filterMap] at h
  obtain ⟨v, hv, he⟩ := h
  obtain ⟨p, hp⟩ := List.getElem?_of_mem hv
  refine ⟨p, ?_⟩
  cases v with
  | place j => simp only [Option.some.injEq] at he; rw [hp, he]
  | ptr _ => cases he
  | clo _ _ => cases he
theorem mem_places {ρ : List Val} {i p : Nat} (h : ρ[p]? = some (.place i)) : i ∈ places ρ := by
  unfold places
  rw [List.mem_filterMap]
  exact ⟨_, List.mem_of_getElem? h, rfl⟩
theorem live_lt {pr : Prog} {st : State} {P : PSet} (g : Good pr st P) {i : Nat} (h : st.live i = true) : i < st.next := by
  by_cases hb : i < st.next
  · exact hb
  · rw [g.dead i (Nat.le_of_not_lt hb)] at h; cases h

/-! ## The row of variables -/
theorem EnvOK.place_of {pr : Prog} {n cur B Γ ρ st P} (h : EnvOK pr n cur B Γ ρ st P) {p i : Nat}
    (hp : ρ[p]? = some (.place i)) : ∃ t, Γ[p]? = some (.place t) ∧ EntOK pr n cur B Γ ρ st P p (.place t) (.place i) := by
  have hlt : p < Γ.length := by
    rw [← h.len]; exact (List.getElem?_eq_some_iff.1 hp).1
  obtain ⟨v, hv, he⟩ := h.ent p Γ[p] (List.getElem?_eq_getElem hlt)
  rw [hp, Option.some.injEq] at hv
  subst hv
  cases hx : Γ[p] with
  | place t => rw [hx] at he; exact ⟨t, by rw [List.getElem?_eq_getElem hlt, hx], he⟩
  | par t => rw [hx] at he; obtain ⟨q, hq, _⟩ := he; cases hq
  | view x => rw [hx] at he; obtain ⟨q, hq, _⟩ := he; cases hq
  | fn k => rw [hx] at he; obtain ⟨⟨e, b, hq⟩, _⟩ := he; cases hq
theorem EnvOK.place_live {pr : Prog} {n cur B Γ ρ st P} (h : EnvOK pr n cur B Γ ρ st P) {p i : Nat}
    (hp : ρ[p]? = some (.place i)) : st.live i = true := by
  obtain ⟨t, _, j, hj, hl, _⟩ := h.place_of hp
  cases hj; exact hl
theorem EnvOK.place_lt {pr : Prog} {n cur B Γ ρ st P} (h : EnvOK pr n cur B Γ ρ st P) {p p' i i' : Nat}
    (hp : ρ[p]? = some (.place i)) (hp' : ρ[p']? = some (.place i')) (hl : p' < p) : i' < i := by
  obtain ⟨t, _, j, hj, _, _, _, ho, _⟩ := h.place_of hp
  cases hj; exact ho p' i' hl hp'
theorem EnvOK.place_inj {pr : Prog} {n cur B Γ ρ st P} (h : EnvOK pr n cur B Γ ρ st P) {p p' i : Nat}
    (hp : ρ[p]? = some (.place i)) (hp' : ρ[p']? = some (.place i)) : p = p' := by
  rcases Nat.lt_trichotomy p p' with hl | hl | hl
  · exact absurd (h.place_lt hp' hp hl) (Nat.lt_irrefl _)
  · exact hl
  · exact absurd (h.place_lt hp hp' hl) (Nat.lt_irrefl _)
theorem PtrOK.later {pr : Prog} {st st' : State} {P P' : PSet} {b : Nat} {q : Ptr} {t : Nat} (h : PtrOK pr st P q t)
    (hl : Later st P b st' P') (hb : ∀ i, q.loc.base = .l i → i < b) : PtrOK pr st' P' q t where
  ty := by rw [tyAt_same fun i hi => hl.ty i (hb i hi)]; exact h.ty
  live := by
    have h1 := h.live
    cases hq : q.loc.base with
    | g _ => rfl
    | l i => rw [hq] at h1; exact (hl.live i (hb i hq)).trans h1
  gs g hg := ⟨((hl.gen _ (h.gs g hg).2).2).trans (h.gs g hg).1, (hl.gen _ (h.gs g hg).2).1⟩
theorem PtrOK.old {pr : Prog} {st : State} {P P' : PSet} {q : Ptr} {t : Nat} (h : PtrOK pr st P q t) (g : Good pr st P') :
    ∀ i, q.loc.base = .l i → i < st.next := by
  intro i hi
  have h1 := h.live
  rw [hi] at h1
  exact live_lt g h1
/-- The row of variables stays good at a later time. -/
theorem EnvOK.later {pr : Prog} {n cur B Γ ρ st P st' P'} (h : EnvOK pr n cur B Γ ρ st P) (g : Good pr st P)
    (hl : ∀ b, b ≤ B → Later st P b st' P') (ho : ∀ i, i < st.next → st'.live i = st.live i ∧ st'.tyL i = st.tyL i ∧ st'.lex i = st.lex i)
    (hn : st.next ≤ st'.next) : EnvOK pr n cur B Γ ρ st' P' where
  len := h.len
  b := Nat.le_trans h.b hn
  ent p x hx := by
    obtain ⟨v, hv, he⟩ := h.ent p x hx
    refine ⟨v, hv, ?_⟩
    have hP : ∀ {q t}, PtrOK pr st P q t → PtrOK pr st' P' q t := by
      intro q t hq
      have hB := hl B (Nat.le_refl _)
      have := hq.old g
      refine ⟨?_, ?_, fun g' hg => ⟨((hB.gen _ (hq.gs g' hg).2).2).trans (hq.gs g' hg).1, (hB.gen _ (hq.gs g' hg).2).1⟩⟩
      · rw [tyAt_same fun i hi => (ho i (this i hi)).2.1]; exact hq.ty
      · have h1 := hq.live
        cases hb : q.loc.base with
        | g _ => rfl
        | l i => rw [hb] at h1; exact (ho i (this i hb)).1.trans h1
    cases x with
    | place t =>
      obtain ⟨i, h1, h2, h3, h4, h5, h6, h7⟩ := he
      have hi := live_lt g h2
      exact ⟨i, h1, (ho i hi).1.trans h2, (ho i hi).2.1.trans h3, (ho i hi).2.2.trans h4, h5, h6, h7⟩
    | par t =>
      obtain ⟨q, h1, h2, h3, h4⟩ := he
      exact ⟨q, h1, hP h2, h3, h4⟩
    | view y =>
      obtain ⟨q, h1, h2, h3, h4⟩ := he
      exact ⟨q, h1, hP h2, h3, h4⟩
    | fn k => exact ⟨he.1, he.2.later (Nat.le_refl _) (hl B (Nat.le_refl _))⟩
theorem EnvOK.step {pr : Prog} {n cur B Γ ρ st P st'} (h : EnvOK pr n cur B Γ ρ st P) (g : Good pr st P)
    (hs : Step st st' P) : EnvOK pr n cur B Γ ρ st' P :=
  h.later g (fun _ hb => hs.later (Nat.le_trans hb h.b)) (fun i hi => ⟨hs.live i hi, hs.ty i hi, hs.lex i hi⟩) hs.next
theorem EnvOK.down {pr : Prog} {n cur B Γ ρ st P} (h : EnvOK pr (n+1) cur B Γ ρ st P) : EnvOK pr n cur B Γ ρ st P where
  len := h.len
  b := h.b
  ent p x hx := by
    obtain ⟨v, hv, he⟩ := h.ent p x hx
    refine ⟨v, hv, ?_⟩
    cases x with
    | place t => exact he
    | par t => exact he
    | view y => exact he
    | fn k => exact ⟨he.1, he.2.down⟩
theorem get_app_lt {α} {l l' : List α} {p : Nat} {x : α} (h : l[p]? = some x) : (l ++ l')[p]? = some x := by
  have := (List.getElem?_eq_some_iff.1 h).1
  rw [List.getElem?_append_left this]; exact h
theorem get_app {α} {l l' : List α} {p : Nat} {x : α} (h : (l ++ l')[p]? = some x) :
    l[p]? = some x ∨ (l.length ≤ p ∧ l'[p - l.length]? = some x) := by
  by_cases hp : p < l.length
  · rw [List.getElem?_append_left hp] at h; exact .inl h
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hp)] at h; exact .inr ⟨Nat.le_of_not_lt hp, h⟩
theorem RootOK.app {pr : Prog} {Γ Γ' ρ ρ' t w r} (h : RootOK pr Γ ρ t w r)
    (hn : ∀ (i i' p : Nat), w.base = .l i → ρ'[p]? = some (.place i') → i ≤ i') : RootOK pr (Γ ++ Γ') (ρ ++ ρ') t w r := by
  cases r with
  | glob g => exact h
  | loc p => obtain ⟨i, h1, h2⟩ := h; exact ⟨i, get_app_lt h1, h2⟩
  | par p => obtain ⟨q, t', h1, h2, h3⟩ := h; exact ⟨q, t', get_app_lt h1, get_app_lt h2, h3⟩
  | unk L =>
    rcases h with h | ⟨h0, i, h1, h2, h3⟩
    · exact .inl h
    · refine .inr ⟨h0, i, h1, ?_, fun hh => ?_⟩
      · intro j i' hj hh
        rcases get_app hh with hh | ⟨_, hh⟩
        · exact h2 j i' hj hh
        · exact hn i i' _ h1 hh
      · obtain ⟨p, hp, hq⟩ := h3 hh; exact ⟨p, hp, get_app_lt hq⟩
/-- One more variable. -/
theorem EnvOK.push {pr : Prog} {n cur B Γ ρ st P x v} (h : EnvOK pr n cur B Γ ρ st P)
    (hn : ∀ i', v = .place i' → ∀ i, st.live i = true → i ≤ i')
    (hx : EntOK pr n cur B (Γ ++ [x]) (ρ ++ [v]) st P ρ.length x v) : EnvOK pr n cur B (Γ ++ [x]) (ρ ++ [v]) st P where
  len := by simp [h.len]
  b := h.b
  ent p y hy := by
    have hn' : ∀ {q t}, PtrOK pr st P q t → ∀ (i i' p : Nat), q.loc.base = .l i → [v][p]? = some (.place i') → i ≤ i' := by
      intro q t hq i i' p hi hp
      have hv : v = .place i' := by
        cases p with
        | zero => simpa using hp
        | succ p => simp at hp
      have hl := hq.live
      rw [hi] at hl
      exact hn i' hv i hl
    rcases get_app hy with hy | ⟨hp, hy⟩
    · obtain ⟨w, hw, he⟩ := h.ent p y hy
      have hpl : p < ρ.length := (List.getElem?_eq_some_iff.1 hw).1
      refine ⟨w, get_app_lt hw, ?_⟩
      cases y with
      | place t =>
        obtain ⟨i, h1, h2, h3, h4, h5, h6, h7⟩ := he
        refine ⟨i, h1, h2, h3, ?_, ?_, ?_, h7⟩
        · rw [List.take_append_of_le_length (Nat.le_of_lt hpl)]; exact h4
        · intro j i' hj hh
          rw [List.getElem?_append_left (Nat.lt_trans hj hpl)] at hh
          exact h5 j i' hj hh
        · intro j q i' hj hh
          rw [List.getElem?_append_left (Nat.lt_trans hj hpl)] at hh
          exact h6 j q i' hj hh
      | par t => exact he
      | view z =>
        obtain ⟨q, h1, h2, h3, h4⟩ := he
        exact ⟨q, h1, h2, h3.app (hn' h2), h4⟩
      | fn k => exact he
    · rw [← h.len] at hp hy
      have h0 : p - ρ.length = 0 := by
        cases hd : p - ρ.length with
        | zero => rfl
        | succ m => rw [hd] at hy; simp at hy
      have hpe : p = ρ.length := by omega
      subst hpe
      simp at hy
      subst hy
      exact ⟨v, by simp, hx⟩

/-! ## Expressions -/
theorem RootOK.sub {pr : Prog} (G : TGood pr.types) {Γ ρ t w r i u} (h : RootOK pr Γ ρ t w r)
    (hu : (pr.types.parts t)[i]? = some u) : RootOK pr Γ ρ u (w.sub i) r := by
  cases r with
  | glob g => exact h
  | loc p => exact h
  | par p =>
    obtain ⟨q, t', h1, h2, h3, h4⟩ := h
    exact ⟨q, t', h1, h2, h3.trans (Loc.le_sub w i), fun hd => h4 (G.dpart hu hd)⟩
  | unk L =>
    rcases h with h | ⟨h0, j, h1, h2, h3⟩
    · exact .inl h
    · exact .inr ⟨h0, j, h1, h2, fun hh => h3 (G.npart hu hh)⟩
theorem RootOK.hit {pr : Prog} {Γ ρ t w r} (h : RootOK pr Γ ρ t w r) (ht : pr.types.turns t = true) : Hit Γ ρ w r := by
  cases r with
  | glob g => exact h
  | loc p => exact h
  | par p => obtain ⟨q, t', h1, h2, h3, _⟩ := h; exact ⟨q, t', h1, h2, h3⟩
  | unk L =>
    rcases h with h | ⟨_, j, h1, _, h3⟩
    · exact .inl h
    · obtain ⟨p, hp, hq⟩ := h3 (by simp [Types.nf, ht])
      exact .inr ⟨p, j, hp, hq, h1⟩
theorem evalO_ok {pr : Prog} (G : TGood pr.types) {n cur B Γ ρ st P} (h : EnvOK pr n cur B Γ ρ st P) :
    ∀ {o v}, typO pr Γ o = some v → ∃ q, evalO ρ o = some q ∧ PtrOK pr st P q v.ty ∧ RootOK pr Γ ρ v.ty q.loc v.root ∧
      (v.org = .plain → q.guards = []) ∧ (∀ p, v.root = .par p → v.org ≠ .plain)
  | .glob g, v, hv => by
    simp only [typO] at hv
    split at hv
    · next t ht =>
      cases hv
      refine ⟨_, rfl, ⟨?_, rfl, ?_⟩, rfl, fun _ => rfl, fun _ hh => by cases hh⟩
      · simp [tyAt, ht, Types.walk]
      · intro g hg; cases hg
    · cases hv
  | .var p, v, hv => by
    simp only [typO] at hv
    split at hv
    · next t ht =>
      cases hv
      obtain ⟨w, hw, i, h1, h2, h3, _⟩ := h.ent _ _ ht
      subst h1
      refine ⟨⟨⟨.l i, []⟩, []⟩, by simp [evalO, hw], ⟨?_, h2, ?_⟩, ⟨i, hw, rfl⟩, fun _ => rfl, fun _ hh => by cases hh⟩
      · simp [tyAt, h3, Types.walk]
      · intro g hg; cases hg
    · next t ht =>
      cases hv
      obtain ⟨w, hw, q, h1, h2, h3, _⟩ := h.ent _ _ ht
      subst h1
      exact ⟨q, by simp [evalO, hw], h2, ⟨q, t, hw, ht, Loc.Le.refl _, h3⟩, (fun hh => by cases hh), fun _ _ hh => by cases hh⟩
    · next x ht =>
      cases hv
      obtain ⟨w, hw, q, h1, h2, h3, h4⟩ := h.ent _ _ ht
      subst h1
      exact ⟨q, by simp [evalO, hw], h2, h3, h4⟩
    · cases hv
  | .fld o i, v, hv => by
    simp only [typO] at hv
    split at hv
    · next x hx =>
      split at hv
      · cases hv
      · split at hv
        · next u hu =>
          cases hv
          obtain ⟨q, h1, h2, h3, h4⟩ := evalO_ok G h hx
          exact ⟨⟨q.loc.sub i, q.guards⟩, by simp [evalO, h1], ⟨tyAt_sub h2.ty hu, h2.live, h2.gs⟩, h3.sub G hu, h4⟩
        · cases hv
    · cases hv
theorem PtrOK.valid {pr : Prog} {st P q t} (h : PtrOK pr st P q t) : st.valid q = true := by
  unfold State.valid
  rw [h.live, Bool.true_and, List.all_eq_true]
  intro g hg
  rw [(h.gs g hg).1]
  exact beq_self_eq_true _
theorem withPtr_ok {pr : Prog} (G : TGood pr.types) {n cur B Γ ρ st P} (h : EnvOK pr n cur B Γ ρ st P) {o v f}
    (hv : typO pr Γ o = some v)
    (hf : ∀ q, PtrOK pr st P q v.ty → RootOK pr Γ ρ v.ty q.loc v.root → (v.org = .plain → q.guards = []) ∧ (∀ p, v.root = .par p → v.org ≠ .plain) → Outcome pr st P (f q)) :
    Outcome pr st P (withPtr ρ st o f) := by
  obtain ⟨q, h1, h2, h3, h4⟩ := evalO_ok G h hv
  simp only [withPtr, h1, h2.valid, if_true]
  exact hf q h2 h3 h4

/-! ## Single steps -/
theorem CellOK.same {pr : Prog} {st st' : State} {s c} (h : CellOK pr st s c) (hs : st.liveB s.base = true)
    (hl : ∀ i, st.live i = true → (s.base = .l i ∨ c.loc.base = .l i) → st'.live i = true ∧ st'.tyL i = st.tyL i ∧ st'.lex i = st.lex i) :
    CellOK pr st' s c := by
  have hsi : ∀ i, s.base = .l i → st'.live i = true ∧ st'.tyL i = st.tyL i ∧ st'.lex i = st.lex i := by
    intro i hi
    rw [hi] at hs
    exact hl i hs (.inl hi)
  have hci : ∀ i, c.loc.base = .l i → st'.live i = true ∧ st'.tyL i = st.tyL i ∧ st'.lex i = st.lex i := by
    intro i hi
    have := h.live
    rw [hi] at this
    exact hl i this (.inr hi)
  refine ⟨h.gs, ?_, h.le, ?_⟩
  · cases hb : c.loc.base with
    | g _ => rfl
    | l i => exact (hci i hb).1
  · obtain ⟨S, U, h1, h2, h3, h4⟩ := h.ty
    refine ⟨S, U, ?_, h2, ?_, fun hh => ?_⟩
    · rw [tyAt_same fun i hi => (hsi i hi).2.1]; exact h1
    · rw [tyAt_same fun i hi => (hci i hi).2.1]; exact h3
    · rcases h4 hh with h5 | h5 | ⟨i, j, h5, h6, h7⟩
      · exact .inl h5
      · exact .inr (.inl h5)
      · exact .inr (.inr ⟨i, j, h5, h6, by rw [(hsi i h5).2.2]; exact h7⟩)
theorem write_ok {pr : Prog} {st : State} {P : PSet} {w : Loc} (g : Good pr st P) (h : ∀ q, P q → ¬ Loc.Le w q) :
    Outcome pr st P (.ok (st.write w)) := by
  refine ⟨⟨?_, g.dead, ?_, g.prot⟩, ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, g.dead, ?_⟩⟩
  · intro s c hc hl
    simp only [State.write] at hc
    split at hc
    · cases hc
    · exact (g.mem s c hc hl).same hl fun i hi _ => ⟨hi, rfl, rfl⟩
  · intro x i hx hi
    simp only [State.write]
    split
    · rfl
    · exact g.fresh x i hx hi
  · intro q hq
    simp only [State.write, h q hq, if_false]
theorem put_ok {pr : Prog} {st : State} {P : PSet} {w : Loc} {c : Ptr} (g : Good pr st P) (hw : st.liveB w.base = true)
    (h : CellOK pr st w c) : Outcome pr st P (.ok (st.put w c)) := by
  refine ⟨⟨?_, g.dead, ?_, g.prot⟩, ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, g.dead, fun _ _ => rfl⟩⟩
  · intro s c' hc hl
    simp only [State.put] at hc
    split at hc
    · next he => cases hc; subst he; exact h.same hl fun i hi _ => ⟨hi, rfl, rfl⟩
    · exact (g.mem s c' hc hl).same hl fun i hi _ => ⟨hi, rfl, rfl⟩
  · intro x i hx hi
    simp only [State.put]
    split
    · next he =>
      subst he
      rw [hx] at hw
      simp only [State.liveB] at hw
      rw [g.dead i hi] at hw; cases hw
    · exact g.fresh x i hx hi
theorem coin_ok {pr : Prog} {st : State} {P : PSet} (g : Good pr st P) : Good pr st.coin.2 P ∧ Step st st.coin.2 P := by
  unfold State.coin
  split
  · exact ⟨g, Step.refl g⟩
  · refine ⟨⟨?_, g.dead, g.fresh, g.prot⟩, ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, g.dead, fun _ _ => rfl⟩⟩
    intro s c hc hl
    exact (g.mem s c hc hl).same hl fun i hi _ => ⟨hi, rfl, rfl⟩
theorem alloc_ok {pr : Prog} {st : State} {P : PSet} (g : Good pr st P) (t : Nat) (lx : List Nat) :
    Good pr (st.alloc t lx) P := by
  have ho : ∀ i, st.live i = true → (st.alloc t lx).live i = true ∧ (st.alloc t lx).tyL i = st.tyL i ∧ (st.alloc t lx).lex i = st.lex i := by
    intro i hi
    have := Nat.ne_of_lt (live_lt g hi)
    simp [State.alloc, this, hi]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s c hc hl
    simp only [State.alloc] at hc
    have hl' : st.liveB s.base = true := by
      cases hb : s.base with
      | g _ => rfl
      | l i =>
        by_cases hi : i = st.next
        · rw [g.fresh s i hb (Nat.le_of_eq hi.symm)] at hc; cases hc
        · rw [hb] at hl; simpa [State.liveB, State.alloc, hi] using hl
    exact (g.mem s c hc hl').same hl' fun i hi _ => ho i hi
  · intro i hi
    simp only [State.alloc] at hi ⊢
    rw [if_neg (by omega)]
    exact g.dead i (by omega)
  · intro x i hx hi
    simp only [State.alloc] at hi ⊢
    exact g.fresh x i hx (by omega)
  · intro q hq
    obtain ⟨i, T, h1, h2, h3, h4⟩ := g.prot q hq
    refine ⟨i, T, h1, (ho i h2).1, ?_, h4⟩
    rw [tyAt_same fun j hj => ?_]
    · exact h3
    · rw [h1] at hj; cases hj; exact (ho _ h2).2.1
/-- The end of a block. -/
theorem kill_ok {pr : Prog} {st s : State} {P : PSet} {t : Nat} {lx : List Nat} (g : Good pr st P)
    (h1 : Good pr s P) (h2 : Step (st.alloc t lx) s P) : Outcome pr st P (.ok (s.kill st.next)) := by
  have hold : ∀ i, i < st.next → s.live i = st.live i ∧ s.tyL i = st.tyL i ∧ s.lex i = st.lex i := by
    intro i hi
    have hi' : i < (st.alloc t lx).next := by simp only [State.alloc]; omega
    have hne : i ≠ st.next := by omega
    refine ⟨(h2.live i hi').trans ?_, (h2.ty i hi').trans ?_, (h2.lex i hi').trans ?_⟩ <;> simp [State.alloc, hne]
  have hdead : ∀ i, st.next ≤ i → (s.kill st.next).live i = false := by
    intro i hi
    simp only [State.kill]
    by_cases he : i = st.next
    · rw [if_pos he]
    · rw [if_neg he]; exact h2.dead i (by simp only [State.alloc]; omega)
  have hnext : st.next ≤ s.next := Nat.le_trans (by simp only [State.alloc]; omega) h2.next
  have hk : ∀ i, i ≠ st.next → s.live i = true → (s.kill st.next).live i = true ∧ (s.kill st.next).tyL i = s.tyL i ∧ (s.kill st.next).lex i = s.lex i := by
    intro i hi hl
    simp [State.kill, hi, hl]
  refine ⟨⟨?_, ?_, h1.fresh, ?_⟩, ⟨hnext, ?_, fun i hi => (hold i hi).2.1, fun i hi => (hold i hi).2.2, hdead, ?_⟩⟩
  · intro x c hc hl
    have hx : ∀ i, x.base = .l i → i < st.next := by
      intro i hi
      by_cases hb : i < st.next
      · exact hb
      · rw [hi] at hl
        have := hdead i (Nat.le_of_not_lt hb)
        simp only [State.liveB] at hl
        rw [this] at hl; cases hl
    have hl' : s.liveB x.base = true := by
      cases hb : x.base with
      | g _ => rfl
      | l i =>
        have := hx i hb
        rw [hb] at hl
        simp only [State.liveB, State.kill] at hl ⊢
        rwa [if_neg (by omega)] at hl
    have hc' := h1.mem x c hc hl'
    refine hc'.same hl' fun i hi hor => hk i ?_ hi
    rcases hor with hor | hor
    · exact Nat.ne_of_lt (hx i hor)
    · have hle := hc'.le
      rw [hor] at hle
      cases hb : x.base with
      | g _ => rw [hb] at hle; exact hle.elim
      | l j => rw [hb] at hle; exact Nat.ne_of_lt (Nat.lt_of_le_of_lt hle (hx j hb))
  · intro i hi
    exact hdead i (Nat.le_trans hnext hi)
  · intro q hq
    obtain ⟨i, T, e1, e2, e3, e4⟩ := g.prot q hq
    have hi := live_lt g e2
    refine ⟨i, T, e1, (hk i (Nat.ne_of_lt hi) ((hold i hi).1.trans e2)).1, ?_, e4⟩
    rw [tyAt_same fun j hj => ?_]
    · exact e3
    · rw [e1] at hj; cases hj; exact (hold _ hi).2.1
  · intro i hi
    simp only [State.kill]
    rw [if_neg (by omega)]
    exact (hold i hi).1
  · intro q hq
    exact h2.gen q hq

/-! ## `pop`, reading, storing -/
theorem Avoid.sub {pr : Prog} {Γ ρ st P E E'} (h : Avoid pr Γ ρ st P E) (hs : ∀ e ∈ E', e ∈ E) : Avoid pr Γ ρ st P E' :=
  fun e he => h e (hs e he)
theorem Avoid.step {pr : Prog} {Γ ρ st P E st'} (h : Avoid pr Γ ρ st P E) (g : Good pr st P) (hs : Step st st' P) :
    Avoid pr Γ ρ st' P E := by
  intro e he q hq w hl ht
  refine h e he q hq w hl ?_
  obtain ⟨i, _, h1, h2, _⟩ := g.prot q hq
  rw [← ht]
  exact (tyAt_same fun j hj => by rw [hl.1, h1] at hj; cases hj; exact hs.ty _ (live_lt g h2)).symm
theorem mem_pop_glob {d : Nat} {E : List Eff} {e : Eff} {n : Nat} (he : e ∈ E) (hr : e.root = .glob n) : e ∈ pop d E := by
  unfold pop; rw [List.mem_filterMap]; exact ⟨e, he, by rw [hr]⟩
theorem mem_pop_loc {d : Nat} {E : List Eff} {e : Eff} {p : Nat} (he : e ∈ E) (hr : e.root = .loc p) (hp : p < d) : e ∈ pop d E := by
  unfold pop; rw [List.mem_filterMap]; exact ⟨e, he, by rw [hr]; simp [hp]⟩
theorem mem_pop_par {d : Nat} {E : List Eff} {e : Eff} {p : Nat} (he : e ∈ E) (hr : e.root = .par p) (hp : p < d) : e ∈ pop d E := by
  unfold pop; rw [List.mem_filterMap]; exact ⟨e, he, by rw [hr]; simp [hp]⟩
theorem mem_pop_unk {d : Nat} {E : List Eff} {e : Eff} {L : Nat} (he : e ∈ E) (hr : e.root = .unk L) : ⟨.unk (min L d), e.ty⟩ ∈ pop d E := by
  unfold pop; rw [List.mem_filterMap]; exact ⟨e, he, by rw [hr]⟩
/-- If nothing guarded is behind the new variable, it is enough to look at those before it. -/
theorem Avoid.app {pr : Prog} {Γ Γ' ρ ρ' st P E} (hlen : ρ.length = Γ.length)
    (h : Avoid pr Γ ρ st P (pop Γ.length E))
    (h1 : ∀ (p i : Nat), ρ'[p]? = some (.place i) → ∀ q, P q → q.base ≠ .l i)
    (h2 : ∀ (p : Nat) q' t, ρ'[p]? = some (.ptr q') → Γ'[p]? = some (.par t) → ∀ q, P q → ¬ Loc.Le q'.loc q) :
    Avoid pr (Γ ++ Γ') (ρ ++ ρ') st P E := by
  intro e he q hq w hl ht hh
  cases hr : e.root with
  | glob n => rw [hr] at hh; exact h e (mem_pop_glob he hr) q hq w hl ht (by rw [hr]; exact hh)
  | loc p =>
    rw [hr] at hh
    obtain ⟨i, h3, h4⟩ := hh
    rcases get_app h3 with h3 | ⟨_, h3⟩
    · have hp : p < Γ.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.1 h3).1
      exact h e (mem_pop_loc he hr hp) q hq w hl ht (by rw [hr]; exact ⟨i, h3, h4⟩)
    · exact h1 _ i h3 q hq (hl.1 ▸ h4)
  | par p =>
    rw [hr] at hh
    obtain ⟨q', t', h3, h4, h5⟩ := hh
    rcases get_app h3 with h3 | ⟨hge, h3⟩
    · have hp : p < Γ.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.1 h3).1
      rw [List.getElem?_append_left hp] at h4
      exact h e (mem_pop_par he hr hp) q hq w hl ht (by rw [hr]; exact ⟨q', t', h3, h4, h5⟩)
    · rw [List.getElem?_append_right (hlen ▸ hge), ← hlen] at h4
      exact h2 _ q' t' h3 h4 q hq (h5.trans hl)
  | unk L =>
    rw [hr] at hh
    refine h _ (mem_pop_unk (d := Γ.length) he hr) q hq w hl ht ?_
    rcases hh with hh | ⟨p, i, hp, h3, h4⟩
    · exact .inl hh
    · rcases get_app h3 with h3 | ⟨_, h3⟩
      · have hp' : p < Γ.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.1 h3).1
        exact .inr ⟨p, i, by omega, h3, h4⟩
      · exact absurd (hl.1 ▸ h4) (h1 _ i h3 q hq)
theorem loaded_ok {pr : Prog} (G : TGood pr.types) {n cur B Γ ρ st P v q c u} (h : EnvOK pr n cur B Γ ρ st P) (g : Good pr st P)
    (hq : PtrOK pr st P q v.ty) (hr : RootOK pr Γ ρ v.ty q.loc v.root) (hc : st.cell q.loc = some c)
    (hu : pr.types.elem v.ty = some u) :
    PtrOK pr st P c u ∧ RootOK pr Γ ρ u c.loc (loaded pr v u).root := by
  have hk := g.mem _ _ hc hq.live
  obtain ⟨S, U, h1, h2, h3, h4⟩ := hk.ty
  rw [hq.ty] at h1
  cases h1
  rw [hu] at h2
  cases h2
  refine ⟨⟨h3, hk.live, by rw [hk.gs]; intro x hx; cases hx⟩, ?_⟩
  -- the local variable that it leads to was there before the one that it is stored in
  have hle : ∀ j, c.loc.base = .l j → ∃ i, q.loc.base = .l i ∧ j ≤ i := by
    intro j hj
    have := hk.le
    rw [hj] at this
    cases hb : q.loc.base with
    | g _ => rw [hb] at this; exact this.elim
    | l i => rw [hb] at this; exact ⟨i, rfl, this⟩
  have hgl : q.loc.base.isG → c.loc.base.isG := by
    rintro ⟨m, hm⟩
    cases hb : c.loc.base with
    | g k => exact ⟨k, rfl⟩
    | l j => obtain ⟨i, hi, _⟩ := hle j hb; rw [hm] at hi; cases hi
  -- what leads to an enum is in a variable that can be seen
  have hvis : ∀ (p i : Nat), ρ[p]? = some (.place i) → q.loc.base = .l i → pr.types.nf u = true → ∀ j, c.loc.base = .l j →
      ∃ p', p' ≤ p ∧ ρ[p']? = some (.place j) := by
    intro p i hp hi hn j hj
    rcases h4 hn with ⟨m, h5⟩ | h5 | ⟨i', j', h5, h6, h7⟩
    · rw [hj] at h5; cases h5
    · rw [hj, hi] at h5; cases h5; exact ⟨p, Nat.le_refl _, hp⟩
    · rw [hi] at h5; cases h5
      rw [hj] at h6; cases h6
      obtain ⟨t, _, k, hk1, _, _, hk4, _⟩ := h.place_of hp
      cases hk1
      rw [hk4] at h7
      obtain ⟨p', hp'⟩ := places_mem h7
      have hlt : p' < p := by
        have := (List.getElem?_eq_some_iff.1 hp').1
        rw [List.length_take] at this; omega
      rw [List.getElem?_take_of_lt hlt] at hp'
      exact ⟨p', Nat.le_of_lt hlt, hp'⟩
  have hmono : ∀ (p i : Nat), ρ[p]? = some (.place i) → ∀ (j i' : Nat), p + 1 ≤ j + 1 → ρ[j]? = some (.place i') → i ≤ i' := by
    intro p i hp j i' hj hj'
    rcases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hj) with hlt | he
    · exact Nat.le_of_lt (h.place_lt hj' hp hlt)
    · subst he; rw [hp] at hj'; cases hj'; exact Nat.le_refl _
  by_cases hcg : c.loc.base.isG
  · cases hrt : v.root with
    | glob m => simp only [loaded, hrt]; exact .inl hcg
    | loc p => simp only [loaded, hrt]; exact .inl hcg
    | par p => simp only [loaded, hrt]; split <;> exact .inl hcg
    | unk L => simp only [loaded, hrt]; exact .inl hcg
  · obtain ⟨j, hj⟩ : ∃ j, c.loc.base = .l j := by
      cases hb : c.loc.base with
      | g k => exact absurd ⟨k, hb⟩ hcg
      | l j => exact ⟨j, rfl⟩
    obtain ⟨i, hi, hji⟩ := hle j hj
    cases hrt : v.root with
    | glob m =>
      rw [hrt] at hr
      exact absurd (hgl ⟨m, hr⟩) hcg
    | loc p =>
      rw [hrt] at hr
      obtain ⟨i0, h5, h6⟩ := hr
      rw [hi] at h6; cases h6
      simp only [loaded, hrt]
      refine .inr ⟨Nat.succ_pos _, j, hj, fun k i' hk hk' => Nat.le_trans hji (hmono p i h5 k i' hk hk'), fun hn => ?_⟩
      obtain ⟨p', h7, h8⟩ := hvis p i h5 hi hn j hj
      exact ⟨p', Nat.lt_succ_of_le h7, h8⟩
    | par p =>
      rw [hrt] at hr
      obtain ⟨q', t', h5, h6, h7, h8⟩ := hr
      simp only [loaded, hrt]
      split
      · next hn => exact absurd (hgl (h8 (G.slot (has_refl _) hu hn))) hcg
      · next hn =>
        refine .inr ⟨Nat.succ_pos _, j, hj, fun k i' hk hk' => ?_, fun hh => absurd hh hn⟩
        have hkp : p < k := by
          rcases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hk) with hlt | he
          · exact hlt
          · subst he; rw [h5] at hk'; cases hk'
        obtain ⟨t, _, k0, hk1, _, _, _, _, hk6, _⟩ := h.place_of hk'
        cases hk1
        exact Nat.le_trans hji (Nat.le_of_lt (hk6 p q' i hkp h5 (h7.1.trans hi)))
    | unk L =>
      rw [hrt] at hr
      simp only [loaded, hrt]
      rcases hr with hr | ⟨h0, i0, h5, h6, h7⟩
      · exact absurd (hgl hr) hcg
      · rw [hi] at h5; cases h5
        refine .inr ⟨h0, j, hj, fun k i' hk hk' => Nat.le_trans hji (h6 k i' hk hk'), fun hn => ?_⟩
        have hnt : pr.types.nf v.ty = true := by
          simp [Types.nf, G.slot (has_refl _) hu hn]
        obtain ⟨p, hp, hp'⟩ := h7 hnt
        obtain ⟨p', h8, h9⟩ := hvis p i hp' hi hn j hj
        exact ⟨p', Nat.lt_of_le_of_lt h8 hp, h9⟩
theorem life0 {pr : Prog} {Γ ρ t w r} (h : RootOK pr Γ ρ t w r) (hl : r.life = 0) : w.base.isG := by
  cases r with
  | glob g => exact ⟨g, h⟩
  | loc p => cases hl
  | par p => cases hl
  | unk L =>
    simp only [Root.life] at hl
    subst hl
    rcases h with h | ⟨h0, _⟩
    · exact h
    · exact absurd h0 (Nat.lt_irrefl _)
theorem keep_ok {pr : Prog} {n cur B Γ ρ st P d s q c} (h : EnvOK pr n cur B Γ ρ st P)
    (hk : mayKeep pr d s = true) (hq : PtrOK pr st P q d.ty) (hqr : RootOK pr Γ ρ d.ty q.loc d.root)
    (hc : PtrOK pr st P c s.ty) (hcr : RootOK pr Γ ρ s.ty c.loc s.root) (hco : s.org = .plain → c.guards = [])
    (hpar : ∀ p, s.root = .par p → s.org ≠ .plain) :
    CellOK pr st q.loc c := by
  simp only [mayKeep, Bool.and_eq_true, beq_iff_eq] at hk
  obtain ⟨⟨h1, h2⟩, h3⟩ := hk
  refine ⟨hco h1, hc.live, ?_, d.ty, s.ty, hq.ty, h2, hc.ty, ?_⟩
  all_goals
    by_cases hcg : c.loc.base.isG
    · first
      | (obtain ⟨m, hm⟩ := hcg; rw [hm]; trivial)
      | exact fun _ => .inl hcg
    · obtain ⟨j, hj⟩ : ∃ j, c.loc.base = .l j := by
        cases hb : c.loc.base with
        | g k => exact absurd ⟨k, hb⟩ hcg
        | l j => exact ⟨j, rfl⟩
      cases hrt : d.root with
      | glob m => rw [hrt] at h3; simp at h3; exact absurd (life0 hcr h3) hcg
      | par m => rw [hrt] at h3; simp at h3; exact absurd (life0 hcr h3) hcg
      | unk m => rw [hrt] at h3; simp at h3; exact absurd (life0 hcr h3) hcg
      | loc p =>
        rw [hrt] at h3 hqr
        simp only [decide_eq_true_eq] at h3
        obtain ⟨i, h5, h6⟩ := hqr
        have hle : ∀ p', p' ≤ p → ρ[p']? = some (.place j) → j ≤ i := by
          intro p' hp' hj'
          rcases Nat.lt_or_eq_of_le hp' with hlt | he
          · exact Nat.le_of_lt (h.place_lt h5 hj' hlt)
          · subst he; rw [h5] at hj'; cases hj'; exact Nat.le_refl _
        have hlex : ∀ p', p' ≤ p → ρ[p']? = some (.place j) →
            c.loc.base = q.loc.base ∨ ∃ i j, q.loc.base = .l i ∧ c.loc.base = .l j ∧ j ∈ st.lex i := by
          intro p' hp' hj'
          rcases Nat.lt_or_eq_of_le hp' with hlt | he
          · obtain ⟨t, _, k, hk1, _, _, hk4, _⟩ := h.place_of h5
            cases hk1
            refine .inr ⟨i, j, h6, hj, ?_⟩
            rw [hk4]
            exact mem_places (p := p') (by rw [List.getElem?_take_of_lt hlt]; exact hj')
          · subst he; rw [h5] at hj'; cases hj'; exact .inl (hj.trans h6.symm)
        cases hrs : s.root with
        | glob m => rw [hrs] at hcr; exact absurd ⟨m, hcr⟩ hcg
        | par m => exact absurd h1 (hpar m hrs)
        | loc p' =>
          rw [hrs] at hcr h3
          obtain ⟨j', h7, h8⟩ := hcr
          rw [hj] at h8; cases h8
          simp only [Root.life] at h3
          first
          | (rw [hj, h6]; exact hle p' (by omega) h7)
          | exact fun _ => .inr (hlex p' (by omega) h7)
        | unk L =>
          rw [hrs] at hcr h3
          simp only [Root.life] at h3
          rcases hcr with hcr | ⟨_, j', h7, h8, h9⟩
          · exact absurd hcr hcg
          · rw [hj] at h7; cases h7
            first
            | (rw [hj, h6]; exact h8 p i h3 h5)
            | (intro hn; obtain ⟨p', h10, h11⟩ := h9 hn; exact .inr (hlex p' (by omega) h11))

/-! ## Arguments and closures -/
theorem args_get {pr : Prog} {F st P} : ∀ {ps vs}, ArgsOK pr F st P ps vs → vs.length = ps.length ∧
    ∀ (p : Nat) x, ps[p]? = some x → ∃ v, vs[p]? = some v ∧ match x with
      | .view t => ∃ q, v = .ptr q ∧ PtrOK pr st P q t ∧ (pr.types.deep t = true → q.loc.base.isG) ∧ ∀ y, P y → ¬ Loc.Le q.loc y
      | .fn k => (∃ e b, v = .clo e b) ∧ F k v st P st.next
  | [], [], _ => ⟨rfl, fun p x h => by simp at h⟩
  | .view t :: ps, .ptr q :: vs, h => by
    obtain ⟨h1, h2⟩ := args_get h.2
    refine ⟨by simp [h1], fun p x hx => ?_⟩
    cases p with
    | zero => simp at hx; subst hx; exact ⟨_, by simp, q, rfl, h.1⟩
    | succ p => simp at hx; obtain ⟨v, h3, h4⟩ := h2 p x hx; exact ⟨v, by simpa using h3, h4⟩
  | .fn k :: ps, .clo e b :: vs, h => by
    obtain ⟨h1, h2⟩ := args_get h.2
    refine ⟨by simp [h1], fun p x hx => ?_⟩
    cases p with
    | zero => simp at hx; subst hx; exact ⟨_, by simp, ⟨e, b, rfl⟩, h.1⟩
    | succ p => simp at hx; obtain ⟨v, h3, h4⟩ := h2 p x hx; exact ⟨v, by simpa using h3, h4⟩
  | [], _ :: _, h => by simp [ArgsOK] at h
  | .view _ :: _, [], h => by simp [ArgsOK] at h
  | .fn _ :: _, [], h => by simp [ArgsOK] at h
  | .view _ :: _, .place _ :: _, h => by simp [ArgsOK] at h
  | .view _ :: _, .clo _ _ :: _, h => by simp [ArgsOK] at h
  | .fn _ :: _, .place _ :: _, h => by simp [ArgsOK] at h
  | .fn _ :: _, .ptr _ :: _, h => by simp [ArgsOK] at h
theorem args_no_place {pr : Prog} {F st P ps vs} (h : ArgsOK pr F st P ps vs) (p i : Nat) : vs[p]? ≠ some (.place i) := by
  intro hp
  obtain ⟨h1, h2⟩ := args_get h
  have hl : p < ps.length := by rw [← h1]; exact (List.getElem?_eq_some_iff.1 hp).1
  obtain ⟨v, h3, h4⟩ := h2 p ps[p] (List.getElem?_eq_getElem hl)
  rw [hp] at h3; cases h3
  split at h4
  · obtain ⟨q, hq, _⟩ := h4; cases hq
  · obtain ⟨⟨e, b, hq⟩, _⟩ := h4; cases hq
theorem ents_get {ps : List PTy} {p : Nat} {x : Ent} (h : (ps.map PTy.ent)[p]? = some x) : ∃ y, ps[p]? = some y ∧ x = y.ent := by
  rw [List.getElem?_map] at h
  cases hp : ps[p]? with
  | none => rw [hp] at h; cases h
  | some y => rw [hp] at h; simp at h; exact ⟨y, rfl, h.symm⟩
/-- The variables that a closure sees: those outside, then its parameters. A function sees none outside. -/
theorem env_args {pr : Prog} {n Γ ρ st P ps vs} (hlen : ρ.length = Γ.length)
    (h0 : ∀ p x, Γ[p]? = some x → ∃ v, ρ[p]? = some v ∧ EntOK pr n Γ.length st.next Γ ρ st P p x v)
    (ha : ArgsOK pr (FOK pr n) st P ps vs) (g : Good pr st P) :
    EnvOK pr n Γ.length st.next (Γ ++ ps.map PTy.ent) (ρ ++ vs) st P := by
  obtain ⟨h1, h2⟩ := args_get ha
  refine ⟨by simp [hlen, h1], Nat.le_refl _, fun p x hx => ?_⟩
  rcases get_app hx with hx | ⟨hp, hx⟩
  · obtain ⟨v, hv, he⟩ := h0 p x hx
    have hpl : p < ρ.length := (List.getElem?_eq_some_iff.1 hv).1
    refine ⟨v, get_app_lt hv, ?_⟩
    cases x with
    | place t =>
      obtain ⟨i, e1, e2, e3, e4, e5, e6, e7⟩ := he
      refine ⟨i, e1, e2, e3, ?_, ?_, ?_, e7⟩
      · rw [List.take_append_of_le_length (Nat.le_of_lt hpl)]; exact e4
      · intro j i' hj hh
        rw [List.getElem?_append_left (Nat.lt_trans hj hpl)] at hh
        exact e5 j i' hj hh
      · intro j q i' hj hh
        rw [List.getElem?_append_left (Nat.lt_trans hj hpl)] at hh
        exact e6 j q i' hj hh
    | par t => exact he
    | view z =>
      obtain ⟨q, e1, e2, e3, e4⟩ := he
      exact ⟨q, e1, e2, e3.app (fun i i' p _ hp => absurd hp (args_no_place ha p i')), e4⟩
    | fn k => exact he
  · obtain ⟨y, hy, rfl⟩ := ents_get hx
    obtain ⟨v, hv, he⟩ := h2 _ y hy
    refine ⟨v, ?_, ?_⟩
    · rw [List.getElem?_append_right (hlen ▸ hp), hlen]; exact hv
    · cases y with
      | view t =>
        obtain ⟨q, e1, e2, e3, _⟩ := he
        exact ⟨q, e1, e2, e3, e2.old g⟩
      | fn k => exact he
theorem clo_ok {pr : Prog} {cur B Γ ρ st P k b E N} (hE : chk pr Γ.length (Γ ++ (pr.sig k).map PTy.ent) b = some E) :
    ∀ n, n ≤ N → EnvOK pr N cur B Γ ρ st P → Good pr st P → Avoid pr Γ ρ st P (pop Γ.length E) →
    (∀ m, m < n → SoundAt pr m) → FOK pr n k (.clo ρ b) st P st.next
  | 0, _, _, _, _, _ => trivial
  | n+1, hn, h, g, ha, IH => by
    refine ⟨clo_ok hE n (Nat.le_of_succ_le hn) h g ha fun m hm => IH m (Nat.lt_succ_of_lt hm), ?_⟩
    intro e body hv st' P' vs hl g' hvs
    cases hv
    have hfd : ∀ {m m' k v}, m ≤ m' → FOK pr m' k v st P B → FOK pr m k v st P B := by
      intro m m' k v hm
      induction hm with
      | refl => exact id
      | step _ ih => exact fun hf => ih hf.down
    have hent : ∀ p x, Γ[p]? = some x → ∃ v, ρ[p]? = some v ∧ EntOK pr n Γ.length st'.next Γ ρ st' P' p x v := by
      intro p x hx
      obtain ⟨v, hv, he⟩ := h.ent p x hx
      have hpl : p < Γ.length := (List.getElem?_eq_some_iff.1 hx).1
      refine ⟨v, hv, ?_⟩
      cases x with
      | place t =>
        obtain ⟨i, e1, e2, e3, e4, e5, e6, _⟩ := he
        have hi := live_lt g e2
        exact ⟨i, e1, (hl.live i hi).trans e2, (hl.ty i hi).trans e3, (hl.lex i hi).trans e4, e5, e6, fun hc => absurd hpl (Nat.not_lt.2 hc)⟩
      | par t =>
        obtain ⟨q, e1, e2, e3, e4⟩ := he
        exact ⟨q, e1, e2.later hl (e2.old g), e3, fun i hi => Nat.lt_of_lt_of_le (e4 i hi) (Nat.le_trans h.b hl.next)⟩
      | view z =>
        obtain ⟨q, e1, e2, e3, e4⟩ := he
        exact ⟨q, e1, e2.later hl (e2.old g), e3, e4⟩
      | fn k' =>
        refine ⟨he.1, (hfd (Nat.le_of_succ_le hn) he.2).later (Nat.le_trans h.b hl.next) ?_⟩
        exact (Later.refl (st := st) (P := P) h.b).trans h.b hl
    refine IH n (Nat.lt_succ_self n) _ _ _ _ _ _ _ _ hE (env_args h.len hent hvs g') g' ?_
    -- what was guarded later is newer than this closure
    have hnew : ∀ e ∈ pop Γ.length E, ∀ q, P' q → ∀ w, Loc.Le w q → tyAt pr st' w = some e.ty → ¬ Hit Γ ρ w e.root := by
      intro e he q hq w hw ht hh
      rcases hl.new q hq with hq' | ⟨i, hi, hbi⟩
      · obtain ⟨j, _, h1, h2, _⟩ := g.prot q hq'
        refine ha e he q hq' w hw ?_ hh
        rw [← ht]
        exact (tyAt_same fun j' hj => by rw [hw.1, h1] at hj; cases hj; exact hl.ty _ (live_lt g h2)).symm
      · have hwb : w.base = .l i := hw.1.trans hi
        cases hr : e.root with
        | glob m => rw [hr] at hh; rw [hh] at hwb; cases hwb
        | loc p =>
          rw [hr] at hh; obtain ⟨j, h1, h2⟩ := hh
          rw [hwb] at h2; cases h2
          exact absurd (live_lt g (h.place_live h1)) (Nat.not_lt.2 hbi)
        | par p =>
          rw [hr] at hh; obtain ⟨q', t', h1, h2, h3⟩ := hh
          obtain ⟨v, hv, q'', h4, h5, _⟩ := h.ent _ _ h2
          rw [h1] at hv; cases hv; cases h4
          exact absurd (h5.old g i (h3.1.trans hwb)) (Nat.not_lt.2 hbi)
        | unk L =>
          rw [hr] at hh
          rcases hh with ⟨m, hm⟩ | ⟨p, j, _, h1, h2⟩
          · rw [hm] at hwb; cases hwb
          · rw [hwb] at h2; cases h2
            exact absurd (live_lt g (h.place_live h1)) (Nat.not_lt.2 hbi)
    refine Avoid.app h.len hnew (fun p i hp => absurd hp (args_no_place hvs p i)) ?_
    intro p q' t hp hx q hq hle
    obtain ⟨y, hy, he⟩ := ents_get hx
    obtain ⟨v, hv, hz⟩ := (args_get hvs).2 p y hy
    rw [hp] at hv; cases hv
    cases y with
    | view t' => obtain ⟨q'', h1, _, _, h4⟩ := hz; cases h1; exact h4 q hq hle
    | fn k' => cases he
theorem evalA_ok {pr : Prog} (G : TGood pr.types) {n cur B Γ ρ st P} (h : EnvOK pr n cur B Γ ρ st P) (g : Good pr st P)
    (IH : ∀ m, m < n → SoundAt pr m) : ∀ (a : Args) ps E, chkA pr cur Γ ps a = some E → Avoid pr Γ ρ st P E →
    ∃ vs, evalA ρ a = some vs ∧ ArgsOK pr (FOK pr n) st P ps vs
  | .nil, ps, E, hc, _ => by
    simp only [chkA] at hc
    split at hc
    · exact ⟨[], rfl, trivial⟩
    · cases hc
  | .view o r, ps, E, hc, ha => by
    simp only [chkA] at hc
    split at hc
    · next t ps =>
      split at hc
      · next v E' hv hE' =>
        split at hc
        · next hcond =>
          cases hc
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at hcond
          obtain ⟨hty, hd⟩ := hcond
          obtain ⟨vs, h1, h2⟩ := evalA_ok G h g IH r ps E' hE' (ha.sub fun e he => List.mem_cons_of_mem _ he)
          obtain ⟨q, h3, h4, h5, _⟩ := evalO_ok G h hv
          refine ⟨.ptr q :: vs, by simp [evalA, h1, h3], ⟨hty ▸ h4, ?_, ?_⟩, h2⟩
          · intro hdt
            rcases hd with hd | hd
            · rw [hd] at hdt; cases hdt
            · cases hr : v.root with
              | glob m => rw [hr] at h5; exact ⟨m, h5⟩
              | loc p => rw [hr] at hd; cases hd
              | par p => rw [hr] at h5; obtain ⟨_, _, _, _, _, h6⟩ := h5; exact h6 (hty ▸ hdt)
              | unk L =>
                rw [hr] at hd h5
                cases L with
                | zero => exact life0 h5 rfl
                | succ L => cases hd
          · intro x hx hle
            obtain ⟨i, T, _, _, h6, h7⟩ := g.prot x hx
            have ht := tyAt_le G hle h4.ty h6
            exact ha ⟨v.root, t⟩ (List.mem_cons_self ..) x hx q.loc hle (hty ▸ h4.ty)
              (h5.hit (turns_iff.2 ⟨T, h7, ht⟩))
        · cases hc
      · cases hc
    · cases hc
  | .fwd p r, ps, E, hc, ha => by
    simp only [chkA] at hc
    split at hc
    · next k ps =>
      split at hc
      · next E' hE' =>
        split at hc
        · next hp =>
          cases hc
          obtain ⟨vs, h1, h2⟩ := evalA_ok G h g IH r ps E hE' ha
          obtain ⟨v, hv, ⟨e, b, rfl⟩, hf⟩ := h.ent _ _ hp
          exact ⟨.clo e b :: vs, by simp [evalA, h1, hv], hf.later h.b (Later.refl h.b), h2⟩
        · cases hc
      · cases hc
    · cases hc
  | .clo b r, ps, E, hc, ha => by
    simp only [chkA] at hc
    split at hc
    · next k ps =>
      split at hc
      · next E1 E2 h1 h2 =>
        cases hc
        obtain ⟨vs, h3, h4⟩ := evalA_ok G h g IH r ps E2 h2 (ha.sub fun e he => List.mem_append_right _ he)
        exact ⟨.clo ρ b :: vs, by simp [evalA, h3],
          clo_ok h1 n (Nat.le_refl _) h g (ha.sub fun e he => List.mem_append_left _ he) IH, h4⟩
      · cases hc
    · cases hc

/-! ## The proof itself -/
structure ProgOK (pr : Prog) : Prop where
  types : TGood pr.types
  funs : ∀ (f : Nat) fn, pr.funs[f]? = some fn → ∃ E, chk pr 0 (fn.params.map PTy.ent) fn.body = some E
/-- Gives a name to an address and runs what follows. -/
theorem push_view {pr : Prog} {n cur B Γ ρ st P P' v q s E} (hS : SoundAt pr n) (h : EnvOK pr n cur B Γ ρ st P') (g : Good pr st P')
    (hE : chk pr cur (Γ ++ [.view v]) s = some E) (hq : PtrOK pr st P' q v.ty) (hr : RootOK pr Γ ρ v.ty q.loc v.root)
    (hg : (v.org = .plain → q.guards = []) ∧ (∀ p, v.root = .par p → v.org ≠ .plain))
    (ha : Avoid pr (Γ ++ [.view v]) (ρ ++ [.ptr q]) st P' E) (hP : ∀ x, P x → P' x) :
    Outcome pr st P (run pr n (ρ ++ [.ptr q]) s st) := by
  have henv : EnvOK pr n cur B (Γ ++ [.view v]) (ρ ++ [.ptr q]) st P' := by
    refine h.push (fun i' hi => by cases hi) ⟨q, rfl, hq, hr.app ?_, hg⟩
    intro i i' p _ hp
    cases p with
    | zero => simp at hp
    | succ p => simp at hp
  have := hS _ _ _ _ _ _ _ _ hE henv g ha
  cases hrn : run pr n (ρ ++ [.ptr q]) s st with
  | bad => rw [hrn] at this; exact this
  | out => trivial
  | ok s' =>
    rw [hrn] at this
    obtain ⟨h1, h2⟩ := this
    exact ⟨⟨h1.mem, h1.dead, h1.fresh, fun x hx => h1.prot x (hP x hx)⟩,
      ⟨h2.next, h2.live, h2.ty, h2.lex, h2.dead, fun x hx => h2.gen x (hP x hx)⟩⟩
theorem avoid_view {pr : Prog} {n cur B Γ ρ st P E v q} (h : EnvOK pr n cur B Γ ρ st P) (ha : Avoid pr Γ ρ st P (pop Γ.length E)) :
    Avoid pr (Γ ++ [.view v]) (ρ ++ [.ptr q]) st P E := by
  refine Avoid.app h.len ha ?_ ?_
  · intro p i hp
    cases p with
    | zero => simp at hp
    | succ p => simp at hp
  · intro p q' t _ hp
    cases p with
    | zero => simp at hp
    | succ p => simp at hp
theorem sound (pr : Prog) (hp : ProgOK pr) : ∀ n, ∀ m, m ≤ n → SoundAt pr m := by
  intro n
  induction n with
  | zero =>
    intro m hm
    cases Nat.le_zero.1 hm
    intro cur B Γ ρ s E st P _ _ _ _
    trivial
  | succ n IHn =>
    intro m hm
    rcases Nat.lt_or_eq_of_le hm with hlt | he
    · exact IHn m (Nat.le_of_lt_succ hlt)
    subst he
    have IH : SoundAt pr n := IHn n (Nat.le_refl _)
    have IHl : ∀ m, m < n + 1 → SoundAt pr m := fun m hm => IHn m (Nat.le_of_lt_succ hm)
    have G := hp.types
    intro cur B Γ ρ s E st P hc h g ha
    have h' := h.down
    cases s with
    | skip => exact ⟨g, Step.refl g⟩
    | seq a b =>
      simp only [chk] at hc
      split at hc
      · next x y hx hy =>
        cases hc
        simp only [run]
        refine Outcome.bind (IH _ _ _ _ _ _ _ _ hx h' g (ha.sub fun e he => List.mem_append_left _ he)) fun s hs hst => ?_
        exact IH _ _ _ _ _ _ _ _ hy (h'.step g hst) hs ((ha.step g hst).sub fun e he => List.mem_append_right _ he)
      · cases hc
    | choice a b =>
      simp only [chk] at hc
      split at hc
      · next x y hx hy =>
        cases hc
        obtain ⟨g1, h1⟩ := coin_ok g
        have key : Outcome pr st.coin.2 P (if st.coin.1 = true then run pr n ρ a st.coin.2 else run pr n ρ b st.coin.2) := by
          split
          · exact IH _ _ _ _ _ _ _ _ hx (h'.step g h1) g1 ((ha.step g h1).sub fun e he => List.mem_append_left _ he)
          · exact IH _ _ _ _ _ _ _ _ hy (h'.step g h1) g1 ((ha.step g h1).sub fun e he => List.mem_append_right _ he)
        simp only [run]
        generalize (if st.coin.1 = true then run pr n ρ a st.coin.2 else run pr n ρ b st.coin.2) = r at key ⊢
        cases r with
        | bad => exact key
        | out => trivial
        | ok s => exact ⟨key.1, h1.trans key.2⟩
      · cases hc
    | loop a =>
      have hc' := hc
      simp only [chk] at hc
      obtain ⟨g1, h1⟩ := coin_ok g
      simp only [run]
      split
      · have key := Outcome.bind (IH _ _ _ _ _ _ _ _ hc (h'.step g h1) g1 (ha.step g h1)) (f := run pr n ρ (.loop a)) fun s hs hst =>
          IH _ _ _ _ _ _ _ _ hc' ((h'.step g h1).step g1 hst) hs ((ha.step g h1).step g1 hst)
        generalize (run pr n ρ a st.coin.2).bind (run pr n ρ (.loop a)) = r at key ⊢
        cases r with
        | bad => exact key
        | out => trivial
        | ok s => exact ⟨key.1, h1.trans key.2⟩
      · exact ⟨g1, h1⟩
    | place t a =>
      simp only [chk] at hc
      split at hc
      · next E' hE =>
        cases hc
        have g1 := alloc_ok g t (places ρ)
        have ho : ∀ i, i < st.next → (st.alloc t (places ρ)).live i = st.live i ∧ (st.alloc t (places ρ)).tyL i = st.tyL i ∧
            (st.alloc t (places ρ)).lex i = st.lex i := by
          intro i hi
          have : i ≠ st.next := by omega
          simp [State.alloc, this]
        have hnx : st.next ≤ (st.alloc t (places ρ)).next := by simp only [State.alloc]; omega
        have h1 : EnvOK pr n cur B Γ ρ (st.alloc t (places ρ)) P := by
          refine h'.later g (fun b hb => ?_) ho hnx
          have hb' := Nat.le_trans hb h.b
          exact ⟨Nat.le_trans hb' hnx, fun i hi => (ho i (Nat.lt_of_lt_of_le hi hb')).1, fun i hi => (ho i (Nat.lt_of_lt_of_le hi hb')).2.1,
            fun i hi => (ho i (Nat.lt_of_lt_of_le hi hb')).2.2, fun q hq => ⟨hq, rfl⟩, fun q hq => .inl hq⟩
        have hold : ∀ i, (st.alloc t (places ρ)).live i = true → i ≤ st.next := by
          intro i hi
          have := live_lt g1 hi
          simp only [State.alloc] at this
          omega
        have h2 : EnvOK pr n cur B (Γ ++ [.place t]) (ρ ++ [.place st.next]) (st.alloc t (places ρ)) P := by
          refine h1.push (fun i' hi i hl => by cases hi; exact hold i hl) ⟨st.next, rfl, ?_, ?_, ?_, ?_, ?_, fun _ => h.b⟩
          · simp [State.alloc]
          · simp [State.alloc]
          · simp [State.alloc]
          · intro j i' hj hh
            rw [List.getElem?_append_left hj] at hh
            exact live_lt g (h.place_live hh)
          · intro j q i' hj hh hb
            rw [List.getElem?_append_left hj] at hh
            have hjl : j < Γ.length := by rw [← h.len]; exact hj
            obtain ⟨v, hv, he⟩ := h.ent j Γ[j] (List.getElem?_eq_getElem hjl)
            rw [hh] at hv; cases hv
            cases hx : Γ[j] with
            | place t => rw [hx] at he; obtain ⟨_, hq, _⟩ := he; cases hq
            | par t => rw [hx] at he; obtain ⟨_, hq, h3, _⟩ := he; cases hq; exact h3.old g i' hb
            | view z => rw [hx] at he; obtain ⟨_, hq, h3, _⟩ := he; cases hq; exact h3.old g i' hb
            | fn k => rw [hx] at he; obtain ⟨⟨_, _, hq⟩, _⟩ := he; cases hq
        have ha1 : Avoid pr Γ ρ (st.alloc t (places ρ)) P (pop Γ.length E') := by
          intro e he q hq w hl ht
          refine ha e he q hq w hl ?_
          obtain ⟨i, _, e1, e2, _⟩ := g.prot q hq
          rw [← ht]
          exact (tyAt_same fun j hj => by rw [hl.1, e1] at hj; cases hj; exact (ho _ (live_lt g e2)).2.1).symm
        have ha2 : Avoid pr (Γ ++ [.place t]) (ρ ++ [.place st.next]) (st.alloc t (places ρ)) P E' := by
          refine Avoid.app h.len ha1 ?_ ?_
          · intro p i hp q hq hb
            obtain ⟨j, _, e1, e2, _⟩ := g.prot q hq
            have hi : i = st.next := by
              cases p with
              | zero => simp at hp; exact hp.symm
              | succ p => simp at hp
            rw [e1] at hb; cases hb
            exact absurd (live_lt g e2) (by omega)
          · intro p q' t' hp
            cases p with
            | zero => simp at hp
            | succ p => simp at hp
        have key := IH _ _ _ _ _ _ _ _ hE h2 g1 ha2
        simp only [run]
        cases hr : run pr n (ρ ++ [.place st.next]) a (st.alloc t (places ρ)) with
        | bad => rw [hr] at key; exact key
        | out => trivial
        | ok s => rw [hr] at key; exact kill_ok g key.1 key.2
      · cases hc
    | alias o a =>
      simp only [chk] at hc
      split at hc
      · next v hv =>
        split at hc
        · next E' hE =>
          cases hc
          obtain ⟨q, h1, h2, h3, h4⟩ := evalO_ok G h' hv
          simp only [run, h1]
          exact push_view IH h' g hE h2 h3 h4 (avoid_view h' ha) fun _ hx => hx
        · cases hc
      · cases hc
    | load o a =>
      simp only [chk] at hc
      split at hc
      · next v hv =>
        split at hc
        · next u hu =>
          split at hc
          · next E' hE =>
            cases hc
            simp only [run]
            refine withPtr_ok G h' hv fun q h2 h3 h4 => ?_
            split
            · next c hcl =>
              obtain ⟨h5, h6⟩ := loaded_ok G h' g h2 h3 hcl hu
              refine push_view IH h' g hE h5 h6 ⟨fun _ => (g.mem _ _ hcl h2.live).gs, ?_⟩ (avoid_view h' ha) fun _ hx => hx
              intro p hrt
              simp only [loaded] at hrt
              split at hrt
              · cases hrt
              · cases hrt
              · split at hrt <;> cases hrt
              · cases hrt
            · exact ⟨g, Step.refl g⟩
          · cases hc
        · cases hc
      · cases hc
    | name o i a =>
      simp only [chk] at hc
      split at hc
      · next t p og hv =>
        split at hc
        · next hcond =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          obtain ⟨hen, hcur⟩ := hcond
          split at hc
          · next u hu =>
            split at hc
            · next E' hE =>
              split at hc
              · cases hc
              · next hnc =>
                cases hc
                simp only [run]
                refine withPtr_ok G h' hv fun q h2 h3 h4 => ?_
                obtain ⟨id, h5, h6⟩ := h3
                have hli : st.live id = true := h.place_live h5
                have hB : B ≤ id := by
                  obtain ⟨_, _, _, e1, _, _, _, _, _, e7⟩ := h.place_of h5
                  cases e1; exact e7 hcur
                have g1 : Good pr st (fun x => P x ∨ x = q.loc) := by
                  refine ⟨g.mem, g.dead, g.fresh, fun x hx => ?_⟩
                  rcases hx with hx | rfl
                  · exact g.prot x hx
                  · exact ⟨id, t, h6, hli, h2.ty, hen⟩
                have h1 : EnvOK pr n cur B Γ ρ st (fun x => P x ∨ x = q.loc) := by
                  refine h'.later g (fun b hb => ⟨Nat.le_trans hb h.b, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
                    fun x hx => ⟨.inl hx, rfl⟩, fun x hx => ?_⟩) (fun _ _ => ⟨rfl, rfl, rfl⟩) (Nat.le_refl _)
                  rcases hx with hx | rfl
                  · exact .inl hx
                  · exact .inr ⟨id, h6, Nat.le_trans hb hB⟩
                refine push_view (v := ⟨u, .loc p, .name⟩) IH h1 g1 hE ⟨tyAt_sub h2.ty hu, h2.live, ?_⟩ ⟨id, h5, h6⟩
                  ⟨(fun hh => by cases hh), (fun _ hh => by cases hh)⟩ ?_ fun _ hx => .inl hx
                · intro y hy
                  rcases List.mem_cons.1 hy with rfl | hy
                  · exact ⟨rfl, .inr rfl⟩
                  · exact ⟨(h2.gs y hy).1, .inl (h2.gs y hy).2⟩
                · intro e he x hx w hw ht hh
                  rcases hx with hx | rfl
                  · exact avoid_view h' ha e he x hx w hw ht hh
                  -- `conf` looks at the very enum that got the name
                  have hhas := tyAt_le G hw ht h2.ty
                  have hwb : w.base = .l id := hw.1.trans h6
                  have hold : ∀ (j k : Nat), (ρ ++ [Val.ptr ⟨q.loc.sub i, (q.loc, st.gen q.loc) :: q.guards⟩])[j]? = some (.place k) → ρ[j]? = some (.place k) := by
                    intro j k hj
                    rcases get_app hj with hj | ⟨_, hj⟩
                    · exact hj
                    · cases hz : j - ρ.length with
                      | zero => rw [hz] at hj; simp at hj
                      | succ z => rw [hz] at hj; simp at hj
                  apply hnc
                  rw [List.any_eq_true]
                  refine ⟨e, he, ?_⟩
                  cases hr : e.root with
                  | glob m => rw [hr] at hh; rw [hh] at hwb; cases hwb
                  | loc p' =>
                    rw [hr] at hh; obtain ⟨k, h7, h8⟩ := hh
                    rw [hwb] at h8; cases h8
                    have := h.place_inj h5 (hold _ _ h7)
                    simp [conf, hr, hhas, this]
                  | par p' =>
                    exfalso
                    rw [hr] at hh; obtain ⟨q', t', h7, h8, h9⟩ := hh
                    rcases get_app h8 with h8 | ⟨_, h8⟩
                    · obtain ⟨v, hv', q'', e1, _, _, e4⟩ := h.ent _ _ h8
                      rw [get_app_lt hv'] at h7; cases h7; cases e1
                      exact absurd (e4 id (h9.1.trans hwb)) (Nat.not_lt.2 hB)
                    · cases hz : p' - Γ.length with
                      | zero => rw [hz] at h8; simp at h8
                      | succ z => rw [hz] at h8; simp at h8
                  | unk L =>
                    rw [hr] at hh
                    rcases hh with ⟨m, hm⟩ | ⟨p', k, hl, h7, h8⟩
                    · rw [hm] at hwb; cases hwb
                    · rw [hwb] at h8; cases h8
                      have := h.place_inj h5 (hold _ _ h7)
                      subst this
                      simp [conf, hr, hhas, hl]
            · cases hc
          · cases hc
        · cases hc
      · cases hc
    | use o =>
      simp only [chk] at hc
      split at hc
      · next v hv =>
        simp only [run]
        exact withPtr_ok G h' hv fun q _ _ _ => ⟨g, Step.refl g⟩
      · cases hc
    | write o =>
      simp only [chk] at hc
      split at hc
      · next v hv =>
        cases hc
        simp only [run]
        refine withPtr_ok G h' hv fun q h2 h3 _ => write_ok g fun x hx hle => ?_
        obtain ⟨i, T, _, _, h6, h7⟩ := g.prot x hx
        exact ha _ (List.mem_cons_self ..) x hx q.loc hle h2.ty (h3.hit (turns_iff.2 ⟨T, h7, tyAt_le G hle h2.ty h6⟩))
      · cases hc
    | store d s =>
      simp only [chk] at hc
      split at hc
      · next x y hx hy =>
        split at hc
        · next hk =>
          simp only [run]
          refine withPtr_ok G h' hx fun q h2 h3 _ => ?_
          obtain ⟨c, h5, h6, h7, h8, h9⟩ := evalO_ok G h' hy
          simp only [h5]
          exact put_ok g h2.live (keep_ok h' hk h2 h3 h6 h7 h8 h9)
        · cases hc
      · cases hc
    | call f a =>
      simp only [chk] at hc
      split at hc
      · next fn hf =>
        obtain ⟨vs, h1, h2⟩ := evalA_ok G h' g (fun m hm => IHl m (Nat.lt_succ_of_lt hm)) a _ _ hc ha
        obtain ⟨E', hE'⟩ := hp.funs f fn hf
        simp only [run, hf, h1]
        have henv := env_args (Γ := []) (ρ := []) (n := n) rfl (fun p x hx => by simp at hx) h2 g
        simp only [List.nil_append, List.length_nil] at henv
        refine IH _ _ _ _ _ _ _ _ hE' henv g ?_
        have := Avoid.app (pr := pr) (Γ := []) (Γ' := fn.params.map PTy.ent) (ρ := []) (ρ' := vs) (st := st) (P := P) (E := E') rfl ?_
          (fun p i hh => absurd hh (args_no_place h2 p i)) ?_
        · simpa using this
        · intro e he q hq w hw ht hh
          obtain ⟨i, _, e1, _⟩ := g.prot q hq
          have hwb := hw.1.trans e1
          cases hr : e.root with
          | glob m => rw [hr] at hh; rw [hh] at hwb; cases hwb
          | loc p => rw [hr] at hh; obtain ⟨_, e2, _⟩ := hh; simp at e2
          | par p => rw [hr] at hh; obtain ⟨_, _, e2, _⟩ := hh; simp at e2
          | unk L =>
            rw [hr] at hh
            rcases hh with ⟨m, hm⟩ | ⟨p, j, _, e2, _⟩
            · rw [hm] at hwb; cases hwb
            · simp at e2
        · intro p q' t hh hx q hq hle
          obtain ⟨y, hy, he⟩ := ents_get hx
          obtain ⟨v, hv, hz⟩ := (args_get h2).2 p y hy
          rw [hh] at hv; cases hv
          cases y with
          | view t' => obtain ⟨q'', e1, _, _, e4⟩ := hz; cases e1; exact e4 q hq hle
          | fn k' => cases he
      · cases hc
    | callv p a =>
      simp only [chk] at hc
      split at hc
      · next k hk =>
        obtain ⟨vs, h1, h2⟩ := evalA_ok G h' g (fun m hm => IHl m (Nat.lt_succ_of_lt hm)) a _ _ hc ha
        obtain ⟨v, hv, ⟨e, b, rfl⟩, hf⟩ := h.ent _ _ hk
        simp only [run, hv, h1]
        exact hf.2 e b rfl st P vs (Later.refl h.b) g h2
      · cases hc
    | hid w a =>
      simp only [chk] at hc
      simp only [run]
      exact IH _ _ _ _ _ _ _ _ hc h' g ha
/-- A program that passes the check does not break, however long it runs and whichever way it goes. -/
theorem names_safe (pr : Prog) (main : Stmt) (h : names pr main = true) (n : Nat) (orc : List Bool) :
    run pr n [] main (init orc) ≠ .bad := by
  simp only [names, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hp : ProgOK pr := by
    refine ⟨tgood h1, fun f fn hf => ?_⟩
    have := (List.all_eq_true.1 h2) fn (List.mem_of_getElem? hf)
    exact Option.isSome_iff_exists.1 this
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 h3
  have g : Good pr (init orc) (fun _ => False) :=
    ⟨fun _ _ h => (by cases h), fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ h => h.elim⟩
  have := sound pr hp n n (Nat.le_refl _) 0 0 [] [] main E (init orc) (fun _ => False) hE
    ⟨rfl, Nat.le_refl _, fun p x hx => by simp at hx⟩ g (fun _ _ _ h => h.elim)
  intro hb
  rw [hb] at this
  exact this
/-- info: 'Ku.names_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms names_safe
end Ku
