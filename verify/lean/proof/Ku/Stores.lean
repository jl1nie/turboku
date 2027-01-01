import Ku.Gets
/-! # What the judge does where something is put behind a reference

The judge knows some places, and it is one of them: it says of each that it may have got the value too. -/
namespace Ku.Cover
set_option autoImplicit true
open Ku.Base Ku.Judge
variable {c : Cx} {L : List Loan} {A : VF} {strong : Bool}
/-! ## One after the other -/
/-- `R l w0 w`: these have been done from `w0` on, and now it is `w`. -/
theorem tri_fold {α β : Type} {R : List α → W → W → Prop} {Z : α → Prop} {l : List α} {f : α → β → J (ForInStep β)} (nil : ∀ w, R [] w w) (cons : ∀ a l w0 w1 w2, R [a] w0 w1 → R l w1 w2 → R (a :: l) w0 w2)
    (h : ∀ a ∈ l, ∀ b w0, Tri c (· = w0) (f a b) fun s w => R [a] w0 w ∧ Z a ∧ ∃ b', s = .yield b') (init : β) (w0 : W) : Tri c (· = w0) (forIn l init f) fun _ w => R l w0 w ∧ ∀ a ∈ l, Z a := by
  induction l generalizing init w0 with
  | nil => simp only [List.forIn_nil]; exact tri_pure fun _ h => ⟨by rw [h]; exact nil _, by simp⟩
  | cons a l ih =>
    simp only [List.forIn_cons]
    refine tri_bind (h a (List.mem_cons_self ..) init w0) fun s => ?_
    cases s with
    | done b => exact ⟨fun _ h => h, fun w hp _ => by obtain ⟨_, _, _, e⟩ := hp; cases e⟩
    | yield b =>
      have k := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
      refine ⟨(k b default).mono, fun w hp he => ?_⟩
      obtain ⟨h1, h2, _⟩ := hp
      obtain ⟨h3, h4⟩ := (k b w).spec w rfl he
      refine ⟨cons _ _ _ _ _ h1 h3, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h2
      · exact h4 x hx
/-! ## Something is done at each of them -/
structure Acts (c : Cx) (L : List Loan) (es : List Nat) (f f' : Fact) : Prop where
  size : f'.vs.size = f.vs.size
  vs : ∀ y, LessV (f.vs.getD y {}) (f'.vs.getD y {}) ∧ ((f'.vs.getD y {}).has = .full ∨ (f'.vs.getD y {}).has = .maybe → ∀ q ∈ L, Free c q es (f.vs.getD y {}).loans)
  outs : ∀ l u, (l, u) ∈ f.outs → ∃ u', (l, u') ∈ f'.outs ∧ LessV u u' ∧ ((∀ w, u'.has ≠ .bad w) → ∀ q ∈ L, Free c q es u.loans)
  flags : ∀ p ∈ f'.flags, p ∈ f.flags ∧ ∀ q ∈ L, ∀ x, q.loc = .var x → p.1 ≠ x
  rest : f'.stale = f.stale ∧ f'.old = f.old ∧ f'.renew = f.renew ∧ f'.fresh = f.fresh
  asked : f'.asked = none ∨ f'.asked = f.asked ∧ ∀ q ∈ L, ∃ x, q.loc = .var x ∧ ∀ p l v, f.asked = some (p, l, v) → .var x ∉ v
  told : ∀ q ∈ L, Listed c q
theorem Acts.nil : Acts c [] es f f := ⟨rfl, fun _ => ⟨LessV.refl, by simp⟩, fun _ u h => ⟨u, h, LessV.refl, by simp⟩, fun _ h => ⟨h, by simp⟩, ⟨rfl, rfl, rfl, rfl⟩, .inr ⟨rfl, by simp⟩, by simp⟩
theorem Acts.cons (h : Acts c [q] es f f1) (k : Acts c L es f1 f2) : Acts c (q :: L) es f f2 := by
  refine ⟨k.size.trans h.size, fun y => ⟨(h.vs y).1.trans (k.vs y).1, fun e => ?_⟩, fun l u hu => ?_, fun p hp => ?_, ?_, ?_, fun q hq => (List.mem_cons.mp hq).elim (fun e => e ▸ h.told _ (List.mem_singleton.mpr rfl)) (k.told q)⟩
  · have e1 : (f1.vs.getD y {}).has = .full ∨ (f1.vs.getD y {}).has = .maybe := by
      rcases (k.vs y).1.2.2 with h1 | ⟨w, h1⟩
      · rw [← h1]; exact e
      · rw [h1] at e; simp at e
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact (h.vs y).2 e1 _ (List.mem_singleton.mpr rfl)
    · have := (k.vs y).2 e p hp; rw [(h.vs y).1.1] at this; exact this
  · obtain ⟨u1, h1, h2, h3⟩ := h.outs l u hu
    obtain ⟨u2, h4, h5, h6⟩ := k.outs l u1 h1
    refine ⟨u2, h4, h2.trans h5, fun e p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · refine h3 (fun w e1 => ?_) _ (List.mem_singleton.mpr rfl)
      rcases h5.2.2 with e2 | ⟨w', e2⟩
      · exact e w (e2.trans e1)
      · exact e w' e2
    · have := h6 e p hp; rw [h2.1] at this; exact this
  · obtain ⟨h1, h2⟩ := k.flags p hp; obtain ⟨h3, h4⟩ := h.flags p h1
    refine ⟨h3, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h4 _ (List.mem_singleton.mpr rfl)
    · exact h2 q hq
  · exact ⟨k.rest.1.trans h.rest.1, k.rest.2.1.trans h.rest.2.1, k.rest.2.2.1.trans h.rest.2.2.1, k.rest.2.2.2.trans h.rest.2.2.2⟩
  · rcases k.asked with e | ⟨e, h1⟩
    · exact .inl e
    rcases h.asked with e' | ⟨e', h2⟩
    · exact .inl (e.trans e')
    · refine .inr ⟨e.trans e', fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact h2 _ (List.mem_singleton.mpr rfl)
      · rw [e'] at h1; exact h1 p hp
theorem Acted.one (h : Acted c q es f f') (t : Listed c q) : Acts c [q] es f f' := by
  refine ⟨h.size, fun y => ⟨(h.vs y).1, fun e p hp => ?_⟩, fun l u hu => ?_, fun p hp => ⟨(h.flags p hp).1, fun p hp' => ?_⟩, ⟨h.rest.1, h.rest.2.1, h.rest.2.2.1, h.rest.2.2.2.1⟩, ?_, fun p hp => List.mem_singleton.mp hp ▸ t⟩
  · cases List.mem_singleton.mp hp; have := (h.vs y).2 e; rw [(h.vs y).1.1] at this; exact this
  · obtain ⟨u', h1, h2, h3⟩ := h.outs l u hu
    refine ⟨u', h1, h2, fun e p hp => ?_⟩
    cases List.mem_singleton.mp hp; have := h3 e; rw [h2.1] at this; exact this
  · cases List.mem_singleton.mp hp'; exact (h.flags p hp).2
  · rcases h.asked with e | ⟨e, x, h1, h2⟩
    · exact .inl e
    · exact .inr ⟨e, fun p hp => by cases List.mem_singleton.mp hp; exact ⟨x, h1, h2⟩⟩
/-- **At each of them something is put**: also what is on its way leads nowhere there. -/
theorem tri_writes {by_ : List Nat} {H : List VF} : Tri c (fun w => w.f = f ∧ w.held = H) (forIn L PUnit.unit fun a _ => do act a (.of es) by_; pure (ForInStep.yield PUnit.unit)) fun _ w =>
    Acts c L es f w.f ∧ ∀ q ∈ L, Told c q (.of es) ∧ ∀ v ∈ H, Free c q es v.loans := by
  let R : List Loan → W → W → Prop := fun L w w' => Acts c L es w.f w'.f ∧ w'.held = w.held ∧ ∀ q ∈ L, ∀ v ∈ w.held, Free c q es v.loans
  have k := fun w0 => tri_fold (c := c) (R := R) (Z := fun q => Told c q (.of es)) (l := L) (f := fun a (_ : PUnit) => do act a (.of es) by_; pure (ForInStep.yield PUnit.unit)) (fun _ => ⟨.nil, rfl, by simp⟩)
    (fun a l w0 w1 w2 h k => ⟨h.1.cons k.1, k.2.1.trans h.2.1, fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hq
      · exact h.2.2 _ (List.mem_singleton.mpr rfl)
      · have := k.2.2 q hq; rw [h.2.1] at this; exact this⟩)
    (fun a _ _ w1 => tri_bind ((tri_write (f := w1.f) (H := w1.held)).pre fun w h => by rw [h]; exact ⟨rfl, rfl⟩) fun _ => tri_pure fun w h =>
      ⟨⟨h.1.one (.inl ⟨_, h.2.2.1⟩), h.2.1, fun q hq v hv => by cases List.mem_singleton.mp hq; exact h.2.2.2 v hv⟩, h.2.2.1, _, rfl⟩) PUnit.unit w0
  refine ⟨(k default).mono, fun w hp he => ?_⟩
  obtain ⟨h1, h2⟩ := (k w).spec w rfl he
  rw [← hp.1]
  exact ⟨h1.1, fun q hq => ⟨h2 q hq, fun v hv => h1.2.2 q hq v (by rw [hp.2]; exact hv)⟩⟩
/-! ## It is put there -/
/-- All of what lies there is another one now. -/
def Whole (c : Cx) (strong : Bool) (L : List Loan) (l : Loc) : Prop := strong = true ∧ c.exact l = true ∧ ∃ a ∈ L, a.loc = l ∧ ((∃ n, l = .glob n) ∨ a.way = [])
/-- What is known then: the same, and that `A` may be at each of them. -/
structure Sto (c : Cx) (L : List Loan) (A : VF) (strong : Bool) (f f' : Fact) : Prop where
  size : f'.vs.size = f.vs.size
  vs : ∀ y, (f'.vs.getD y {}).has = (f.vs.getD y {}).has ∧ (∀ l ∈ (f.vs.getD y {}).loans, l ∈ (f'.vs.getD y {}).loans) ∧ (∀ k ∈ (f.vs.getD y {}).codes, k ∈ (f'.vs.getD y {}).codes) ∧
    ∀ l ∈ (f'.vs.getD y {}).loans, l ∈ (f.vs.getD y {}).loans ∨ l ∈ A.loans
  var : ∀ a ∈ L, ∀ y, a.loc = .var y → y < f.vs.size → (∀ l ∈ A.loans, l ∈ (f'.vs.getD y {}).loans) ∧ ∀ k ∈ A.codes, k ∈ (f'.vs.getD y {}).codes
  outs : ∀ l u, (l, u) ∈ f.outs → Whole c strong L l ∨ ∃ u', (l, u') ∈ f'.outs ∧ (∀ a ∈ u.loans, a ∈ u'.loans) ∧ ((∀ w, u'.has ≠ .bad w) → ∀ w, u.has ≠ .bad w)
  out : ∀ a ∈ L, ∀ x d, a.loc = .out x d → ∃ u', (a.loc, u') ∈ f'.outs ∧ ∀ l ∈ A.loans, l ∈ u'.loans
  stale : ∀ l ∈ f.stale, Whole c strong L l ∨ l ∈ f'.stale
  renew : ∀ l ∈ f'.renew, Whole c strong L l ∨ l ∈ f.renew
  fresh : ∀ n ∈ f'.fresh, Whole c strong L (.glob n) ∨ n ∈ f.fresh
  old : f'.old = f.old
  flags : f'.flags = f.flags
  asked : f'.asked = f.asked
theorem Whole.mono (h : ∀ a ∈ L, a ∈ L') : Whole c s L l → Whole c s L' l := fun ⟨h1, h2, a, h3, h4⟩ => ⟨h1, h2, a, h a h3, h4⟩
theorem Sto.nil : Sto c [] A s f f := ⟨rfl, fun _ => ⟨rfl, fun _ h => h, fun _ h => h, fun _ h => .inl h⟩, by simp, fun _ u h => .inr ⟨u, h, fun _ h => h, fun h => h⟩, by simp, fun _ h => .inr h, fun _ h => .inr h, fun _ h => .inr h, rfl, rfl, rfl⟩
theorem Sto.cons (h : Sto c [q] A s f f1) (k : Sto c L A s f1 f2) : Sto c (q :: L) A s f f2 := by
  have m1 : ∀ {l}, Whole c s [q] l → Whole c s (q :: L) l := Whole.mono (by simp)
  have m2 : ∀ {l}, Whole c s L l → Whole c s (q :: L) l := Whole.mono fun _ h => List.mem_cons_of_mem _ h
  refine ⟨k.size.trans h.size, fun y => ⟨(k.vs y).1.trans (h.vs y).1, fun l hl => (k.vs y).2.1 l ((h.vs y).2.1 l hl), fun l hl => (k.vs y).2.2.1 l ((h.vs y).2.2.1 l hl), fun l hl => ?_⟩, fun a ha y e hy => ?_,
    fun l u hu => ?_, fun a ha x d e => ?_, fun l hl => ?_, fun l hl => ?_, fun l hl => ?_, k.old.trans h.old, k.flags.trans h.flags, k.asked.trans h.asked⟩
  · exact ((k.vs y).2.2.2 l hl).elim ((h.vs y).2.2.2 l) .inr
  · rcases List.mem_cons.mp ha with rfl | ha
    · have := h.var _ (List.mem_singleton.mpr rfl) y e hy
      exact ⟨fun l hl => (k.vs y).2.1 l (this.1 l hl), fun l hl => (k.vs y).2.2.1 l (this.2 l hl)⟩
    · exact k.var a ha y e (by rw [h.size]; exact hy)
  · rcases h.outs l u hu with h1 | ⟨u1, h1, h2, h3⟩
    · exact .inl (m1 h1)
    rcases k.outs l u1 h1 with h4 | ⟨u2, h4, h5, h6⟩
    · exact .inl (m2 h4)
    · exact .inr ⟨u2, h4, fun a ha => h5 a (h2 a ha), fun e => h3 (h6 e)⟩
  · rcases List.mem_cons.mp ha with rfl | ha
    · obtain ⟨u1, h1, h2⟩ := h.out _ (List.mem_singleton.mpr rfl) x d e
      rcases k.outs _ u1 h1 with ⟨_, _, b, hb, h4, _⟩ | ⟨u2, h4, h5, _⟩
      · rw [← h4]; exact k.out b hb x d (h4.trans e)
      · exact ⟨u2, h4, fun l hl => h5 l (h2 l hl)⟩
    · exact k.out a ha x d e
  · rcases h.stale l hl with h1 | h1
    · exact .inl (m1 h1)
    · exact (k.stale l h1).imp m2 id
  · rcases k.renew l hl with h1 | h1
    · exact .inl (m2 h1)
    · exact (h.renew l h1).imp m1 id
  · rcases k.fresh l hl with h1 | h1
    · exact .inl (m2 h1)
    · exact (h.fresh l h1).imp m1 id
/-- What is told of a value that is put there: for a place that others see too, each of its loans is in a table. -/
def Kept (c : Cx) (a : Loan) (A : VF) : Prop := match a.loc with
  | .var x => mineB c (.var x) = true ∨ ∀ m ∈ A.loans, (Loc.var x, m) ∈ c.said.stores
  | .out x d => ∀ m ∈ A.loans, (Loc.out x d, m) ∈ c.said.stores
  | .glob n => ∀ m ∈ A.loans, (Loc.glob n, m) ∈ c.said.stores ∨ m ∈ (c.t.globs.getD n {}).loans
  | .node => ∀ m ∈ A.loans, (Loc.node, m) ∈ c.said.stores ∨ m ∈ c.t.nodes.loans
  | .text => False
  | .raw => True
theorem joined [BEq κ] [LawfulBEq κ] {a : List (κ × VF)} {k : κ} {x : VF} : (∀ l u, (l, u) ∈ a → ∃ u', (l, u') ∈ joinKey VF.join a [(k, x)] ∧ (u' = u ∨ u' = u.join x)) ∧ ∃ u', (k, u') ∈ joinKey VF.join a [(k, x)] ∧ ∀ l ∈ x.loans, l ∈ u'.loans := by
  simp only [joinKey, List.foldl_cons, List.foldl_nil]
  split
  · rename_i h
    refine ⟨fun l u hu => ?_, ?_⟩
    · by_cases e : l == k
      · exact ⟨u.join x, List.mem_map.mpr ⟨_, hu, by simp [e]⟩, .inr rfl⟩
      · exact ⟨u, List.mem_map.mpr ⟨_, hu, by simp [e]⟩, .inl rfl⟩
    · obtain ⟨⟨l, u⟩, h1, h2⟩ := List.any_eq_true.mp h
      have : l = k := by simpa using h2
      subst this
      exact ⟨u.join x, List.mem_map.mpr ⟨_, h1, by simp⟩, fun l hl => mem_un.mpr (.inr hl)⟩
  · exact ⟨fun l u hu => ⟨u, List.mem_append.mpr (.inl hu), .inl rfl⟩, x, by simp, fun _ h => h⟩
theorem join_bad {u x : VF} (h : ∀ w, (u.join x).has ≠ .bad w) : ∀ w, u.has ≠ .bad w := by
  intro w e; apply h w; simp [VF.join, e, Has.join]
/-- Only `f`, and what is told, is looked at. -/
theorem tri_toldIn {l : Loc} {F : Fact → Prop} : Tri c (fun w => F w.f) (toldIn l A) fun _ w => F w.f ∧ ∀ m ∈ A.loans, (l, m) ∈ c.said.stores := by
  unfold toldIn
  refine by_seq (tri_passed_loans_f F) fun _ => ?_
  exact tri_tell (fun s => ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => mem_un.mpr (.inl h), fun _ h => h, fun _ h => by first | exact h | exact mem_un.mpr (.inl h) | cases h⟩) fun w h hu => ⟨h, fun m hm => hu.stores _ (mem_un.mpr (.inr (List.mem_map.mpr ⟨m, hm, rfl⟩)))⟩
theorem tri_stays {l : Loc} {F : Fact → Prop} : Tri c (fun w => F w.f) (Judge.stays l what A) fun r w => F w.f ∧ ∀ m ∈ A.loans, (l, m) ∈ c.said.stores ∨ m ∈ r := by
  unfold Judge.stays
  refine by_seq (tri_passed_loans_f F) fun _ => ?_
  refine tri_bind (tri_forM (Z := fun m => (∀ x, m.loc ≠ .var x) ∧ ((l, m) ∈ c.said.stores ∨ ∀ x d, m.loc ≠ .out x d)) fun m _ => ?_) fun _ => tri_pure fun w h => ⟨h.1, fun m hm => ?_⟩
  · cases e : m.loc <;> dsimp only <;> first
      | exact tri_err
      | exact tri_pure fun _ h => ⟨h, by simp, .inr (by simp)⟩
      | exact tri_tell (fun s => ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => mem_un.mpr (.inl h), fun _ h => h, fun _ h => by first | exact h | exact mem_un.mpr (.inl h) | cases h⟩) fun w h hu => ⟨h, by simp, .inl (hu.stores _ (mem_un.mpr (.inr (List.mem_singleton.mpr rfl))))⟩
  · obtain ⟨h1, h2⟩ := h.2 m hm
    rcases h2 with h2 | h2
    · exact .inl h2
    · refine .inr (List.mem_filter.mpr ⟨hm, ?_⟩)
      cases e : m.loc <;> simp_all
theorem tri_forVar {l : List Loan} {P : W → Prop} {m : Loan → J Unit} (h : ∀ a, Tri c P (m a) fun _ w => P w) : Tri c P (l.forM m) fun _ w => P w :=
  (tri_forM (Z := fun _ => True) fun a _ => (h a).post fun _ _ h => ⟨h, trivial⟩).post fun _ _ h => h.1
theorem sto_marks (h : Sto c L A s f f') (m : List MF) : Sto c L A s f { f' with marks := m } := ⟨h.size, h.vs, h.var, h.outs, h.out, h.stale, h.renew, h.fresh, h.old, h.flags, h.asked⟩
theorem tri_agedIn {F : Fact → Prop} (hF : ∀ f m, F f → F { f with marks := m }) : Tri c (fun w => F w.f) (agedIn b y) fun _ w => F w.f := by
  unfold agedIn
  have J : Tri c (fun w => F w.f) (upd fun f =>
    let who := (f.marks.filter fun m => isClass m.var && b.young.any fun (n, y) => n == m.var && y).foldl (fun l m => un l m.young) []
    { f with marks := f.marks.map fun m =>
      if !y.any fun (n, y) => n == m.var && y then m
      else if isClass m.var && b.sure.contains START then { m with young := un m.young who }
      else if b.sure.contains m.var then m else { m with young := un m.young [b.loc] } }) fun _ w => F w.f := tri_upd fun w h => hF _ _ h
  refine by_read (tri_ite (fun _ => tri_bind (Q := fun _ _ => False) tri_err fun _ => ?_) fun _ => by_read (tri_ite (fun _ => tri_bind (Q := fun _ _ => False) tri_err fun _ => J.no) fun _ => J))
  exact by_read (tri_ite (fun _ => tri_bind (Q := fun _ _ => False) tri_err fun _ => J.no) fun _ => J.no)
theorem tri_olden {F : Fact → Prop} : Tri c (fun w => F w.f) (olden l g r s b) fun _ w => F w.f := by
  unfold olden
  refine tri_ite (fun _ => tri_ite (fun _ => tri_modify (fun _ h => h) fun _ h => h) fun _ => ?_) fun _ => tri_pure fun _ h => h
  have T : Tri c (fun w => F w.f) (tell fun s => { s with olds := un s.olds [if l == .node then b.loc else l] }) fun _ w => F w.f := tri_tell (fun s => ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => by first | exact h | exact mem_un.mpr (.inl h) | cases h⟩) fun _ h _ => h
  by_cases h1 : l != .text && l != .raw
  · simp only [h1, ite_true]
    exact by_mineB (tri_ite (fun _ => by_read (tri_ite (fun _ => tri_bind (Q := fun _ _ => False) tri_err fun _ => T.no) fun _ => T)) fun _ => tri_pure fun _ h => h)
  · simp only [h1]
    refine by_mineB (tri_ite (fun h => absurd h (by simp)) fun _ => tri_pure fun _ h => h)
theorem tri_intoVar : Tri c (fun w => w.f = f) (intoVar x A) fun _ w => Sto c [{ loc := .var x, way := way, w := b, by_ := y, far := z }] A strong f w.f ∧ Kept c { loc := .var x, way := way, w := b, by_ := y, far := z } A := by
  unfold intoVar
  have hw : ∀ l, ¬ Whole c strong [{ loc := .var x, way := way, w := b, by_ := y, far := z }] l ∨ True := fun _ => .inr trivial
  have U : Tri c (fun w => w.f = f ∧ (mineB c (.var x) = true ∨ ∀ m ∈ A.loans, (Loc.var x, m) ∈ c.said.stores)) (upd fun f => { f with vs := f.vs.setIfInBounds x { f.vs.getD x {} with loans := un (f.vs.getD x {}).loans A.loans, codes := un (f.vs.getD x {}).codes A.codes } })
      fun _ w => Sto c [{ loc := .var x, way := way, w := b, by_ := y, far := z }] A strong f w.f ∧ Kept c { loc := .var x, way := way, w := b, by_ := y, far := z } A := by
    refine tri_upd fun w h => ⟨?_, h.2⟩
    rw [h.1]
    refine ⟨by simp, fun y => ?_, fun a ha y e hy => ?_, fun _ u h => .inr ⟨u, h, fun _ h => h, fun h => h⟩, fun a ha x d e => ?_, fun _ h => .inr h, fun _ h => .inr h, fun _ h => .inr h, rfl, rfl, rfl⟩
    · dsimp only; rw [getD_set]; split
      · rename_i h; rw [← h.1]; exact ⟨rfl, fun _ h => mem_un.mpr (.inl h), fun _ h => mem_un.mpr (.inl h), fun _ h => mem_un.mp h⟩
      · exact ⟨rfl, fun _ h => h, fun _ h => h, fun _ h => .inl h⟩
    · cases List.mem_singleton.mp ha; cases e
      dsimp only; rw [getD_set, ite_eq_left ⟨rfl, hy⟩]; exact ⟨fun _ h => mem_un.mpr (.inr h), fun _ h => mem_un.mpr (.inr h)⟩
    · cases List.mem_singleton.mp ha; cases e
  refine by_mineB ?_
  cases hm : mineB c (.var x)
  · simp only [Bool.not_false, ite_true]
    refine tri_bind (tri_toldIn (F := fun f' => f' = f)) fun _ => tri_bind (tri_forVar fun a => ?_) fun _ => U.pre fun w h => ⟨h.1, .inr h.2⟩
    split
    · exact by_mineB (tri_ite (fun _ => tri_err) fun _ => tri_pure fun _ h => h)
    · exact tri_pure fun _ h => h
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    exact U.pre fun w h => ⟨h, .inl hm⟩
theorem tri_intoGlob : Tri c (fun w => w.f = f) (intoGlob n A strong) fun _ w => Sto c [{ loc := .glob n, way := way, w := b, by_ := y, far := z }] A strong f w.f ∧ Kept c { loc := .glob n, way := way, w := b, by_ := y, far := z } A := by
  unfold intoGlob
  refine tri_bind (tri_stays (F := fun f' => f' = f)) fun r => tri_bind (Q := fun _ w => w.f = f ∧ ∀ m ∈ A.loans, (Loc.glob n, m) ∈ c.said.stores ∨ m ∈ (c.t.globs.getD n {}).loans) ⟨fun w h => ⟨h.1, h.2.1, fun k v hk l hl => ?_, h.2.2.2⟩, fun w h he => ⟨h.1, fun m hm => (h.2 m hm).imp id fun h1 => ?_⟩⟩ fun _ => ?_
  · obtain ⟨v', h1, h2⟩ := (joined (k := n) (x := { A with loans := r, has := .full })).1 k v hk
    refine h.2.2.1 k v' h1 l ?_
    rcases h2 with rfl | rfl
    · exact hl
    · exact mem_un.mpr (.inl hl)
  · obtain ⟨v', h2, h3⟩ := (joined (a := w.globs) (k := n) (x := { A with loans := r, has := .full })).2
    exact he.2.2.1 n v' h2 m (h3 m h1)
  · cases strong
    · exact tri_pure fun w h => ⟨by rw [h.1]; refine ⟨rfl, fun _ => ⟨rfl, fun _ h => h, fun _ h => h, fun _ h => .inl h⟩, (fun a ha y e => by cases List.mem_singleton.mp ha; cases e), fun _ u h => .inr ⟨u, h, fun _ h => h, fun h => h⟩, (fun a ha y d e => by cases List.mem_singleton.mp ha; cases e), fun _ h => .inr h, fun _ h => .inr h, fun _ h => .inr h, rfl, rfl, rfl⟩, h.2⟩
    · simp only [ite_true]
      refine tri_upd fun w h => ⟨?_, h.2⟩
      rw [h.1]
      have W : Whole c true [{ loc := .glob n, way := way, w := b, by_ := y, far := z }] (.glob n) := ⟨rfl, rfl, _, List.mem_singleton.mpr rfl, rfl, .inl ⟨n, rfl⟩⟩
      refine ⟨rfl, fun _ => ⟨rfl, fun _ h => h, fun _ h => h, fun _ h => .inl h⟩, (fun a ha y e => by cases List.mem_singleton.mp ha; cases e), fun _ u h => .inr ⟨u, h, fun _ h => h, fun h => h⟩, (fun a ha y d e => by cases List.mem_singleton.mp ha; cases e), fun l h => ?_, fun _ h => .inr h, fun k h => ?_, rfl, rfl, rfl⟩
      · by_cases e : l = .glob n
        · exact .inl (e ▸ W)
        · exact .inr (List.mem_filter.mpr ⟨h, by simpa using e⟩)
      · rcases mem_un.mp h with h | h
        · exact .inr h
        · cases List.mem_singleton.mp h; exact .inl W
theorem tri_intoNode : Tri c (fun w => w.f = f) (intoNode A) fun _ w => Sto c [{ loc := .node, way := way, w := b, by_ := y, far := z }] A strong f w.f ∧ Kept c { loc := .node, way := way, w := b, by_ := y, far := z } A := by
  unfold intoNode
  refine tri_bind (tri_stays (F := fun f' => f' = f)) fun r => ⟨fun w h => ⟨h.1, h.2.1, h.2.2.1, fun l hl => h.2.2.2 l (mem_un.mpr (.inl hl))⟩, fun w h he => ⟨?_, fun m hm => (h.2 m hm).imp id fun h1 => he.2.2.2 m (mem_un.mpr (.inr h1))⟩⟩
  show Sto _ _ _ _ _ w.f
  rw [h.1]
  refine ⟨rfl, fun _ => ⟨rfl, fun _ h => h, fun _ h => h, fun _ h => .inl h⟩, (fun a ha y e => by cases List.mem_singleton.mp ha; cases e), fun _ u h => .inr ⟨u, h, fun _ h => h, fun h => h⟩, (fun a ha y d e => by cases List.mem_singleton.mp ha; cases e), fun _ h => .inr h, fun _ h => .inr h, fun _ h => .inr h, rfl, rfl, rfl⟩
theorem tri_intoOut {x d : Nat} : Tri c (fun w => w.f = f) (intoOut (.out x d) A (strong && way.isEmpty && c.exact (.out x d))) fun _ w => Sto c [{ loc := .out x d, way := way, w := b, by_ := y, far := z }] A strong f w.f ∧ Kept c { loc := .out x d, way := way, w := b, by_ := y, far := z } A := by
  unfold intoOut
  refine tri_bind (tri_forVar fun a => ?_) fun _ => tri_bind (tri_toldIn (F := fun f' => f' = f)) fun _ => ?_
  · split
    · exact tri_err
    · exact tri_pure fun _ h => h
  cases ho : (strong && way.isEmpty && c.exact (.out x d))
  · simp only [Bool.false_eq_true, ite_false]
    refine tri_upd fun w h => ⟨?_, h.2⟩
    dsimp only
    rw [h.1]
    obtain ⟨j1, j2⟩ := joined (a := f.outs) (k := Loc.out x d) (x := { A with has := .full })
    refine ⟨rfl, fun _ => ⟨rfl, fun _ h => h, fun _ h => h, fun _ h => .inl h⟩, (fun a ha y e => by cases List.mem_singleton.mp ha; cases e), fun l u hu => ?_, fun a ha y d e => ?_, fun _ h => .inr h, fun _ h => .inr h, fun _ h => .inr h, rfl, rfl, rfl⟩
    · obtain ⟨u', h1, h2⟩ := j1 l u hu
      refine .inr ⟨u', by simpa using h1, ?_⟩
      rcases h2 with rfl | rfl
      · exact ⟨fun _ h => h, fun h => h⟩
      · exact ⟨fun _ h => mem_un.mpr (.inl h), join_bad⟩
    · cases List.mem_singleton.mp ha; cases e; simpa using j2
  · simp only [Bool.and_eq_true, List.isEmpty_iff] at ho
    have W : Whole c strong [{ loc := .out x d, way := way, w := b, by_ := y, far := z }] (.out x d) := ⟨ho.1.1, ho.2, _, List.mem_singleton.mpr rfl, rfl, .inr ho.1.2⟩
    simp only [ite_true]
    refine tri_bind (Q := fun _ w => (w.f = { f with stale := f.stale.filter (· != .out x d), renew := un f.renew [.out x d] }) ∧ ∀ m ∈ A.loans, (Loc.out x d, m) ∈ c.said.stores) (tri_upd fun w h => ⟨by rw [h.1], h.2⟩) fun _ => tri_upd fun w h => ⟨?_, h.2⟩
    dsimp only
    rw [h.1]
    obtain ⟨j1, j2⟩ := joined (a := f.outs.filter (·.1 != .out x d)) (k := Loc.out x d) (x := { A with has := .full })
    refine ⟨rfl, fun _ => ⟨rfl, fun _ h => h, fun _ h => h, fun _ h => .inl h⟩, (fun a ha y e => by cases List.mem_singleton.mp ha; cases e), fun l u hu => ?_, fun a ha y d e => ?_, fun l h => ?_, fun l h => ?_, fun _ h => .inr h, rfl, rfl, rfl⟩
    · by_cases e : l = .out x d
      · exact .inl (e ▸ W)
      obtain ⟨u', h1, h2⟩ := j1 l u (List.mem_filter.mpr ⟨hu, by simpa using e⟩)
      refine .inr ⟨u', h1, ?_⟩
      rcases h2 with rfl | rfl
      · exact ⟨fun _ h => h, fun h => h⟩
      · exact ⟨fun _ h => mem_un.mpr (.inl h), join_bad⟩
    · cases List.mem_singleton.mp ha; cases e; exact j2
    · by_cases e : l = .out x d
      · exact .inl (e ▸ W)
      · exact .inr (List.mem_filter.mpr ⟨h, by simpa using e⟩)
    · rcases mem_un.mp h with h | h
      · exact .inr h
      · cases List.mem_singleton.mp h; exact .inl W
/-- **One place gets it.** -/
theorem tri_store {a : Loan} {G : Got} {t : Ty} {sure : Bool} {b : Base} : Tri c (fun w => w.f = f) (store a G t sure strong b) fun _ w => Sto c [a] (fitG c.D t G).v strong f w.f ∧ Kept c a (fitG c.D t G).v := by
  unfold store
  refine by_read (by_look' (fitG c.D t G) (fun _ => rfl) ?_)
  unfold allMarks
  refine by_get fun w0 => (tri_bind (Q := fun _ w => w.f = f) ((tri_olden (F := fun f' => f' = f)).pre fun w (h : w = w0 ∧ w.f = f) => h.2) fun _ => ?_)
  have ag : ∀ {l y s r p k}, Tri c (fun w => Sto c [a] (fitG c.D t G).v strong f w.f ∧ Kept c a (fitG c.D t G).v) (if r = true then aged l y s k else pure ()) fun _ w => Sto c [a] (fitG c.D t G).v strong f w.f ∧ Kept c a (fitG c.D t G).v ∨ p = 1 := fun {l y s r p k} =>
    tri_ite (fun _ => (tri_aged (F := fun f' => Sto c [a] (fitG c.D t G).v strong f f' ∧ Kept c a (fitG c.D t G).v) fun _ _ h => ⟨sto_marks h.1 _, h.2⟩).post fun _ _ h => .inl h) fun _ => tri_pure fun _ h => .inl h
  have ag : ∀ {l y s k} {r : Bool}, Tri c (fun w => Sto c [a] (fitG c.D t G).v strong f w.f ∧ Kept c a (fitG c.D t G).v) (if r = true then aged l y s k else pure ()) fun _ w => Sto c [a] (fitG c.D t G).v strong f w.f ∧ Kept c a (fitG c.D t G).v := fun {l y s k r} =>
    (ag (p := 0)).post fun _ _ h => h.resolve_right (by simp)
  obtain ⟨l, way, b0, y0, z0⟩ := a
  cases l with
  | var x => exact tri_bind tri_intoVar fun _ => ag
  | glob n => exact tri_bind tri_intoGlob fun _ => ag
  | out x d => exact by_look' (c.exact (.out x d)) (fun _ => rfl) (tri_bind tri_intoOut fun _ => ag)
  | node => exact tri_bind tri_intoNode fun _ => tri_ite (fun _ => tri_agedIn (F := fun f' => Sto c [⟨.node, way, b0, y0, z0⟩] (fitG c.D t G).v strong f f' ∧ Kept c ⟨.node, way, b0, y0, z0⟩ (fitG c.D t G).v) fun _ _ h => ⟨sto_marks h.1 _, h.2⟩) fun _ => tri_pure fun _ h => h
  | text => exact tri_err
  | raw => exact tri_pure fun w h => ⟨by rw [h]; exact ⟨rfl, fun _ => ⟨rfl, fun _ h => h, fun _ h => h, fun _ h => .inl h⟩, (fun a ha y e => by cases List.mem_singleton.mp ha; cases e), fun _ u h => .inr ⟨u, h, fun _ h => h, fun h => h⟩, (fun a ha y d e => by cases List.mem_singleton.mp ha; cases e), fun _ h => .inr h, fun _ h => .inr h, fun _ h => .inr h, rfl, rfl, rfl⟩, trivial⟩
/-- **Each of these places gets it.** -/
theorem tri_stores {G : Got} {t : Ty} {sure : Bool} {b : Base} : Tri c (fun w => w.f = f) (forIn L PUnit.unit fun a _ => do store a G t sure strong b; pure (ForInStep.yield PUnit.unit)) fun _ w => Sto c L (fitG c.D t G).v strong f w.f ∧ ∀ a ∈ L, Kept c a (fitG c.D t G).v := by
  have k := fun w0 => tri_fold (c := c) (R := fun L w w' => Sto c L (fitG c.D t G).v strong w.f w'.f) (Z := fun a => Kept c a (fitG c.D t G).v) (l := L) (f := fun a (_ : PUnit) => do store a G t sure strong b; pure (ForInStep.yield PUnit.unit)) (fun _ => .nil)
    (fun _ _ _ _ _ h k => h.cons k) (fun a _ _ w1 => tri_bind ((tri_store (f := w1.f)).pre fun w h => by rw [h]) fun _ => tri_pure fun w h => ⟨h.1, h.2, _, rfl⟩) PUnit.unit w0
  exact ⟨(k default).mono, fun w hp he => by have := (k w).spec w rfl he; rw [hp] at this; exact this⟩
end Ku.Cover
