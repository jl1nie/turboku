import KuCore.Inv
/-! # Reading, writing and finding places

`Sat m σ Q`: started in `σ`, `m` breaks nothing, and if it comes to an end, `Q` holds then. -/
namespace KuCore
set_option linter.unusedSectionVars false
variable [Sigs]

def Sat (m : M α) (σ : Mem) (Q : α → Mem → Prop) : Prop :=
  match m σ with
  | .ok a σ' => Q a σ'
  | .broken => False
  | _ => True

theorem sat_pure {a : α} {σ : Mem} {Q : α → Mem → Prop} : Sat (pure a) σ Q ↔ Q a σ := Iff.rfl

theorem sat_bind {m : M α} {f : α → M β} {σ : Mem} {Q : β → Mem → Prop} : Sat (m >>= f) σ Q ↔ Sat m σ fun a σ' => Sat (f a) σ' Q := by
  simp only [Sat, bind]
  cases m σ <;> simp

theorem Sat.mono {m : M α} {σ : Mem} {Q R : α → Mem → Prop} (h : Sat m σ Q) (k : ∀ a σ', Q a σ' → R a σ') : Sat m σ R := by
  unfold Sat at *
  split <;> simp_all

theorem sat_halt {σ : Mem} {Q : α → Mem → Prop} : Sat halt σ Q := trivial

variable {W : World} {E : Env} {G : Tys} {P : Prog} {σ : Mem} {A : Ctx}

/-- Nothing else happened. -/
def Here (σ : Mem) (p : α → Prop) : α → Mem → Prop := fun a σ' => σ' = σ ∧ p a

/-- What `conts` says of a root is in what it says of all. -/
theorem conts_mem {r : Root} (rd : (r.deep || r.at_ == .stat) = true) : ∀ (rs : List Root) cs, r ∈ rs → conts A rs = some cs → ∃ c, conts1 A r = some c ∧ ∀ q, q ∈ (if r.w then c else c.map Root.calm) → q ∈ cs := by
  intro rs
  induction rs with
  | nil => intro cs m; simp at m
  | cons q qs ih =>
    intro cs m h
    unfold conts at h
    rcases List.mem_cons.1 m with rfl | m
    · simp only [rd, ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨c, h1, c', h2, e⟩ := h
      exact ⟨c, h1, fun q m => e ▸ List.mem_append_left _ m⟩
    · split at h
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨c, h1, c', h2, e⟩ := h
        obtain ⟨c'', h3, h4⟩ := ih c' m h2
        exact ⟨c'', h3, fun q m => e ▸ List.mem_append_right _ (h4 q m)⟩
      · exact ih cs m h

theorem DeepA.old (gd : W.Good P) (hp : Old W G) {a : Addr} (dp : DeepA G a) (o : a.obj < W.base) : DeepA W.G₀ a := by
  obtain ⟨U, t, g, s, p⟩ := dp
  obtain ⟨V, g', s'⟩ := Typed.old gd hp o (t := t) ⟨U, g, s⟩
  exact ⟨V, t, g', s', p⟩

theorem DeepA.not_flat {a : Addr} (dp : DeepA G a) : ¬ FlatA G a := by
  obtain ⟨U, t, g, s, p⟩ := dp
  exact not_flat_deep ⟨U, g, s⟩ p

/-- What is known of a type is known of it now, too, if it is there. -/
theorem FlatA.now (hp : Old W G) {a : Addr} (o : a.obj < W.base) (ty : ∃ U, G a.obj = some U) (h : FlatA W.G₀ a) : FlatA G a := by
  obtain ⟨U, t, g, s⟩ := h
  obtain ⟨V, g'⟩ := ty
  have := hp.old _ _ o g'
  rw [g] at this; cases this; exact ⟨U, t, g', s⟩

theorem SolidA.now (hp : Old W G) {a : Addr} (o : a.obj < W.base) (ty : ∃ U, G a.obj = some U) (h : SolidA W.G₀ a) : SolidA G a := by
  obtain ⟨U, t, g, s⟩ := h
  obtain ⟨V, g'⟩ := ty
  have := hp.old _ _ o g'
  rw [g] at this; cases this; exact ⟨U, t, g', s⟩

theorem DeepA.whole {G : Tys} {c : Addr} {w : List Bool} (dp : DeepA G (c.to w)) : DeepA G c := by
  obtain ⟨U, t, g, s, p⟩ := dp
  simp only [Addr.to, sub_append, Option.bind_eq_some_iff] at s
  obtain ⟨u, s, k⟩ := s
  refine ⟨U, u, g, s, ?_⟩
  cases q : u.plain
  · rfl
  · rw [sub_plain k q] at p; simp at p

/-- What may be in a place with references: that is what `conts` says. -/
theorem conts_ok (gd : W.Good P) (hp : Old W G) {rs cs : List Root} {w m : Bool} {a q : Addr} (dp : DeepA G a) (d : W.lies E G rs w a) (h : conts A rs = some cs)
    (tq : ∃ U, G q.obj = some U) (kw : a.obj < W.base → W.ok a.obj m q) (kv : ∀ (x : Nat) (t : Ty) (rs : List Root) (ls : List Loan), E[x]? = some a.obj → A[x]? = some (t, .has rs ls) → W.dens E G rs m q) :
    W.dens E G cs (w && m) q := by
  obtain ⟨r, mem, b, fl⟩ := d
  have rd : (r.deep || r.at_ == .stat) = true := by
    cases q : r.deep
    · rcases fl.1 q with f | ⟨f, _⟩
      · exact absurd f dp.not_flat
      · simp [f]
    · rfl
  obtain ⟨c, h1, h2⟩ := conts_mem rd rs cs mem h
  refine World.dens.mono (fun _ _ => id) (fun _ _ => id) h2 ?_
  -- Behind what is only looked at nothing can be written.
  suffices dc : W.dens E G c (w && m) q by
    split
    · exact dc
    · rename_i nw
      have : w = false := by
        cases w with
        | false => rfl
        | true => exact absurd (fl.2 (by simpa using nw) rfl) dp.not_flat
      subst this
      obtain ⟨r, mem, k⟩ := dc
      exact ⟨_, List.mem_map.2 ⟨r, mem, rfl⟩, root_calm k (.inl rfl)⟩
  -- What the world says, as roots.
  have world : ∀ p m, W.B p m q ∨ Stays W.ng W.G₀ m q → W.dens E G [⟨.past p, true, true⟩, ⟨.stat, false, false⟩] m q := by
    intro p m k
    rcases k with k | ⟨lt, k⟩
    · exact ⟨_, List.mem_cons_self, k, by simp⟩
    · have k := k.imp id (·.now hp (Nat.lt_of_lt_of_le lt.1 gd.ngb) tq)
      exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, lt, fun _ => k.elim (fun k => .inr ⟨rfl, k⟩) .inl, fun _ e => k.resolve_left (by simp [e])⟩
  unfold World.lie at b
  unfold conts1 at h1
  split at b <;> rename_i z <;> simp only [z] at h1
  · split at h1
    · rename_i q'; cases h1; exact dens_down gd w (kv _ _ _ _ b q')
    · simp at h1
  · cases h1
    obtain ⟨c, v, b, rfl⟩ := b
    have ob := Good.obj (a := c) gd (.inl b)
    exact world _ _ (gd.closed _ w c m q (.inl b) (dp.whole.old gd hp ob) (kw ob))
  · cases h1
    obtain ⟨c, v, b, rfl⟩ := b
    have ob := Good.obj (a := c) gd (.inr b)
    exact world _ _ (gd.closed _ w c m q (.inr b) (dp.whole.old gd hp ob) (kw ob))
  · cases h1
    refine ⟨_, List.mem_singleton.2 rfl, (gd.globs _ m q b).1 (kw (Nat.lt_of_lt_of_le b gd.ngb)), fun z => .inr ⟨rfl, ?_⟩, fun z e => ?_⟩
    · rcases fl.1 z with f | ⟨_, f⟩
      · exact absurd f dp.not_flat
      · simp [f]
    · simp only [Bool.and_eq_true] at e
      exact absurd (fl.2 z e.1) dp.not_flat

/-- A root under `filled` leads to an object with a value. -/
theorem filled_keep (gd : W.Good P) {rs : List Root} {m : Bool} {a : Addr} (f : filled A rs = true) (d : W.lies E G rs m a) :
    W.keep a.obj ∨ a.obj < W.ng ∨ ∃ (x : Nat) (t : Ty) (s : St), E[x]? = some a.obj ∧ A[x]? = some (t, s) ∧ s ≠ .empty := by
  obtain ⟨r, m, b, _⟩ := d
  have := List.all_eq_true.1 f r m
  unfold World.lie at b
  split at b
  · rename_i y at'
    simp only [at'] at this
    cases q : A[y]? with
    | none => simp [q] at this
    | some p =>
      obtain ⟨t, s⟩ := p
      refine .inr (.inr ⟨y, t, s, b, q, ?_⟩)
      rintro rfl; simp [q] at this
  · obtain ⟨c, v, b, rfl⟩ := b; exact (gd.old _ _ c (.inl b)).imp id .inl
  · obtain ⟨c, v, b, rfl⟩ := b; exact (gd.old _ _ c (.inr b)).imp id .inl
  · exact .inr (.inl b)

/-- What the references in a place with references lead to, who else has them, and the loans by which they are there. -/
theorem conts_sat (gd : W.Good P) (hp : Heap P W G σ) (vs : Vars W G σ E A) {rs cs : List Root} {w : Bool} {a : Addr} (dp : DeepA G a) (d : W.lies E G rs w a)
    (h : conts A rs = some cs) {v : Val} (e : σ.cell a.obj = some v) :
    v.full = true ∧ ∀ m r, v.has m r → W.near E G σ cs (loansAt A rs) (w && m) r ∧ W.or (Held σ E A) (w && m) r := by
  have typed : ∀ m r, v.has m r → ∃ U, G r.obj = some U := fun m r k => by
    obtain ⟨U, _, f⟩ := hp.fits _ _ e
    obtain ⟨U, _, g, _⟩ := f.typed k; exact ⟨U, g⟩
  have den : ∀ m r, v.has m r → W.dens E G cs (w && m) r := fun m r k => conts_ok gd hp dp d h (typed m r k) (fun o => hp.ok _ _ _ _ o e k) fun x t rs ls ex ax => by
    obtain ⟨o, v', e', _, _, c', k'⟩ := vs.var _ _ _ ax
    rw [ex] at e'; cases e'; rw [e] at c'; cases c'; exact (k'.2 m r k).1
  obtain ⟨r, mem, b, fl⟩ := d
  have rd : (r.deep || r.at_ == .stat) = true := by
    cases q : r.deep
    · rcases fl.1 q with f | ⟨f, _⟩
      · exact absurd f dp.not_flat
      · simp [f]
    · rfl
  obtain ⟨c, h1, _⟩ := conts_mem rd rs cs mem h
  have world : a.obj < W.base → (∀ m q, W.ok a.obj m q → W.sees (w && m) q) → ∀ m q, v.has m q → W.near E G σ cs (loansAt A rs) (w && m) q ∧ W.or (Held σ E A) (w && m) q := by
    intro l k m q z
    have := k m q (hp.ok _ _ _ _ l e z)
    exact ⟨⟨den m q z, (typed m q z).elim fun _ g => sees_live gd hp this g, .old (this.old gd)⟩, .inr this⟩
  have clo : ∀ p c v, a = c.to v → W.D p w c ∨ W.B p w c → ∀ m q, W.ok a.obj m q → W.sees (w && m) q := fun p c v e k m q o => by
    subst e
    exact (gd.closed p w c m q k (dp.whole.old gd hp (Good.obj gd k)) o).elim (fun k => .inl ⟨p, .inr k⟩) fun k => .inr k.1
  unfold World.lie at b
  split at b <;> rename_i z <;> simp only [conts1, z] at h1
  · split at h1
    · rename_i y _ t rs' ls' q'
      obtain ⟨o, v', e', _, _, c', k⟩ := vs.var _ _ _ q'
      rw [b] at e'; cases e'; rw [e] at c'; cases c'
      refine ⟨k.1, fun m q z' => ⟨⟨den m q z', (k.2 m q z').2.1, ((k.2 m q z').2.2.mono (fun _ _ => id) (fun _ _ => id) fun l lm _ => ?_).down w⟩,
        .inl ⟨m, fun k => by simp at k; exact k.2, y, t, rs', ls', a.obj, v, q', b, e, z'⟩⟩⟩
      exact List.mem_flatMap.2 ⟨r, mem, by simp [z, q', St.loans, lm]⟩
    · simp at h1
  · obtain ⟨c, u, b, ac⟩ := b
    have ao : a.obj = c.obj := by rw [ac]; rfl
    exact ⟨hp.whole (gd.old _ _ _ (.inl b)) (ao ▸ e), world (ao ▸ Good.obj gd (.inl b)) (clo _ c u ac (.inl b))⟩
  · obtain ⟨c, u, b, ac⟩ := b
    have ao : a.obj = c.obj := by rw [ac]; rfl
    exact ⟨hp.whole (gd.old _ _ _ (.inr b)) (ao ▸ e), world (ao ▸ Good.obj gd (.inr b)) (clo _ c u ac (.inr b))⟩
  · obtain ⟨U, _, g, _⟩ := dp
    obtain ⟨_, e', full⟩ := hp.stat _ _ b g
    rw [e] at e'; cases e'
    exact ⟨full, world (Nat.lt_of_lt_of_le b gd.ngb) fun m q o => .inr ((gd.globs _ m q b).1 o)⟩

/-- The value in a place. -/
theorem peek_sat (gd : W.Good P) (hp : Heap P W G σ) (vs : Vars W G σ E A) {i : PI} {w : Bool} {a : Addr} (ty : Typed G a i.ty) (lv : Live G σ a) (d : W.lies E G i.rs w a) {rs : List Root}
    (np : i.ty.plain = false) (h : conts A i.rs = some rs) : Sat (peek a) σ (Here σ fun v => Fits G v i.ty ∧ v.full = true ∧
      ∀ m r, v.has m r → W.near E G σ rs (loansAt A i.rs) (w && m) r ∧ W.or (Held σ E A) (w && m) r) := by
  obtain ⟨v, U, t, e, g, s, go⟩ := lv
  obtain ⟨U', g', s'⟩ := ty
  rw [g] at g'; cases g'; rw [s] at s'; cases s'
  obtain ⟨U', g', f⟩ := hp.fits _ _ e
  rw [g] at g'; cases g'
  rcases go with ⟨x, gx⟩ | ⟨q, lx⟩
  · have fx := f.part s gx
    have key := conts_sat gd hp vs ⟨U, _, g, s, np⟩ d h e
    simp only [Sat, peek, e, gx, get_full gx key.1, ite_true]
    exact ⟨rfl, fx, get_full gx key.1, fun m r k => key.2 m r (get_has gx k)⟩
  · have := (nums_ok (lax_ty f s lx).2).2
    rw [np] at this; simp at this

theorem get_lax {v y : Val} {w : List Bool} {q : Ty} (h : v.get w = some y) (k : v.lax w = some q) : False := by
  fun_induction Val.get v w <;> simp_all [Val.lax]

/-- The value in a place, where nobody asks for the references in it. -/
theorem peek_fill (gd : W.Good P) (hp : Heap P W G σ) (vs : Vars W G σ E A) {t : Ty} {a : Addr} (ty : Typed G a t) (lv : Live G σ a) {rs : List Root} {w : Bool} (d : W.lies E G rs w a)
    (h : filled A rs = true) : Sat (peek a) σ (Here σ fun v => Fits G v t ∧ v.full = true ∧ (t.nums = false → ∃ V, σ.cell a.obj = some V ∧ V.get a.way = some v)) := by
  obtain ⟨v, U, t', e, g, s, go⟩ := lv
  obtain ⟨U', g', s'⟩ := ty
  rw [g] at g'; cases g'; rw [s] at s'; cases s'
  obtain ⟨U', g', f⟩ := hp.fits _ _ e
  rw [g] at g'; cases g'
  have full : v.full = true := by
    rcases filled_keep gd h d with k | k | ⟨y, t, s, ey, ay, n⟩
    · exact hp.keep _ _ k e
    · obtain ⟨_, e', full⟩ := hp.stat _ _ k g
      rw [e] at e'; cases e'; exact full
    · obtain ⟨o, v', e', _, _, c, k⟩ := vs.var y t s ay
      rw [ey] at e'; cases e'; rw [e] at c; cases c
      cases s with
      | empty => exact absurd rfl n
      | gone => exact k
      | has => exact k.1
  rcases go with ⟨x, gx⟩ | ⟨q, lx⟩
  · simp only [Sat, peek, e, gx, get_full gx full, ite_true]
    exact ⟨rfl, f.part s gx, get_full gx full, fun _ => ⟨v, rfl, gx⟩⟩
  · obtain ⟨rfl, nu⟩ := lax_ty f s lx
    have ng : v.get a.way = none := by
      cases h : v.get a.way with
      | none => rfl
      | some y => exact (get_lax h lx).elim
    have so := startV_ok (G := G) (σ.fog σ.time a) q 0 (nums_ok nu).1
    simp only [Sat, peek, e, ng, lx]
    exact ⟨rfl, so.1, so.2.1, fun n => by rw [nu] at n; simp at n⟩

/-- What has no owner can be copied. -/
theorem load_of {a : Addr} {Q : Val → Prop} (h : Sat (peek a) σ (Here σ Q)) (k : ∀ v, Q v → v.owns = false) : Sat (load a) σ (Here σ Q) :=
  sat_bind.2 (h.mono fun v σ' q => by obtain ⟨rfl, q⟩ := q; simp only [k v q]; exact ⟨rfl, q⟩)

theorem load_sat (gd : W.Good P) (hp : Heap P W G σ) (vs : Vars W G σ E A) {i : PI} {w : Bool} {a : Addr} (no : i.ty.owns = false) (ty : Typed G a i.ty) (lv : Live G σ a) (d : W.lies E G i.rs w a) {rs : List Root}
    (np : i.ty.plain = false) (h : conts A i.rs = some rs) : Sat (load a) σ (Here σ fun v => Fits G v i.ty ∧ v.full = true ∧
      ∀ m r, v.has m r → W.near E G σ rs (loansAt A i.rs) (w && m) r ∧ W.or (Held σ E A) (w && m) r) :=
  load_of (peek_sat gd hp vs ty lv d np h) fun _ k => k.1.owns no

theorem load_fill (gd : W.Good P) (hp : Heap P W G σ) (vs : Vars W G σ E A) {t : Ty} {a : Addr} (no : t.owns = false) (ty : Typed G a t) (lv : Live G σ a) {rs : List Root} {w : Bool} (d : W.lies E G rs w a)
    (h : filled A rs = true) : Sat (load a) σ (Here σ fun v => Fits G v t ∧ v.full = true ∧ (t.nums = false → ∃ V, σ.cell a.obj = some V ∧ V.get a.way = some v)) :=
  load_of (peek_fill gd hp vs ty lv d h) fun _ k => k.1.owns no

/-- A variable whose type and state are known. -/
theorem var_sat (hp : Heap P W G σ) (vs : Vars W G σ E A) {x : Nat} {t : Ty} {s : St} (h : A[x]? = some (t, s)) (n : s ≠ .empty) (no : t.owns = false) :
    Sat (var E x) σ (Here σ fun v => Fits G v t ∧ v.full = true ∧ W.stOk E G σ v s ∧ ∀ m r, (∃ rs ls, s = .has rs ls) → v.has m r → Held σ E A m r) := by
  obtain ⟨o, v, e, _, g, c, k⟩ := vs.var x t s h
  have full : v.full = true := by
    cases s with
    | empty => exact absurd rfl n
    | gone => exact k
    | has => exact k.1
  obtain ⟨U, g', f⟩ := hp.fits _ _ c
  rw [g] at g'; cases g'
  simp only [var, e]
  refine load_of (a := ⟨o, []⟩) (Q := fun v => _ ∧ _ ∧ _ ∧ _) ?_ fun _ k => k.1.owns no
  simp only [Sat, peek, c, Val.get, full, ite_true]
  exact ⟨rfl, f, full, k, fun m r ⟨rs, ls, q⟩ z => ⟨x, t, rs, ls, o, v, q ▸ h, e, c, z⟩⟩

theorem num_sat (hp : Heap P W G σ) (vs : Vars W G σ E A) {x : Nat} {t : Ty} {rs : List Root} {ls : List Loan} (h : A[x]? = some (t, .has rs ls)) (i : t = .bool ∨ ∃ s b, t = .int s b) :
    Sat (num E x) σ (Here σ fun n => Fits G (.num n) t) := by
  refine sat_bind.2 ((var_sat hp vs h (by simp) (by rcases i with rfl | ⟨_, _, rfl⟩ <;> rfl)).mono fun v σ' k => ?_)
  obtain ⟨rfl, f, full, _⟩ := k
  rcases i with rfl | ⟨s, b, rfl⟩ <;> cases v <;> simp [Fits, Val.full] at f full <;> exact ⟨rfl, by simpa [Fits] using f⟩

theorem isInt_sat (hp : Heap P W G σ) (vs : Vars W G σ E A) {x : Nat} (h : isInt A x = true) : Sat (num E x) σ (Here σ fun _ => True) := by
  unfold isInt at h
  split at h
  · rename_i s b rs ls e
    exact (num_sat hp vs e (.inr ⟨_, _, rfl⟩)).mono fun _ _ k => ⟨k.1, trivial⟩
  · simp at h

/-! ## Places -/

theorem still_elem (t : Ty) : ∀ (i n : Nat), i < n → (Ty.arr n t).still (elem i) = true
  | 0, n + 1, _ => by simp [elem, Ty.still]
  | i + 1, n + 1, h => by
    have := still_elem t i n (by omega)
    simpa [elem, Ty.still, List.replicate_succ] using this

theorem still_skip (t : Ty) : ∀ (i n : Nat), i ≤ n → (Ty.arr n t).still (List.replicate i true) = true
  | 0, n, _ => by simp [Ty.still]
  | i + 1, n + 1, h => by
    have := still_skip t i n (by omega)
    simpa [Ty.still, List.replicate_succ] using this

/-- The steps are the whole way. -/
def Way : Ty → List Step → List Bool → Prop
  | _, [], w => w = []
  | .pair a _, .fld false :: l, false :: w => Way a l w
  | .pair _ b, .fld true :: l, true :: w => Way b l w
  | .own _ t, .fld true :: l, true :: w => Way t l w
  | .arr _ t, .elem :: l, w | .list _ t, .elem :: l, w => ∃ i w', w = elem i ++ w' ∧ Way t l w'
  | _, _, _ => False

theorem Way.pre {U : Ty} {l : List Step} {v : List Bool} (h : Way U l v) : Pre U l v := by
  fun_induction Way U l v
  · simp only [Pre]
  · rename_i ih; exact ih h
  · rename_i ih; exact ih h
  · rename_i ih; exact ih h
  · rename_i ih; obtain ⟨i, w', e, h⟩ := h; exact ⟨i, w', e, ih _ h⟩
  · rename_i ih; obtain ⟨i, w', e, h⟩ := h; exact ⟨i, w', e, ih _ h⟩
  · exact h.elim

theorem sub_elem' {n : Nat} {t : Ty} : ∀ {i : Nat} {w : List Bool} {u : Ty} {n : Nat}, (Ty.arr n t).sub (elem i ++ w) = some u → t.sub w = some u := by
  intro i
  induction i with
  | zero => intro w u n h; cases n <;> simp [elem, Ty.sub] at h; exact h
  | succ i ih => intro w u n h; cases n <;> simp [elem, List.replicate_succ, Ty.sub] at h; exact ih (by simpa [elem] using h)

theorem list_elem' {n : Nat} {t : Ty} : ∀ {i : Nat} {w : List Bool} {u : Ty} {n : Nat}, (Ty.list n t).sub (elem i ++ w) = some u → t.sub w = some u := by
  intro i
  induction i with
  | zero => intro w u n h; cases n <;> simp [elem, Ty.sub] at h; exact h
  | succ i ih => intro w u n h; cases n <;> simp [elem, List.replicate_succ, Ty.sub] at h; exact ih (by simpa [elem] using h)

theorem Way.fld {U s t : Ty} {l : List Step} {v : List Bool} (b : Bool) (h : Way U l v) (k : U.sub v = some (.pair s t)) : Way U (l ++ [.fld b]) (v ++ [b]) := by
  fun_induction Way U l v
  · subst h; simp [Ty.sub] at k; subst k; cases b <;> simp [Way]
  · rename_i ih; exact ih h (by simpa [Ty.sub] using k)
  · rename_i ih; exact ih h (by simpa [Ty.sub] using k)
  · rename_i ih; exact ih h (by simpa [Ty.sub] using k)
  · rename_i ih; obtain ⟨i, w', rfl, h⟩ := h; exact ⟨i, w' ++ [b], by simp, ih _ h (sub_elem' (n := 0) k)⟩
  · rename_i ih; obtain ⟨i, w', rfl, h⟩ := h; exact ⟨i, w' ++ [b], by simp, ih _ h (list_elem' (n := 0) k)⟩
  · exact h.elim

theorem Way.owned {U t : Ty} {n : Nat} {l : List Step} {v : List Bool} (h : Way U l v) (k : U.sub v = some (.own n t)) : Way U (l ++ [.fld true]) (v ++ [true]) := by
  fun_induction Way U l v
  · subst h; simp [Ty.sub] at k; subst k; simp [Way]
  · rename_i ih; exact ih h (by simpa [Ty.sub] using k)
  · rename_i ih; exact ih h (by simpa [Ty.sub] using k)
  · rename_i ih; exact ih h (by simpa [Ty.sub] using k)
  · rename_i ih; obtain ⟨i, w', rfl, h⟩ := h; exact ⟨i, w' ++ [true], by simp, ih _ h (sub_elem' (n := 0) k)⟩
  · rename_i ih; obtain ⟨i, w', rfl, h⟩ := h; exact ⟨i, w' ++ [true], by simp, ih _ h (list_elem' (n := 0) k)⟩
  · exact h.elim

theorem Way.elem {U t : Ty} {n : Nat} {l : List Step} {v : List Bool} (i : Nat) (h : Way U l v) (k : U.sub v = some (.arr n t) ∨ U.sub v = some (.list n t)) : Way U (l ++ [.elem]) (v ++ KuCore.elem i) := by
  fun_induction Way U l v
  · subst h; simp [Ty.sub] at k; rcases k with rfl | rfl <;> exact ⟨i, [], by simp, by simp [Way]⟩
  · rename_i ih; exact ih h (by simpa [Ty.sub] using k)
  · rename_i ih; exact ih h (by simpa [Ty.sub] using k)
  · rename_i ih; exact ih h (by simpa [Ty.sub] using k)
  · rename_i ih; obtain ⟨j, w', rfl, h⟩ := h; exact ⟨j, w' ++ KuCore.elem i, by simp, ih _ h (k.imp (sub_elem' (n := 0)) (sub_elem' (n := 0)))⟩
  · rename_i ih; obtain ⟨j, w', rfl, h⟩ := h; exact ⟨j, w' ++ KuCore.elem i, by simp, ih _ h (k.imp (list_elem' (n := 0)) (list_elem' (n := 0)))⟩
  · exact h.elim

/-- How one came to a place: all the way in an own variable, or from a reference that somebody has; if it is not shut, then no enum or list
that matters is between. -/
def Back (W : World) (E : Env) (G : Tys) (σ : Mem) (A : Ctx) (i : PI) (a : Addr) : Prop :=
  (∃ x U, i.x = some x ∧ E[x]? = some a.obj ∧ G a.obj = some U ∧ Way U i.way a.way ∧ i.w = true ∧ i.free = false)
    ∨ (i.way.contains .deref = true ∨ i.x = none) ∧ ∃ b, W.or (Held σ E A) i.w b ∧ (∃ w, a = b.to w) ∧ (i.shut = false → Part G b a) ∧ Cover W E G i.ls i.w b

/-- What holds of a place. -/
def PlaceOk (W : World) (E : Env) (G : Tys) (σ : Mem) (A : Ctx) (i : PI) (a : Addr) : Prop :=
  Typed G a i.ty ∧ W.lies E G i.rs i.w a ∧ Live G σ a ∧ Back W E G σ A i a ∧ (i.shut = false → W.dens E G i.rs i.w a)

theorem Part.step {b a : Addr} {t u : Ty} {w : List Bool} (h : Part G b a) (ty : Typed G a t) (s : t.solid w = true) (k : t.sub w = some u) : Part G b (a.to w) := by
  obtain ⟨v, U, t', u', rfl, g, s', so, e⟩ := h
  obtain ⟨U', g', e'⟩ := ty
  simp only [Addr.to] at g' e'
  rw [g] at g'; cases g'
  simp only [sub_append, s', Option.bind_some, e, Option.some.injEq] at e'; subst e'
  exact ⟨v ++ w, U, t', u, to_to .., g, s', solid_append so e s k, by simp [sub_append, e, k]⟩

theorem Live.step {a : Addr} {t u : Ty} {w : List Bool} (hp : Heap P W G σ) (h : Live G σ a) (ty : Typed G a t) (s : t.still w = true) (k : t.sub w = some u) : Live G σ (a.to w) := by
  obtain ⟨v, U, t', e, g, s', go⟩ := h
  obtain ⟨U', g', e'⟩ := ty
  rw [g] at g'; cases g'; rw [s'] at e'; cases e'
  obtain ⟨U', g', f⟩ := hp.fits _ _ e
  rw [g] at g'; cases g'
  exact ⟨v, U, u, e, g, by simp [Addr.to, sub_append, s', k], goes_still f s' go s k⟩

/-- On to a part. -/
theorem PlaceOk.step (gd : W.Good P) (hp : Heap P W G σ) {i : PI} {a : Addr} (h : PlaceOk W E G σ A i a) {u : Ty} {w : List Bool} {l : List Step} (s : i.ty.still w = true) (k : i.ty.sub w = some u)
    (way : ∀ U, G a.obj = some U → Way U i.way a.way → Way U (i.way ++ l) (a.way ++ w)) : PlaceOk W E G σ A { i with ty := u, rs := ofPlace u i.rs, way := i.way ++ l } (a.to w) := by
  obtain ⟨ty, d, lv, bk, sh⟩ := h
  refine ⟨ty.to k, lies_ofPlace (ty.to k) (lies_to ty k d), lv.step hp ty s k, ?_, fun e => dens_ofPlace (ty.to k) (dens_to gd hp ty k (.inr (still_solid s)) (sh e))⟩
  rcases bk with ⟨x, U, e1, e2, g, wy, r⟩ | ⟨n, b, sb, ⟨v, rfl⟩, pt, cv⟩
  · exact .inl ⟨x, U, e1, e2, g, way U g wy, r⟩
  · exact .inr ⟨n.imp (fun n => by simpa using Or.inl (by simpa using n)) id, b, sb, ⟨v ++ w, to_to ..⟩, fun e => (pt e).step ty (still_solid s) k, cv⟩

/-- Who may write a part of something may write the whole. -/
theorem to_hurts {b r : Addr} {w : List Bool} (h : Hurts G (b.to w) r) : Hurts G b r := by
  obtain ⟨z, U, t, u, rfl, g, s, e, so⟩ := h
  simp only [Addr.to, sub_append, Option.bind_eq_some_iff] at g s
  obtain ⟨t', s, k⟩ := s
  refine ⟨w ++ z, U, t', u, to_to .., g, s, by simp [sub_append, k, e], ?_⟩
  cases q : t'.solid (w ++ z)
  · rfl
  · rw [solid_tail q k e] at so; simp at so

theorem solid_elem {t : Ty} (tn : t.nums = true) {m n : Nat} (l : m < n) : (Ty.list n t).solid (elem m) = true := by
  have sb := list_elem t m n l
  have : ∃ b w, elem m = b :: w := by cases m <;> simp [elem, List.replicate_succ]
  obtain ⟨b, w, eb⟩ := this
  rw [eb] at sb ⊢; simp [Ty.solid, tn, sb]

/-- On to an element that is there now. Nobody says that it stays. -/
theorem PlaceOk.ent (gd : W.Good P) (hp : Heap P W G σ) {i : PI} {a : Addr} (h : PlaceOk W E G σ A i a) {n m : Nat} {t : Ty} (q : i.ty = .list n t) (l : m < n) {V v y : Val} (e : σ.cell a.obj = some V)
    (gv : V.get a.way = some v) (gy : v.get (elem m) = some y) :
    PlaceOk W E G σ A { i with ty := t, rs := ofPlace t i.rs, way := i.way ++ [.elem], shut := i.shut || !t.nums } (a.to (elem m)) := by
  obtain ⟨ty, d, lv, bk, sh⟩ := h
  have sb : i.ty.sub (elem m) = some t := by rw [q]; exact list_elem _ _ _ l
  have so : t.nums = true → i.ty.solid (elem m) = true := fun tn => by rw [q]; exact solid_elem tn l
  obtain ⟨_, U, _, _, g, s, _⟩ := lv
  have live : Live G σ (a.to (elem m)) := ⟨V, U, t, e, g, by
    obtain ⟨U', g', s'⟩ := ty.to sb; simp only [Addr.to] at g' s' ⊢; rw [g] at g'; cases g'; exact s', .inl ⟨y, by simp [Addr.to, get_append, gv, gy]⟩⟩
  refine ⟨ty.to sb, lies_ofPlace (ty.to sb) (lies_to ty sb d), live, ?_, fun e => ?_⟩
  · rcases bk with ⟨x, U, e1, e2, g, wy, r⟩ | ⟨dr, b, sb', ⟨v, rfl⟩, pt, cv⟩
    · obtain ⟨U', g', s'⟩ := ty
      rw [g] at g'; cases g'
      exact .inl ⟨x, U, e1, e2, g, wy.elem _ (.inr (q ▸ s')), r⟩
    · refine .inr ⟨dr.imp (fun n => by simpa using n) id, b, sb', ⟨v ++ elem m, to_to ..⟩, fun e => ?_, cv⟩
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at e
      exact (pt e.1).step ty (so e.2) sb
  · simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at e
    exact dens_ofPlace (ty.to sb) (dens_to gd hp ty sb (.inr (so e.2)) (sh e.1))

/-- A place in a global variable or a node. -/
theorem stat_place (gd : W.Good P) (hp : Heap P W G σ) {a : Addr} {t : Ty} {w : Bool} (lt : a.obj < W.ng) (so : SolidA W.G₀ a) (ty : Typed G a t) : PlaceOk W E G σ A (statPI t w) a := by
  have lb := Nat.lt_of_lt_of_le lt gd.ngb
  have d := dens_ofPlace (W := W) (E := E) (rs := [⟨.stat, true, true⟩]) (m := w) ty ⟨_, List.mem_singleton.2 rfl, ⟨lt, so⟩, by simp⟩
  exact ⟨ty, dens_lies d, ty.elim fun U g => stat_live hp lt so lb g.1,
    .inr ⟨.inr rfl, a, .inr (.inr ⟨lt, so⟩), ⟨[], (to_nil _).symm⟩, fun _ => .refl ty, .old lb⟩, fun _ => d⟩

/-- What a `Shared` leads to. -/
theorem slot_ok (gd : W.Good P) (hp : Heap P W G σ) {o n j : Nat} {t : Ty} {N : Node} (g : G o = some (.slot n j t)) (hn : P.nodes[n]? = some N) :
    o < W.ng ∧ ∃ u, N.variants[j]? = some u ∧ t = .pair N.common u := by
  have lt := hp.slots _ _ _ _ g
  have := (gd.slots _ _ _ _ (hp.old _ _ (Nat.lt_of_lt_of_le lt gd.ngb) g)).2
  simp only [Prog.content, hn, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at this
  obtain ⟨u, e, rfl⟩ := this
  exact ⟨lt, u, e, rfl⟩

theorem addr_sat (gd : W.Good P) (hp : Heap P W G σ) (vs : Vars W G σ E A) : ∀ (p : Place) (i : PI), place P A p = some i → Sat (addr E p) σ (Here σ (PlaceOk W E G σ A i)) := by
  intro p
  induction p with
  | var x =>
    intro i h
    simp only [place, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨⟨t, s⟩, e, h⟩ := h
    subst h
    obtain ⟨o, v, e', _, g, c, k⟩ := vs.var x t s e
    have ty : Typed G ⟨o, []⟩ t := ⟨t, g, by simp [Ty.sub]⟩
    simp only [Sat, addr, e']
    have d := dens_ofPlace (W := W) (E := E) (rs := [⟨.loc x, true, true⟩]) (m := true) ty ⟨_, List.mem_singleton.2 rfl, e', by simp⟩
    exact ⟨rfl, ty, dens_lies d, ⟨v, t, t, c, g, by simp [Ty.sub], goes_nil v⟩, .inl ⟨x, t, rfl, e', g, by simp [Way], rfl, rfl⟩, fun _ => d⟩
  | glob g =>
    intro i h
    simp only [place, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨Q, e, h⟩ := h
    subst h
    have lt : g < W.ng := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.1 e).1 gd.ng
    exact ⟨rfl, stat_place gd hp lt ⟨Q.ty, Q.ty, gd.glob _ _ e, by simp [Ty.sub], by simp [Ty.solid]⟩ ⟨Q.ty, hp.glob _ _ e, by simp [Ty.sub]⟩⟩
  | com p ih =>
    intro i h
    simp only [place, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨j, e, h⟩ := h
    split at h
    · simp at h
    rename_i fl
    split at h
    · rename_i n q
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨N, hn, h⟩ := h
      subst h
      refine sat_bind.2 ((ih j e).mono fun a σ' k => ?_)
      obtain ⟨rfl, ok⟩ := k
      refine sat_bind.2 ((load_fill gd hp vs (by rw [q]; rfl) ok.1 ok.2.2.1 ok.2.1 (by simpa using fl)).mono fun v σ' z => ?_)
      obtain ⟨rfl, f, full, _⟩ := z
      rw [q] at f
      cases v <;> simp [Fits, Val.full] at f full
      rename_i o
      obtain ⟨i, t, g⟩ := f
      obtain ⟨lt, u, _, rfl⟩ := slot_ok gd hp g hn
      have g0 := hp.old _ _ (Nat.lt_of_lt_of_le lt gd.ngb) g
      exact ⟨rfl, stat_place gd hp lt ⟨_, N.common, g0, by simp [Ty.sub], by simp [Ty.solid]⟩ ⟨_, g, by simp [Ty.sub]⟩⟩
    · simp at h
  | fld p b ih =>
    intro i h
    simp only [place, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨j, e, h⟩ := h
    split at h
    · rename_i s t q
      simp only [Option.some.injEq] at h; subst h
      refine sat_bind.2 ((ih j e).mono fun a σ' k => ?_)
      obtain ⟨rfl, k⟩ := k
      have sb : j.ty.sub [b] = some (if b then t else s) := by rw [q]; cases b <;> simp [Ty.sub]
      refine ⟨rfl, k.step gd hp (by rw [q]; cases b <;> simp [Ty.still]) sb fun U g w => ?_⟩
      obtain ⟨⟨U', g', s'⟩, _⟩ := k
      rw [g] at g'; cases g'; exact w.fld b (q ▸ s')
    · rename_i n t q
      split at h
      · rename_i k
        cases k
        simp only [Option.some.injEq] at h; subst h
        refine sat_bind.2 ((ih j e).mono fun a σ' k => ?_)
        obtain ⟨rfl, k⟩ := k
        have sb : j.ty.sub [true] = some t := by rw [q]; simp [Ty.sub]
        refine ⟨rfl, k.step gd hp (by rw [q]; simp [Ty.still]) sb fun U g w => ?_⟩
        obtain ⟨⟨U', g', s'⟩, _⟩ := k
        rw [g] at g'; cases g'; exact w.owned (q ▸ s')
      · simp at h
    · simp at h
  | idx p n x ih =>
    intro i h
    simp only [place, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨j, e, h⟩ := h
    split at h
    · simp at h
    · rename_i ix
      split at h
      · rename_i k t q
        split at h
        · rename_i kn
          simp only [Option.some.injEq] at h; subst h; subst kn
          refine sat_bind.2 ((ih j e).mono fun a σ' k => ?_)
          obtain ⟨rfl, ok⟩ := k
          refine sat_bind.2 ((isInt_sat hp vs (by simpa using ix)).mono fun m σ' k => ?_)
          obtain ⟨rfl, _⟩ := k
          split
          · rename_i r
            have sb := sub_elem t m.toNat k (by omega)
            rw [← q] at sb
            refine ⟨rfl, ok.step gd hp (by rw [q]; exact still_elem t _ _ (by omega)) sb fun U g w => ?_⟩
            obtain ⟨⟨U', g', s'⟩, _⟩ := ok
            rw [g] at g'; cases g'; exact w.elem _ (.inl (q ▸ s'))
          · trivial
        · simp at h
      · simp at h
  | ent p x ih =>
    intro i h
    simp only [place, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨j, e, h⟩ := h
    split at h
    · simp at h
    · rename_i ix
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at ix
      split at h
      · rename_i k t q
        simp only [Option.some.injEq] at h; subst h
        refine sat_bind.2 ((ih j e).mono fun a σ' k => ?_)
        obtain ⟨rfl, ok⟩ := k
        refine sat_bind.2 ((peek_fill gd hp vs ok.1 ok.2.2.1 ok.2.1 ix.2).mono fun v σ' z => ?_)
        obtain ⟨rfl, f, _, there⟩ := z
        refine sat_bind.2 ((isInt_sat hp vs ix.1).mono fun m σ' z => ?_)
        obtain ⟨rfl, _⟩ := z
        rw [q] at f
        obtain ⟨c, n, ls, cn, el, _⟩ := list_ok f
        simp only [ls]
        split
        · rename_i r
          obtain ⟨y, gy, _⟩ := el m.toNat (by omega)
          obtain ⟨V, cv, gv⟩ := there (by rw [q]; rfl)
          exact ⟨rfl, ok.ent gd hp q (by omega) cv gv gy⟩
        · trivial
      · simp at h
  | deref p ih =>
    intro i h
    simp only [place, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨j, e, h⟩ := h
    split at h
    · rename_i m t q
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨rs, c, h⟩ := h
      subst h
      refine sat_bind.2 ((ih j e).mono fun a σ' k => ?_)
      obtain ⟨rfl, ty, d, lv, _⟩ := k
      refine sat_bind.2 ((load_sat gd hp vs (by rw [q]; rfl) ty lv d (by simp [q, Ty.plain]) c).mono fun v σ' k => ?_)
      obtain ⟨rfl, f, full, h⟩ := k
      rw [q] at f
      cases v <;> simp [Fits, Val.full] at f full
      rename_i k b
      obtain ⟨rfl, U, g, s⟩ := f
      obtain ⟨⟨d', lv', cv⟩, sb⟩ := h _ b ⟨rfl, rfl⟩
      have d := dens_ofPlace ⟨U, g, s⟩ d'
      exact ⟨rfl, ⟨U, g, s⟩, dens_lies d, lv', .inr ⟨.inl (by simp), b, sb, ⟨[], (to_nil _).symm⟩, fun _ => .refl ⟨U, g, s⟩, cv.mono (fun _ _ => id) (fun _ _ => id) fun _ m _ => List.mem_append_right _ m⟩, fun _ => d⟩
    · simp at h
  | «at» p x ih =>
    intro i h
    simp only [place, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨j, e, h⟩ := h
    split at h
    · simp at h
    · rename_i ix
      split at h
      · rename_i m t q
        simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨rs, c, h⟩ := h
        subst h
        refine sat_bind.2 ((ih j e).mono fun a σ' k => ?_)
        obtain ⟨rfl, ty, d, lv, _⟩ := k
        refine sat_bind.2 ((load_sat gd hp vs (by rw [q]; rfl) ty lv d (by simp [q, Ty.plain]) c).mono fun v σ' k => ?_)
        obtain ⟨rfl, f, full, h⟩ := k
        refine sat_bind.2 ((isInt_sat hp vs (by simpa using ix)).mono fun m σ' k => ?_)
        obtain ⟨rfl, _⟩ := k
        rw [q] at f
        cases v <;> simp [Fits, Val.full] at f full
        · rename_i m' b n
          obtain ⟨rfl, U, g, q', s, k, it, l, _⟩ := f
          simp only
          split
          · have ty : Typed G (b.to (elem m.toNat)) t := ⟨U, g, by simp only [Addr.to, sub_append, s, Option.bind_some]; exact items_elem it (by omega)⟩
            obtain ⟨⟨d', lv', cv⟩, see⟩ := h _ _ ⟨rfl, m.toNat, by omega, rfl⟩
            have d := dens_ofPlace ty d'
            exact ⟨rfl, ty, dens_lies d, lv',
              .inr ⟨.inl (by simp), _, see, ⟨[], (to_nil _).symm⟩, fun _ => .refl ty, cv.mono (fun _ _ => id) (fun _ _ => id) fun _ m _ => List.mem_append_right _ m⟩, fun _ => d⟩
          · trivial
        · trivial
      · simp at h

theorem lies_bare (gd : W.Good P) (vs : E.length = A.length) (new : ∀ x o : Nat, E[x]? = some o → W.base ≤ o) {rs : List Root} {m : Bool} {a : Addr} (d : W.lies E G rs m a) : ¬ W.bare a.obj := by
  obtain ⟨r, _, b, _⟩ := d
  unfold World.lie at b
  split at b
  · intro h; have := (gd.bare _ h).2; have := new _ _ b; omega
  · obtain ⟨c, w, b, rfl⟩ := b; exact Good.nobare gd (a := c) (.inl b)
  · obtain ⟨c, w, b, rfl⟩ := b; exact Good.nobare gd (a := c) (.inr b)
  · intro h; have := (gd.bare _ h).1; omega

end KuCore
