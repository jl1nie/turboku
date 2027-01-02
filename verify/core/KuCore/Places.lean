import KuCore.Inv
/-! # Reading, writing and finding places

`Sat m σ Q`: started in `σ`, `m` breaks nothing, and if it comes to an end, `Q` holds then. -/
namespace KuCore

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
theorem conts_mem {r : Root} (rd : (r.deep || r.at_ == .stat) = true) : ∀ (rs : List Root) cs, r ∈ rs → conts A rs = some cs → ∃ c, conts1 A r = some c ∧ ∀ q, q ∈ c → q ∈ cs := by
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

theorem DeepA.old (gd : W.Good P) (hp : Heap W G σ) {a : Addr} (dp : DeepA G a) (o : a.obj < W.base) : DeepA W.G₀ a := by
  obtain ⟨U, t, g, s, p⟩ := dp
  obtain ⟨V, g', s'⟩ := Typed.old gd hp o (t := t) ⟨U, g, s⟩
  exact ⟨V, t, g', s', p⟩

theorem DeepA.not_flat {a : Addr} (dp : DeepA G a) : ¬ FlatA G a := by
  obtain ⟨U, t, g, s, p⟩ := dp
  exact not_flat_deep ⟨U, g, s⟩ p

/-- What may be in a place with references: that is what `conts` says. -/
theorem conts_ok (gd : W.Good P) (hp : Heap W G σ) {rs cs : List Root} {w m : Bool} {a q : Addr} (dp : DeepA G a) (d : W.dens E G rs w a) (h : conts A rs = some cs)
    (kw : a.obj < W.base → W.ok a.obj m q) (kv : ∀ (x : Nat) (t : Ty) (rs : List Root) (ls : List Loan), E[x]? = some a.obj → A[x]? = some (t, .has rs ls) → W.dens E G rs m q) :
    W.dens E G cs (w && m) q := by
  obtain ⟨r, mem, b, fl⟩ := d
  have rd : (r.deep || r.at_ == .stat) = true := by
    cases q : r.deep
    · rcases fl q with f | ⟨f, _⟩
      · exact absurd f dp.not_flat
      · simp [f]
    · rfl
  obtain ⟨c, h1, h2⟩ := conts_mem rd rs cs mem h
  refine World.dens.mono (fun _ _ => id) (fun _ _ => id) h2 ?_
  -- What the world says, as roots.
  have world : ∀ p m q, W.B p m q ∨ Stays W.ng W.G₀ m q → W.dens E G [⟨.past p, true⟩, ⟨.stat, false⟩] m q := by
    intro p m q k
    rcases k with k | ⟨lt, k⟩
    · exact ⟨_, List.mem_cons_self, k, by simp⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, lt, fun _ => k.elim (fun k => .inr ⟨rfl, k⟩) fun k => .inl (k.mono hp.ext)⟩
  unfold World.at_ at b
  unfold conts1 at h1
  split at b <;> rename_i z <;> simp only [z] at h1
  · split at h1
    · rename_i q'; cases h1; exact dens_down gd w (kv _ _ _ _ b q')
    · simp at h1
  · cases h1
    have ob := Good.obj (a := a) gd (.inl b)
    exact world _ _ _ (gd.closed _ w a m q (.inl b) (dp.old gd hp ob) (kw ob))
  · cases h1
    have ob := Good.obj (a := a) gd (.inr b)
    exact world _ _ _ (gd.closed _ w a m q (.inr b) (dp.old gd hp ob) (kw ob))
  · cases h1
    refine ⟨_, List.mem_singleton.2 rfl, (gd.globs _ m q b.1).1 (kw (Nat.lt_of_lt_of_le b.1 gd.ngb)), fun z => .inr ⟨rfl, ?_⟩⟩
    rcases fl z with f | ⟨_, f⟩
    · exact absurd f dp.not_flat
    · simp [f]

/-- A root under `filled` leads to an object with a value. -/
theorem filled_keep (gd : W.Good P) {rs : List Root} {m : Bool} {a : Addr} (f : filled A rs = true) (d : W.dens E G rs m a) :
    W.keep a.obj ∨ ∃ (x : Nat) (t : Ty) (s : St), E[x]? = some a.obj ∧ A[x]? = some (t, s) ∧ s ≠ .empty := by
  obtain ⟨r, m, b, _⟩ := d
  have := List.all_eq_true.1 f r m
  unfold World.at_ at b
  split at b
  · rename_i y at'
    simp only [at'] at this
    cases q : A[y]? with
    | none => simp [q] at this
    | some p =>
      obtain ⟨t, s⟩ := p
      refine .inr ⟨y, t, s, b, q, ?_⟩
      rintro rfl; simp [q] at this
  · exact .inl (gd.old _ _ _ (.inl b))
  · exact .inl (gd.old _ _ _ (.inr b))
  · exact .inl (gd.stat _ b.1)

/-- What the references in a place with references lead to, who else has them, and the loans by which they are there. -/
theorem conts_sat (gd : W.Good P) (hp : Heap W G σ) (vs : Vars W G σ E A) {rs cs : List Root} {w : Bool} {a : Addr} (dp : DeepA G a) (d : W.dens E G rs w a)
    (h : conts A rs = some cs) {v : Val} (e : σ.cell a.obj = some v) :
    v.full = true ∧ ∀ m r, v.has m r → W.near E G σ cs (loansAt A rs) (w && m) r ∧ W.or (Held σ E A) (w && m) r := by
  have den : ∀ m r, v.has m r → W.dens E G cs (w && m) r := fun m r k => conts_ok gd hp dp d h (fun o => hp.ok _ _ _ _ o e k) fun x t rs ls ex ax => by
    obtain ⟨o, v', e', _, _, c', k'⟩ := vs.var _ _ _ ax
    rw [ex] at e'; cases e'; rw [e] at c'; cases c'; exact (k'.2 m r k).1
  obtain ⟨r, mem, b, fl⟩ := d
  have rd : (r.deep || r.at_ == .stat) = true := by
    cases q : r.deep
    · rcases fl q with f | ⟨f, _⟩
      · exact absurd f dp.not_flat
      · simp [f]
    · rfl
  obtain ⟨c, h1, _⟩ := conts_mem rd rs cs mem h
  have world : a.obj < W.base → (∀ m q, W.ok a.obj m q → W.sees (w && m) q) → ∀ m q, v.has m q → W.near E G σ cs (loansAt A rs) (w && m) q ∧ W.or (Held σ E A) (w && m) q := by
    intro l k m q z
    have := k m q (hp.ok _ _ _ _ l e z)
    exact ⟨⟨den m q z, sees_live gd hp this, .old (this.old gd)⟩, .inr this⟩
  have clo : ∀ p, W.D p w a ∨ W.B p w a → ∀ m q, W.ok a.obj m q → W.sees (w && m) q := fun p k m q o =>
    (gd.closed p w a m q k (dp.old gd hp (Good.obj gd k)) o).elim (fun k => .inl ⟨p, .inr k⟩) fun k => .inr k.1
  unfold World.at_ at b
  split at b <;> rename_i z <;> simp only [conts1, z] at h1
  · split at h1
    · rename_i y _ t rs' ls' q'
      obtain ⟨o, v', e', _, _, c', k⟩ := vs.var _ _ _ q'
      rw [b] at e'; cases e'; rw [e] at c'; cases c'
      refine ⟨k.1, fun m q z' => ⟨⟨den m q z', (k.2 m q z').2.1, ((k.2 m q z').2.2.mono (fun _ _ => id) (fun _ _ => id) fun l lm _ => ?_).down w⟩,
        .inl ⟨m, fun k => by simp at k; exact k.2, y, t, rs', ls', a.obj, v, q', b, e, z'⟩⟩⟩
      exact List.mem_flatMap.2 ⟨r, mem, by simp [z, q', St.loans, lm]⟩
    · simp at h1
  · exact ⟨hp.keep _ _ (gd.old _ _ _ (.inl b)) e, world (Good.obj gd (.inl b)) (clo _ (.inl b))⟩
  · exact ⟨hp.keep _ _ (gd.old _ _ _ (.inr b)) e, world (Good.obj gd (.inr b)) (clo _ (.inr b))⟩
  · exact ⟨hp.keep _ _ (gd.stat _ b.1) e, world (Nat.lt_of_lt_of_le b.1 gd.ngb) fun m q o => .inr ((gd.globs _ m q b.1).1 o)⟩

/-- The value in a place. -/
theorem load_sat (gd : W.Good P) (hp : Heap W G σ) (vs : Vars W G σ E A) {i : PI} {w : Bool} {a : Addr} (ty : Typed G a i.ty) (lv : Live G σ a) (d : W.dens E G i.rs w a) {rs : List Root}
    (np : i.ty.plain = false) (h : conts A i.rs = some rs) : Sat (load a) σ (Here σ fun v => Fits G v i.ty ∧ v.full = true ∧
      ∀ m r, v.has m r → W.near E G σ rs (loansAt A i.rs) (w && m) r ∧ W.or (Held σ E A) (w && m) r) := by
  obtain ⟨v, U, t, e, g, s, go⟩ := lv
  obtain ⟨U', g', s'⟩ := ty
  rw [g] at g'; cases g'; rw [s] at s'; cases s'
  obtain ⟨U', g', f⟩ := hp.fits _ _ e
  rw [g] at g'; cases g'
  rcases go with ⟨x, gx⟩ | ⟨q, lx⟩
  · have fx := f.part s gx
    have key := conts_sat gd hp vs ⟨U, _, g, s, np⟩ d h e
    simp only [Sat, load, e, gx, get_full gx key.1, ite_true]
    exact ⟨rfl, fx, get_full gx key.1, fun m r k => key.2 m r (get_has gx k)⟩
  · have := (nums_ok (lax_ty f s lx).2).2
    rw [np] at this; simp at this

/-- A variable whose type and state are known. -/
theorem var_sat (hp : Heap W G σ) (vs : Vars W G σ E A) {x : Nat} {t : Ty} {s : St} (h : A[x]? = some (t, s)) (n : s ≠ .empty) :
    Sat (var E x) σ (Here σ fun v => Fits G v t ∧ v.full = true ∧ W.stOk E G σ v s ∧ ∀ m r, (∃ rs ls, s = .has rs ls) → v.has m r → Held σ E A m r) := by
  obtain ⟨o, v, e, _, g, c, k⟩ := vs.var x t s h
  have full : v.full = true := by
    cases s with
    | empty => exact absurd rfl n
    | gone => exact k
    | has => exact k.1
  simp only [Sat, var, e, load, c, Val.get, full, ite_true]
  obtain ⟨U, g', f⟩ := hp.fits _ _ c
  rw [g] at g'; cases g'
  exact ⟨rfl, f, full, k, fun m r ⟨rs, ls, q⟩ z => ⟨x, t, rs, ls, o, v, q ▸ h, e, c, z⟩⟩

theorem num_sat (hp : Heap W G σ) (vs : Vars W G σ E A) {x : Nat} {t : Ty} {rs : List Root} {ls : List Loan} (h : A[x]? = some (t, .has rs ls)) (i : t = .bool ∨ ∃ s b, t = .int s b) :
    Sat (num E x) σ (Here σ fun n => Fits G (.num n) t) := by
  refine sat_bind.2 ((var_sat hp vs h (by simp)).mono fun v σ' k => ?_)
  obtain ⟨rfl, f, full, _⟩ := k
  rcases i with rfl | ⟨s, b, rfl⟩ <;> cases v <;> simp [Fits, Val.full] at f full <;> exact ⟨rfl, by simpa [Fits] using f⟩

theorem isInt_sat (hp : Heap W G σ) (vs : Vars W G σ E A) {x : Nat} (h : isInt A x = true) : Sat (num E x) σ (Here σ fun _ => True) := by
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
  | .arr _ t, .elem :: l, w => ∃ i w', w = elem i ++ w' ∧ Way t l w'
  | _, _, _ => False

theorem Way.pre {U : Ty} {l : List Step} {v : List Bool} (h : Way U l v) : Pre U l v := by
  fun_induction Way U l v
  · simp only [Pre]
  · rename_i ih; exact ih h
  · rename_i ih; exact ih h
  · rename_i ih; obtain ⟨i, w', e, h⟩ := h; exact ⟨i, w', e, ih _ h⟩
  · exact h.elim

theorem sub_elem' {n : Nat} {t : Ty} : ∀ {i : Nat} {w : List Bool} {u : Ty} {n : Nat}, (Ty.arr n t).sub (elem i ++ w) = some u → t.sub w = some u := by
  intro i
  induction i with
  | zero => intro w u n h; cases n <;> simp [elem, Ty.sub] at h; exact h
  | succ i ih => intro w u n h; cases n <;> simp [elem, List.replicate_succ, Ty.sub] at h; exact ih (by simpa [elem] using h)

theorem Way.fld {U s t : Ty} {l : List Step} {v : List Bool} (b : Bool) (h : Way U l v) (k : U.sub v = some (.pair s t)) : Way U (l ++ [.fld b]) (v ++ [b]) := by
  fun_induction Way U l v
  · subst h; simp [Ty.sub] at k; subst k; cases b <;> simp [Way]
  · rename_i ih; exact ih h (by simpa [Ty.sub] using k)
  · rename_i ih; exact ih h (by simpa [Ty.sub] using k)
  · rename_i ih; obtain ⟨i, w', rfl, h⟩ := h; exact ⟨i, w' ++ [b], by simp, ih _ h (sub_elem' (n := 0) k)⟩
  · exact h.elim

theorem Way.elem {U t : Ty} {n : Nat} {l : List Step} {v : List Bool} (i : Nat) (h : Way U l v) (k : U.sub v = some (.arr n t)) : Way U (l ++ [.elem]) (v ++ KuCore.elem i) := by
  fun_induction Way U l v
  · subst h; simp [Ty.sub] at k; subst k; exact ⟨i, [], by simp, by simp [Way]⟩
  · rename_i ih; exact ih h (by simpa [Ty.sub] using k)
  · rename_i ih; exact ih h (by simpa [Ty.sub] using k)
  · rename_i ih; obtain ⟨j, w', rfl, h⟩ := h; exact ⟨j, w' ++ KuCore.elem i, by simp, ih _ h (sub_elem' (n := 0) k)⟩
  · exact h.elim

/-- How one came to a place: all the way in an own variable, or from a reference that somebody has, with no enum that matters since. -/
def Back (W : World) (E : Env) (G : Tys) (σ : Mem) (A : Ctx) (i : PI) (a : Addr) : Prop :=
  (∃ x U, i.x = some x ∧ E[x]? = some a.obj ∧ G a.obj = some U ∧ Way U i.way a.way ∧ i.w = true ∧ i.free = false)
    ∨ (i.way.contains .deref = true ∨ i.x = none) ∧ ∃ b, W.or (Held σ E A) i.w b ∧ Part G b a ∧ Cover W E G i.ls i.w b

/-- What holds of a place. -/
def PlaceOk (W : World) (E : Env) (G : Tys) (σ : Mem) (A : Ctx) (i : PI) (a : Addr) : Prop :=
  Typed G a i.ty ∧ W.dens E G i.rs i.w a ∧ Live G σ a ∧ Back W E G σ A i a

theorem Part.step {b a : Addr} {t u : Ty} {w : List Bool} (h : Part G b a) (ty : Typed G a t) (s : t.solid w = true) (k : t.sub w = some u) : Part G b (a.to w) := by
  obtain ⟨v, U, t', u', rfl, g, s', so, e⟩ := h
  obtain ⟨U', g', e'⟩ := ty
  simp only [Addr.to] at g' e'
  rw [g] at g'; cases g'
  simp only [sub_append, s', Option.bind_some, e, Option.some.injEq] at e'; subst e'
  exact ⟨v ++ w, U, t', u, to_to .., g, s', solid_append so e s k, by simp [sub_append, e, k]⟩

theorem Live.step {a : Addr} {t u : Ty} {w : List Bool} (hp : Heap W G σ) (h : Live G σ a) (ty : Typed G a t) (s : t.still w = true) (k : t.sub w = some u) : Live G σ (a.to w) := by
  obtain ⟨v, U, t', e, g, s', go⟩ := h
  obtain ⟨U', g', e'⟩ := ty
  rw [g] at g'; cases g'; rw [s'] at e'; cases e'
  obtain ⟨U', g', f⟩ := hp.fits _ _ e
  rw [g] at g'; cases g'
  exact ⟨v, U, u, e, g, by simp [Addr.to, sub_append, s', k], goes_still f s' go s k⟩

/-- On to a part. -/
theorem PlaceOk.step (gd : W.Good P) (hp : Heap W G σ) {i : PI} {a : Addr} (h : PlaceOk W E G σ A i a) {u : Ty} {w : List Bool} {l : List Step} (s : i.ty.still w = true) (k : i.ty.sub w = some u)
    (way : ∀ U, G a.obj = some U → Way U i.way a.way → Way U (i.way ++ l) (a.way ++ w)) : PlaceOk W E G σ A { i with ty := u, rs := ofPlace u i.rs, way := i.way ++ l } (a.to w) := by
  obtain ⟨ty, d, lv, bk⟩ := h
  refine ⟨ty.to k, dens_ofPlace (ty.to k) (dens_to gd hp ty k (.inr (still_solid s)) d), lv.step hp ty s k, ?_⟩
  rcases bk with ⟨x, U, e1, e2, g, wy, r⟩ | ⟨n, b, sb, pt, cv⟩
  · exact .inl ⟨x, U, e1, e2, g, way U g wy, r⟩
  · exact .inr ⟨n.imp (fun n => by simpa using Or.inl (by simpa using n)) id, b, sb, pt.step ty (still_solid s) k, cv⟩

theorem addr_sat (gd : W.Good P) (hp : Heap W G σ) (vs : Vars W G σ E A) : ∀ (p : Place) (i : PI), place P A p = some i → Sat (addr E p) σ (Here σ (PlaceOk W E G σ A i)) := by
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
    exact ⟨rfl, ty, dens_ofPlace ty ⟨_, List.mem_singleton.2 rfl, e', by simp⟩, ⟨v, t, t, c, g, by simp [Ty.sub], goes_nil v⟩, .inl ⟨x, t, rfl, e', g, by simp [Way], rfl, rfl⟩⟩
  | glob g =>
    intro i h
    simp only [place, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨Q, e, h⟩ := h
    subst h
    have ty : Typed G ⟨g, []⟩ Q.ty := ⟨Q.ty, hp.ext _ _ (gd.glob _ _ e), by simp [Ty.sub]⟩
    have lt : g < W.ng := gd.ng ▸ (List.getElem?_eq_some_iff.1 e).1
    have so : g < W.ng ∧ SolidA W.G₀ ⟨g, []⟩ := ⟨lt, Q.ty, Q.ty, gd.glob _ _ e, by simp [Ty.sub], by simp [Ty.solid]⟩
    exact ⟨rfl, ty, dens_ofPlace ty ⟨_, List.mem_singleton.2 rfl, so, by simp⟩, sees_live gd hp (m := true) (.inr so),
      .inr ⟨.inr rfl, ⟨g, []⟩, .inr (.inr so), .refl ty, .old (Nat.lt_of_lt_of_le lt gd.ngb)⟩⟩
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
            rw [g] at g'; cases g'; exact w.elem _ (q ▸ s')
          · trivial
        · simp at h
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
      refine sat_bind.2 ((load_sat gd hp vs ty lv d (by simp [q, Ty.plain]) c).mono fun v σ' k => ?_)
      obtain ⟨rfl, f, full, h⟩ := k
      rw [q] at f
      cases v <;> simp [Fits, Val.full] at f full
      rename_i k b
      obtain ⟨rfl, U, g, s⟩ := f
      obtain ⟨⟨d', lv', cv⟩, sb⟩ := h _ b ⟨rfl, rfl⟩
      exact ⟨rfl, ⟨U, g, s⟩, dens_ofPlace ⟨U, g, s⟩ d', lv', .inr ⟨.inl (by simp), b, sb, .refl ⟨U, g, s⟩, cv.mono (fun _ _ => id) (fun _ _ => id) fun _ m _ => List.mem_append_right _ m⟩⟩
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
        refine sat_bind.2 ((load_sat gd hp vs ty lv d (by simp [q, Ty.plain]) c).mono fun v σ' k => ?_)
        obtain ⟨rfl, f, full, h⟩ := k
        refine sat_bind.2 ((isInt_sat hp vs (by simpa using ix)).mono fun m σ' k => ?_)
        obtain ⟨rfl, _⟩ := k
        rw [q] at f
        cases v <;> simp [Fits, Val.full] at f full
        · rename_i m' b n
          obtain ⟨rfl, U, g, k, s, l, _⟩ := f
          simp only
          split
          · have sb := sub_elem t m.toNat k (by omega)
            have st := still_elem t m.toNat k (by omega)
            have ty : Typed G b (.arr k t) := ⟨U, g, s⟩
            obtain ⟨⟨d', lv', cv⟩, see⟩ := h _ b ⟨rfl, rfl⟩
            exact ⟨rfl, ty.to sb, dens_ofPlace (ty.to sb) (dens_to gd hp ty sb (.inr (still_solid st)) d'), lv'.step hp ty st sb,
              .inr ⟨.inl (by simp), b, see, (Part.refl ty).step ty (still_solid st) sb, cv.mono (fun _ _ => id) (fun _ _ => id) fun _ m _ => List.mem_append_right _ m⟩⟩
          · trivial
        · trivial
      · simp at h

end KuCore
