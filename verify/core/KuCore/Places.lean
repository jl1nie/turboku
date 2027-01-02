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
    refine ⟨_, List.mem_singleton.2 rfl, (gd.globs _ m q b).1 (kw (Nat.lt_of_lt_of_le b gd.ngb)), fun z => .inr ⟨rfl, ?_⟩⟩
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
  · exact .inl (gd.stat _ b)

/-- What the references in a place with references lead to. -/
theorem conts_sat (gd : W.Good P) (hp : Heap W G σ) (vs : Vars W G σ E A) {rs cs : List Root} {w : Bool} {a : Addr} (dp : DeepA G a) (d : W.dens E G rs w a)
    (h : conts A rs = some cs) {v : Val} (e : σ.cell a.obj = some v) : v.full = true ∧ ∀ m r, v.has m r → W.dens E G cs (w && m) r := by
  refine ⟨?_, fun m r k => conts_ok gd hp dp d h (fun o => hp.ok _ _ _ _ o e k) fun x t rs ls ex ax => ?_⟩
  · obtain ⟨r, mem, b, fl⟩ := d
    have rd : (r.deep || r.at_ == .stat) = true := by
      cases q : r.deep
      · rcases fl q with f | ⟨f, _⟩
        · exact absurd f dp.not_flat
        · simp [f]
      · rfl
    obtain ⟨c, h1, _⟩ := conts_mem rd rs cs mem h
    unfold World.at_ at b
    split at b <;> rename_i z <;> simp only [conts1, z] at h1
    · split at h1
      · rename_i q'
        obtain ⟨o, v', e', _, _, c', k⟩ := vs.var _ _ _ q'
        rw [b] at e'; cases e'; rw [e] at c'; cases c'; exact k.1
      · simp at h1
    · exact hp.keep _ _ (gd.old _ _ _ (.inl b)) e
    · exact hp.keep _ _ (gd.old _ _ _ (.inr b)) e
    · exact hp.keep _ _ (gd.stat _ b) e
  · obtain ⟨o, v', e', _, _, c', k'⟩ := vs.var _ _ _ ax
    rw [ex] at e'; cases e'; rw [e] at c'; cases c'; exact k'.2 m r k

/-- The value in a place. -/
theorem load_sat (gd : W.Good P) (hp : Heap W G σ) (vs : Vars W G σ E A) {i : PI} {w : Bool} {a : Addr} (ty : Typed G a i.ty) (d : W.dens E G i.rs w a) {rs : List Root}
    (np : i.ty.plain = false) (h : conts A i.rs = some rs) : Sat (load a) σ (Here σ fun v => Fits G v i.ty ∧ v.full = true ∧ ∀ m r, v.has m r → W.dens E G rs (w && m) r) := by
  obtain ⟨v, e⟩ := dens_live gd hp vs d
  obtain ⟨U, g, f⟩ := hp.fits _ _ e
  obtain ⟨U', g', s⟩ := ty
  rw [g] at g'; cases g'
  obtain ⟨x, gx, fx⟩ := f.get s
  have key := conts_sat gd hp vs ⟨U, _, g, s, np⟩ d h e
  simp only [Sat, load, e, gx, get_full gx key.1, ite_true]
  exact ⟨rfl, fx, get_full gx key.1, fun m r k => key.2 m r (get_has gx k)⟩

/-- A variable whose type and state are known. -/
theorem var_sat (hp : Heap W G σ) (vs : Vars W G σ E A) {x : Nat} {t : Ty} {s : St} (h : A[x]? = some (t, s)) (n : s ≠ .empty) :
    Sat (var E x) σ (Here σ fun v => Fits G v t ∧ v.full = true ∧ W.stOk E G v s) := by
  obtain ⟨o, v, e, _, g, c, k⟩ := vs.var x t s h
  have full : v.full = true := by
    cases s with
    | empty => exact absurd rfl n
    | gone => exact k
    | has => exact k.1
  simp only [Sat, var, e, load, c, Val.get, full, ite_true]
  obtain ⟨U, g', f⟩ := hp.fits _ _ c
  rw [g] at g'; cases g'
  exact ⟨rfl, f, full, k⟩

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

theorem addr_sat (gd : W.Good P) (hp : Heap W G σ) (vs : Vars W G σ E A) : ∀ (p : Place) (i : PI), place P A p = some i →
    Sat (addr E p) σ (Here σ fun a => Typed G a i.ty ∧ W.dens E G i.rs i.w a) := by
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
    exact ⟨rfl, ty, dens_ofPlace ty ⟨_, List.mem_singleton.2 rfl, e', by simp⟩⟩
  | glob g =>
    intro i h
    simp only [place, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨Q, e, h⟩ := h
    subst h
    have ty : Typed G ⟨g, []⟩ Q.ty := ⟨Q.ty, hp.ext _ _ (gd.glob _ _ e), by simp [Ty.sub]⟩
    have : g < W.ng := gd.ng ▸ (List.getElem?_eq_some_iff.1 e).1
    exact ⟨rfl, ty, dens_ofPlace ty ⟨_, List.mem_singleton.2 rfl, this, by simp⟩⟩
  | fld p b ih =>
    intro i h
    simp only [place, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨j, e, h⟩ := h
    split at h
    · rename_i s t q
      simp only [Option.some.injEq] at h; subst h
      refine sat_bind.2 ((ih j e).mono fun a σ' k => ?_)
      obtain ⟨rfl, ty, d⟩ := k
      have sb : j.ty.sub [b] = some (if b then t else s) := by rw [q]; cases b <;> simp [Ty.sub]
      exact ⟨rfl, ty.to sb, dens_ofPlace (ty.to sb) (dens_to gd hp ty sb d)⟩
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
          obtain ⟨rfl, ty, d⟩ := k
          refine sat_bind.2 ((isInt_sat hp vs (by simpa using ix)).mono fun m σ' k => ?_)
          obtain ⟨rfl, _⟩ := k
          split
          · rename_i r
            have sb := sub_elem t m.toNat k (by omega)
            rw [← q] at sb
            exact ⟨rfl, ty.to sb, dens_ofPlace (ty.to sb) (dens_to gd hp ty sb d)⟩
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
      obtain ⟨rfl, ty, d⟩ := k
      refine sat_bind.2 ((load_sat gd hp vs ty d (by simp [q, Ty.plain]) c).mono fun v σ' k => ?_)
      obtain ⟨rfl, f, full, h⟩ := k
      rw [q] at f
      cases v <;> simp [Fits, Val.full] at f full
      rename_i k b
      obtain ⟨rfl, U, g, s⟩ := f
      exact ⟨rfl, ⟨U, g, s⟩, dens_ofPlace ⟨U, g, s⟩ (h _ b ⟨rfl, rfl⟩)⟩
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
        obtain ⟨rfl, ty, d⟩ := k
        refine sat_bind.2 ((load_sat gd hp vs ty d (by simp [q, Ty.plain]) c).mono fun v σ' k => ?_)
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
            have ty : Typed G b (.arr k t) := ⟨U, g, s⟩
            exact ⟨rfl, ty.to sb, dens_ofPlace (ty.to sb) (dens_to gd hp ty sb (h _ b ⟨rfl, rfl⟩))⟩
          · trivial
        · trivial
      · simp at h

end KuCore
