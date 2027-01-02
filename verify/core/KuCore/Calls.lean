import KuCore.Writes
/-! # Calls: the world that a caller gives

What the caller knows of its arguments becomes the world of the function that is called. That it is a good one follows from what
`callOf` asks, and from nothing about the function but its type. -/
namespace KuCore
set_option linter.unusedSectionVars false
variable [Sigs]
variable {W : World} {E : Env} {G : Tys} {P : Prog} {σ : Mem} {A : Ctx}

/-- What a function is given. -/
structure Entry (P : Prog) (W : World) (G : Tys) (σ : Mem) (F : Fn) (vs : List Val) : Prop where
  here : W.base = σ.next ∧ W.S = F.stores
  heap : Heap P W G σ
  len : vs.length = F.params.length
  args : ∀ (i : Nat) (v : Val) (t : Ty), vs[i]? = some v → F.params[i]? = some t → Fits G v t ∧ v.full = true ∧ ∀ m r, v.has m r → W.D i m r

/-- What it gives back. -/
def Left (P : Prog) (W : World) (G : Tys) (F : Fn) : Val → Mem → Prop := fun v σ' =>
  ∃ G', Ext G G' ∧ Heap P W G' σ' ∧ Fits G' v F.ret ∧ v.full = true ∧ ∀ m r, v.has m r → (∃ p, p ∈ F.src ∧ (W.D p m r ∨ W.B p m r)) ∨ (r.obj < W.ng ∧ SolidA W.G₀ r)

def CallOk (P : Prog) (call : Nat → List Val → M Val) : Prop :=
  ∀ (f : Nat) (F : Fn) (W : World) (G : Tys) (σ : Mem) (vs : List Val), P.fns[f]? = some F → W.Good P → Entry P W G σ F vs → Sat (call f vs) σ (Left P W G F)

/-- The types as the world knows them: a place for a node has its type also before it is made. -/
def World.view (W : World) (G : Tys) : Tys := fun o => if o < W.ng then W.G₀ o else G o

theorem view_stat {o : Nat} (l : o < W.ng) : W.view G o = W.G₀ o := by simp [World.view, l]
theorem view_new {o : Nat} (l : W.ng ≤ o) : W.view G o = G o := by simp [World.view, Nat.not_lt.2 l]

theorem view_ext (gd : W.Good P) (hp : Old W G) : Ext G (W.view G) := fun o U g => by
  by_cases l : o < W.ng
  · rw [view_stat l]; exact hp.old _ _ (Nat.lt_of_lt_of_le l gd.ngb) g
  · rw [view_new (by omega)]; exact g

theorem view_old (hp : Old W G) : Old W (W.view G) := ⟨fun o U l g => by
  by_cases k : o < W.ng
  · rw [view_stat k] at g; exact g
  · rw [view_new (by omega)] at g; exact hp.old _ _ l g⟩

theorem ext_view (hp : Heap P W G σ) : Ext W.G₀ (W.view G) := fun o U g => by
  by_cases l : o < W.ng
  · rw [view_stat l]; exact g
  · rw [view_new (by omega)]; exact hp.ext _ _ g (by omega)

theorem view_mono {G' : Tys} (x : Ext G G') : Ext (W.view G) (W.view G') := fun o U g => by
  by_cases l : o < W.ng
  · rw [view_stat l] at *; exact g
  · rw [view_new (by omega)] at *; exact x _ _ g

/-- One can look there, if it was made. -/
def Lives (G : Tys) (σ : Mem) (r : Addr) : Prop := ∀ U, G r.obj = some U → Live G σ r

/-- What was there before the call leads to something, made or not. -/
theorem sees_typed (gd : W.Good P) (hp : Heap P W G σ) {m : Bool} {a : Addr} (h : W.sees m a) : ∃ t, Typed (W.view G) a t := by
  by_cases l : a.obj < W.ng
  · have : SolidA W.G₀ a := h.elim (fun ⟨_, h⟩ => gd.solidK _ (gd.known _ _ _ h) l) (·.2)
    obtain ⟨U, t, g, s, _⟩ := this
    exact ⟨t, U, ext_view hp _ _ g, s⟩
  · obtain ⟨U, g⟩ := hp.typed a.obj (Nat.lt_of_lt_of_le (h.old gd) hp.base) (by omega)
    obtain ⟨_, U, t, _, g, s, _⟩ := sees_live gd hp h g
    exact ⟨t, U, view_ext gd hp _ _ g, s⟩

/-- All that the caller can get at when it calls: what its variables and the arguments have, what was there before, and the parts of that. -/
structure Ring (W : World) (E : Env) (G : Tys) (σ : Mem) (A : Ctx) (R : Bool → Addr → Prop) : Prop where
  down : ∀ w m a, R m a → R (w && m) a
  part : ∀ m a c, R m a → Part (W.view G) a c → R m c
  calm : Calm (W.view G) R
  typed : ∀ m a, R m a → ∃ t, Typed (W.view G) a t
  there : ∀ m a U, R m a → G a.obj = some U → ∃ v, σ.cell a.obj = some v ∧ (v.full = true → v.goes a.way)
  sees : ∀ m a, W.sees m a → R m a
  held : ∀ m a, Held σ E A m a → R m a
  solid : ∀ m a, R m a → a.obj < W.ng → SolidA W.G₀ a
  apart : ∀ b r, R true b → W.K r → ¬ Hurts (W.view G) b r

def World.ring (W : World) (G : Tys) (S : Bool → Addr → Prop) (m : Bool) (a : Addr) : Prop := ∃ b, W.or S m b ∧ Part (W.view G) b a

theorem ring_ok (gd : W.Good P) (hp : Heap P W G σ) (vs : Vars W G σ E A) {S : Bool → Addr → Prop} (cal : Calm G S) (held : ∀ m a, Held σ E A m a → S m a)
    (near : ∀ m a, S m a → Live G σ a ∧ ∃ rs, W.dens E G rs m a) : Ring W E G σ A (W.ring G S) := by
  have vo := view_old (W := W) hp.toOld
  have cls : ∀ m r, S m r → W.base ≤ r.obj ∨ W.sees m r := fun m r h => (near m r h).2.elim fun _ d => dens_sees gd vs d
  have cal : Calm (W.view G) S := fun b m r hb hr hu => by
    obtain ⟨_, U, t, _, g, s, _⟩ := (near _ _ hb).1
    exact cal b m r hb hr (hu.back (view_ext gd hp) ⟨U, g, s⟩)
  have cal' := calm_or gd vo cal cls
  have lv : ∀ m b U, W.or S m b → G b.obj = some U → Live G σ b := fun m b U h g => h.elim (fun ⟨_, _, h⟩ => (near _ _ h).1) fun h => sees_live gd hp h g
  constructor
  · rintro w m a ⟨b, h, p⟩; exact ⟨b, h.down gd w, p⟩
  · rintro m a c ⟨b, h, p⟩ ⟨w, U, t, u, rfl, g, s, so, e⟩; exact ⟨b, h, p.step ⟨U, g, s⟩ so e⟩
  · rintro a m r ⟨b, h, p⟩ ⟨c, k, q⟩ hu
    exact cal' _ _ _ h k (q.hurt (p.hurts hu))
  · rintro m a ⟨b, h, ⟨w, U, t, u, rfl, g, s, so, e⟩⟩
    exact ⟨u, U, g, by simp [Addr.to, sub_append, s, e]⟩
  · rintro m a U ⟨b, h, ⟨w, U2, t, u, rfl, g, s, so, e⟩⟩ g1
    simp only [Addr.to] at g1
    obtain ⟨v, U', t', c, g', s', go⟩ := lv _ _ _ h g1
    rw [view_ext gd hp _ _ g'] at g; cases g; rw [s] at s'; cases s'
    obtain ⟨U', g2, f⟩ := hp.fits _ _ c
    rw [g'] at g2; cases g2
    exact ⟨v, c, fun l => goes_part f l s go so e⟩
  · intro m a h
    obtain ⟨t, ty⟩ := sees_typed gd hp h
    exact ⟨a, .inr h, .refl ty⟩
  · intro m a h
    obtain ⟨_, U, t, _, g, s, _⟩ := (near _ _ (held _ _ h)).1
    exact ⟨a, .inl ⟨m, id, held _ _ h⟩, .refl ⟨U, view_ext gd hp _ _ g, s⟩⟩
  · rintro m a ⟨b, h, p⟩ lt
    have lb : b.obj < W.ng := p.obj ▸ lt
    have se : W.sees m b ∨ ∃ m', W.sees m' b := by
      rcases h with ⟨m', _, h⟩ | h
      · rcases cls _ _ h with l | l
        · have := gd.ngb; omega
        · exact .inr ⟨m', l⟩
      · exact .inl h
    have so : SolidA W.G₀ b := by
      have : ∀ m, W.sees m b → SolidA W.G₀ b := fun m h => h.elim (fun ⟨p, h⟩ => gd.solidK _ (gd.known _ _ _ h) lb) (·.2)
      exact se.elim (this _) fun ⟨_, h⟩ => this _ h
    exact so.to (p.old gd vo (Nat.lt_of_lt_of_le lb gd.ngb))
  · rintro a r ⟨b, h, p⟩ k hu
    have hu := p.hurts hu
    rcases h with ⟨m', e, h⟩ | h
    · rcases cls _ _ h with l | l
      · have := gd.oldK r k; rw [hu.obj] at this; omega
      · exact sees_hurtK gd vo (e rfl ▸ l) k hu
    · exact sees_hurtK gd vo h k hu

/-- Where an argument leads, and what lies behind that. -/
def World.inD (W : World) (E : Env) (G : Tys) (R : Bool → Addr → Prop) (x : Arg) (m : Bool) (a : Addr) : Prop :=
  W.dens E G x.D m a ∧ (x.ty.deep = false → FlatA G a) ∧ R m a ∧ Cover W E G x.ls m a ∧ (x.ty.stores = false → m = true → FlatA G a)
def World.inB (W : World) (E : Env) (G : Tys) (R : Bool → Addr → Prop) (x : Arg) (m : Bool) (a : Addr) : Prop :=
  W.dens E G x.B m a ∧ x.ty.deep = true ∧ R m a ∧ Cover W E G x.ks m a ∧ (x.ty.stores = false → m = false)

/-- The world of a call with these arguments; `A` is what is known when it is over. -/
def World.inner (W : World) (E : Env) (G : Tys) (σ : Mem) (args : List Arg) (A : Ctx) (F : Fn) (R : Bool → Addr → Prop) : World where
  ng := W.ng
  base := σ.next
  G₀ := W.view G
  D p m a := ∃ x, args[p]? = some x ∧ W.inD E (W.view G) R x m a
  B p m a := ∃ x, args[p]? = some x ∧ W.inB E (W.view G) R x m a
  ok o m r := (o < W.base → W.ok o m r) ∧ ∀ (x : Nat) (t : Ty) (rs : List Root) (ls : List Loan), E[x]? = some o → A[x]? = some (t, .has rs ls) →
    W.dens E (W.view G) rs m r ∧ R m r ∧ Lives G σ r ∧ Cover W E (W.view G) ls m r
  keep o := W.keep o ∨ ∃ (x : Nat) (t : Ty) (s : St), E[x]? = some o ∧ A[x]? = some (t, s) ∧ s ≠ .empty
  bare o := W.bare o ∨ ∃ (x : Nat) (t : Ty), E[x]? = some o ∧ A[x]? = some (t, .empty) ∧ t.owns = true
  live o := W.live o ∨ ∃ x : Nat, E[x]? = some o
  S := F.stores
  K r := W.K r ∨ ∃ m, R m r ∧ Lives G σ r

theorem after_le (args : List Arg) : ∀ A : Ctx, LeCtx A (after args A) := by
  induction args with
  | nil => exact LeCtx.refl
  | cons x xs ih =>
    intro A
    simp only [after, List.foldl_cons]
    refine LeCtx.trans ?_ (ih _)
    split
    · exact addTo_le ..
    · exact LeCtx.refl _

/-- After the call, a variable that it could write to may have all that it could put there. -/
theorem after_mem (args : List Arg) : ∀ (A : Ctx) (x : Arg), x ∈ args → x.puts = true → ∀ (y : Nat) (t : Ty) (rs : List Root) (ls : List Loan),
    ⟨.loc y, true, true⟩ ∈ x.D ++ x.B → (after args A)[y]? = some (t, .has rs ls) → (∀ r, r ∈ x.B → r ∈ rs) ∧ ∀ l, l ∈ x.ks → l.way.contains .deref = false → l ∈ ls := by
  induction args with
  | nil => intro A x m; simp at m
  | cons z zs ih =>
    intro A x m st y t rs ls lm h
    rcases List.mem_cons.1 m with rfl | m
    · simp only [after, List.foldl_cons, st, ite_true] at h
      obtain ⟨s', h', l, _⟩ := (after_le zs _).2 _ _ _ h
      cases s' with
      | has qs ks =>
        obtain ⟨_, _, q⟩ := getElem?_addTo h'
        rcases q with ⟨_, _, qs', ks', _, e, _, q, _, q'⟩ | ⟨e, q⟩
        · cases e; exact ⟨fun r rm => l.1 r (q lm r rm), fun r rm n => l.2 r (q' lm r rm) n⟩
        · exact absurd e.symm (q _ _)
      | _ => exact l.elim
    · simp only [after, List.foldl_cons] at h
      exact ih _ x m st y t rs ls lm h

/-- `more`: of each closure the variables by themselves. -/
structure Checked (W : World) (A : Ctx) (F : Fn) (args more : List Arg) : Prop where
  tys : args.map (·.ty) = F.params
  single : ∀ x, x ∈ args → x.ty.isFn = true → x.ty.stores = true → ∀ r, r ∈ x.D → r.deep = true → r.w = true → (∃ y, r.at_ = .loc y ∨ r.at_ = .past y) → ∃ x', x' ∈ more ∧ x'.D = [r] ∧ x'.puts = true
  closed : ∀ x, x ∈ args ++ more → closed A x = true
  keeps : ∀ x, x ∈ args ++ more → x.puts = true → ∀ r, r ∈ x.D ++ x.B → canKeep W.S x.B r = true
  adds : ∀ x, x ∈ args ++ more → x.puts = true → ∀ (y : Nat) (t : Ty) (rs : List Root) (ls : List Loan), ⟨.loc y, true, true⟩ ∈ x.D ++ x.B → A[y]? = some (t, .has rs ls) →
    (∀ r, r ∈ x.B → r ∈ rs) ∧ ∀ l, l ∈ x.ks → l.way.contains .deref = false → l ∈ ls

theorem stores_deep : ∀ {t : Ty}, t.stores = true → t.deep = true := by
  intro t
  induction t with
  | pair a b iha ihb => simp only [Ty.stores, Ty.deep, Bool.or_eq_true]; exact Or.imp iha ihb
  | arr n t ih => exact ih
  | list n t ih => exact ih
  | alt a b iha ihb => simp only [Ty.stores, Ty.deep, Bool.or_eq_true]; exact Or.imp iha ihb
  | ref m t => simp [Ty.stores, Ty.deep]
  | slice m t => simp [Ty.stores, Ty.deep]
  | slot n j t ih => exact ih
  | own n t ih => exact ih
  | _ => simp [Ty.stores, Ty.deep]

theorem Checked.ty {F : Fn} {args more : List Arg} (c : Checked W A F args more) {p : Nat} {x : Arg} (h : args[p]? = some x) : F.params[p]? = some x.ty := by
  rw [← c.tys]; simp [h]

/-- Which object that is, where the references can be known. -/
theorem conts_who (gd : W.Good P) {rs cs : List Root} {w : Bool} {a : Addr} (dp : DeepA G a) (d : W.dens E G rs w a) (h : conts A rs = some cs) :
    (∃ (y : Nat) (t : Ty) (qs : List Root) (ls : List Loan), E[y]? = some a.obj ∧ A[y]? = some (t, .has qs ls) ∧ ∀ l, l ∈ ls → l ∈ loansAt A rs)
      ∨ a.obj < W.base ∧ ((∃ p, W.D p w a ∨ W.B p w a) ∨ a.obj < W.ng) := by
  obtain ⟨r, mem, b, fl⟩ := d
  have rd : (r.deep || r.at_ == .stat) = true := by
    cases q : r.deep
    · rcases fl.1 q with f | ⟨f, _⟩
      · exact absurd f dp.not_flat
      · simp [f]
    · rfl
  obtain ⟨c, h1, _⟩ := conts_mem rd rs cs mem h
  unfold World.at_ at b
  split at b <;> rename_i z <;> simp only [conts1, z] at h1
  · split at h1
    · rename_i y _ t rs' ls' q'
      exact .inl ⟨y, t, rs', ls', b, q', fun l lm => List.mem_flatMap.2 ⟨r, mem, by simp [z, q', St.loans, lm]⟩⟩
    · simp at h1
  · exact .inr ⟨Good.obj gd (.inl b), .inl ⟨_, .inl b⟩⟩
  · exact .inr ⟨Good.obj gd (.inr b), .inl ⟨_, .inr b⟩⟩
  · exact .inr ⟨Nat.lt_of_lt_of_le b.1 gd.ngb, .inr b.1⟩

theorem SolidA.old (gd : W.Good P) (hp : Old W G) {a : Addr} (l : a.obj < W.base) (h : SolidA G a) : SolidA W.G₀ a := by
  obtain ⟨U, t, g, s⟩ := h; exact ⟨U, t, old_ty gd hp l g, s⟩

theorem Stays.to {n : Nat} {m : Bool} {a c : Addr} (h : Stays n G m a) (p : Part G a c) : Stays n G m c := by
  refine ⟨⟨p.obj ▸ h.1.1, h.1.2.to p⟩, h.2.imp id fun f => ?_⟩
  obtain ⟨w, U, t, u, rfl, g, s, _, e⟩ := p
  exact f.to ⟨U, g, s⟩ e

/-- What was there before the call is as free as it was. -/
theorem free_old (gd : W.Good P) (hp : Old W G) {ok : Nat → Bool → Addr → Prop} {V : World} (same : ∀ o m r, o < W.base → (ok o m r ↔ W.ok o m r)) {p : Nat} {c : Addr} (d : W.D p true c)
    (eG : V.G₀ = G := by rfl) (eo : V.ok = ok := by rfl) (en : V.ng = W.ng := by rfl) : V.Free c := by
  have lc := Good.obj (a := c) gd (.inl d)
  have old : ∀ {m r}, Behind G ok true c m r → Behind W.G₀ W.ok true c m r ∧ (W.B p m r ∨ Stays W.ng W.G₀ m r) := fun h => by
    have lt : ∀ {m r}, W.B p m r ∨ Stays W.ng W.G₀ m r → r.obj < W.base := fun h => h.elim (fun h => Good.obj gd (.inr h)) fun h => Nat.lt_of_lt_of_le h.1.1 gd.ngb
    refine h.within (Y := fun m r => Behind W.G₀ W.ok true c m r ∧ (W.B p m r ∨ Stays W.ng W.G₀ m r)) (fun m r k dp => ?_) (fun k a m r y dp o => ?_) (fun m r z y q => ?_) fun r y => ⟨.down y.1, y.2.imp (gd.downB _ _ _) fun h => ⟨h.1, .inl rfl⟩⟩
    · have k := (same _ _ _ lc).1 k
      have dp := dp.old gd hp lc
      exact ⟨.here dp k, gd.closed p true c m r (.inl d) dp k⟩
    · have l := lt y.2
      have o := (same _ _ _ l).1 o
      have dp := dp.old gd hp l
      refine ⟨.more y.1 dp o, ?_⟩
      rcases y.2 with y | y
      · exact gd.closed p k a m r (.inr y) dp o
      · exact .inr ⟨(gd.globs _ _ _ y.1.1).1 o, .inl (by rcases y.2 with f | f; · simp [f]
                                                         · exact absurd f dp.not_flat)⟩
    · have q := q.old gd hp (lt y.2)
      exact ⟨.part y.1 q, y.2.imp (fun h => gd.extB _ _ _ _ h q) (·.to q)⟩
  intro a m r ha dp h
  rw [eG, eo, en] at *
  have la : a.obj < W.base ∧ (a = c ∨ Behind W.G₀ W.ok true c true a) := by
    rcases ha with rfl | ha
    · exact ⟨lc, .inl rfl⟩
    · have := old ha
      exact ⟨this.2.elim (fun h => Good.obj gd (.inr h)) fun h => Nat.lt_of_lt_of_le h.1.1 gd.ngb, .inr this.1⟩
  refine (same _ _ _ la.1).2 (gd.free p c d a m r la.2 (dp.old gd hp la.1) (h.imp (fun h => (old h).1) fun h => ?_))
  have lb := Nat.lt_of_lt_of_le h.1.1 gd.ngb
  exact ⟨⟨h.1.1, SolidA.old gd hp lb h.1.2⟩, h.2.imp id (·.old gd hp lb)⟩

theorem inner_good (gd : W.Good P) (hp : Heap P W G σ) (vs : Vars W G σ E A) {F : Fn} {args more : List Arg} (c : Checked W A F args more) {R : Bool → Addr → Prop} (ri : Ring W E G σ A R) :
    (W.inner E G σ args A F R).Good P := by
  have vo := view_old (W := W) hp.toOld
  have ve := view_ext gd hp.toOld
  have inv : ∀ {p m a}, (W.inner E G σ args A F R).D p m a ∨ (W.inner E G σ args A F R).B p m a →
      ∃ x, x ∈ args ∧ args[p]? = some x ∧ W.dens E (W.view G) (x.D ++ x.B) m a ∧ (DeepA (W.view G) a → x.ty.deep = true) ∧ R m a := by
    intro p m a h
    rcases h with ⟨x, e, d, f, r, _⟩ | ⟨x, e, d, f, r, _⟩
    · refine ⟨x, List.mem_of_getElem? e, e, dens_append.2 (.inl d), fun dp => ?_, r⟩
      cases q : x.ty.deep
      · exact absurd (f q) dp.not_flat
      · rfl
    · exact ⟨x, List.mem_of_getElem? e, e, dens_append.2 (.inr d), fun _ => f, r⟩
  have invC : ∀ {p w a}, (W.inner E G σ args A F R).D p w a ∨ (W.inner E G σ args A F R).B p w a → DeepA (W.view G) a → ∀ x, args[p]? = some x → x.ty.stores = false → w = false := by
    intro p w a h dp x e st
    rcases h with ⟨x', e', _, _, _, _, f⟩ | ⟨x', e', _, _, _, _, f⟩ <;> (rw [e] at e'; cases e')
    · cases w
      · rfl
      · exact absurd (f st rfl) dp.not_flat
    · exact f st
  have new : ∀ {x o : Nat}, E[x]? = some o → W.base ≤ o ∧ o < σ.next := by
    intro x o e
    have l : x < A.length := by have := (List.getElem?_eq_some_iff.1 e).1; have := vs.len; omega
    obtain ⟨o', v, e', b, _, c', _⟩ := vs.var x A[x].1 A[x].2 (by simp [l])
    rw [e] at e'; cases e'
    refine ⟨b, Nat.lt_of_not_le fun h => ?_⟩
    rw [(hp.none o h).2] at c'; simp at c'
  have full : ∀ {rs : List Root} {m : Bool} {a : Addr}, R m a → filled A rs = true → W.dens E (W.view G) rs m a → Lives G σ a := by
    intro rs m a r fl d U g
    obtain ⟨v, e, go⟩ := ri.there m a U r g
    obtain ⟨t, U', g', s⟩ := ri.typed m a r
    rw [ve _ _ g] at g'; cases g'
    refine ⟨v, U, t, e, g, s, go ?_⟩
    rcases filled_keep gd fl (dens_lies d) with k | k | ⟨y, t, s, ey, ay, n⟩
    · exact hp.keep _ _ k e
    · exact hp.whole (.inr k) e
    · obtain ⟨o, v', e', _, _, c, k⟩ := vs.var y t s ay
      rw [ey] at e'; cases e'; rw [e] at c; cases c
      cases s with
      | empty => exact absurd rfl n
      | gone => exact k
      | has => exact k.1
  have part : ∀ {rs : List Root} {m : Bool} {a c : Addr}, W.dens E (W.view G) rs m a → Part (W.view G) a c → W.dens E (W.view G) rs m c := by
    rintro rs m a _ d ⟨w, U, t, u, rfl, g, s, so, e⟩
    exact dens_to gd vo ⟨U, g, s⟩ e (.inr so) d
  have cl : ∀ {x : Arg} {w : Bool} {a : Addr} {m : Bool} {r : Addr}, x ∈ args ++ more → W.dens E (W.view G) (x.D ++ x.B) w a → x.ty.deep = true → (x.ty.stores = false → w = false) → DeepA (W.view G) a →
      (W.inner E G σ args A F R).ok a.obj m r → W.inB E (W.view G) R x (w && m) r ∨ Stays W.ng (W.view G) (w && m) r := by
    intro x w a m r mem d dx cw dp ok
    have cw : x.ty.stores = false → (w && m) = false := fun h => by simp [cw h]
    have cl := c.closed x mem
    simp only [KuCore.closed, dx, Bool.not_true, Bool.false_or, Bool.and_eq_true] at cl
    obtain ⟨_, ⟨_, cls⟩, cl⟩ := cl
    have who : a.obj < W.base → ((∃ p, W.D p w a ∨ W.B p w a) ∨ a.obj < W.ng) → W.sees (w && m) r := fun lt k => by
      rcases k with ⟨p, k⟩ | k
      · rcases gd.closed p w a m r k (dp.old gd vo lt) (ok.1 lt) with k | k
        · exact .inl ⟨p, .inr k⟩
        · exact .inr k.1
      · exact .inr ((gd.globs _ m r k).1 (ok.1 lt))
    split at cl
    · rename_i cs hc
      have den : (∃ U, W.view G r.obj = some U) → W.dens E (W.view G) x.B (w && m) r := fun tq =>
        dens_within cl (conts_ok gd vo dp (dens_lies d) hc tq ok.1 fun x t rs ls e a => (ok.2 x t rs ls e a).1)
      refine .inl ⟨?_, dx, ?_⟩
      · rcases conts_who gd dp d hc with ⟨y, t, qs, ls, ey, ay, _⟩ | ⟨lt, k⟩
        · obtain ⟨_, r1, _⟩ := ok.2 y t qs ls ey ay
          exact den ((ri.typed _ _ r1).elim fun _ h => h.elim fun U h => ⟨U, h.1⟩)
        · have se : W.sees (w && m) r := who lt k
          exact den ((sees_typed gd hp se).elim fun _ h => h.elim fun U h => ⟨U, h.1⟩)
      rcases conts_who gd dp d hc with ⟨y, t, qs, ls, ey, ay, sub⟩ | ⟨lt, k⟩
      · obtain ⟨_, r1, _, r2⟩ := ok.2 y t qs ls ey ay
        exact ⟨ri.down w _ _ r1, (r2.mono (fun _ _ => id) (fun _ _ => id) fun l lm _ => by simpa using List.all_eq_true.1 cls l (sub l lm)).down w, cw⟩
      · have se : W.sees (w && m) r := who lt k
        exact ⟨ri.sees _ _ se, .old (se.old gd), cw⟩
    · simp at cl
  have st : ∀ {x : Arg} {a : Addr} {m : Bool} {r : Addr}, x ∈ args ++ more → x.puts = true → W.dens E (W.view G) (x.D ++ x.B) true a → DeepA (W.view G) a →
      W.inB E (W.view G) R x m r ∨ Stays W.ng (W.view G) m r → (W.inner E G σ args A F R).ok a.obj m r := by
    intro x a m r mem pu d dp k
    have dx := stores_deep (by simp only [Arg.puts, Bool.and_eq_true] at pu; exact pu.1)
    have cl := c.closed x mem
    simp only [KuCore.closed, dx, Bool.not_true, Bool.false_or, Bool.and_eq_true] at cl
    have dr : W.dens E (W.view G) x.B m r ∧ R m r ∧ Lives G σ r ∧ Cover W E (W.view G) x.ks m r := by
      rcases k with ⟨d', _, k⟩ | ⟨⟨lt, so⟩, f⟩
      · exact ⟨d', k.1, full k.1 cl.1 (dens_append.2 (.inr d')), k.2.1⟩
      · have lb := Nat.lt_of_lt_of_le lt gd.ngb
        have so := SolidA.old gd vo lb so
        exact ⟨⟨⟨.stat, false, false⟩, by simpa using cl.2.1.1, ⟨lt, so⟩, fun _ => f.elim (fun f => .inr ⟨rfl, f⟩) .inl, fun _ e => f.resolve_left (by simp [e])⟩, ri.sees _ _ (.inr ⟨lt, so⟩), fun _ g => sees_live gd hp (m := m) (.inr ⟨lt, so⟩) g, .old lb⟩
    obtain ⟨q, qm, at_⟩ := d
    have qd := deep_of at_.2 dp.not_flat
    have qw := wide_of at_.2 dp.not_flat
    replace at_ := at_.1
    refine ⟨fun o => canKeep_ok gd vo rfl qd qw (c.keeps x mem pu q qm) at_ ?_ o dp dr.1, fun y t rs ls ey ay => ?_⟩
    · intro y z
      rw [z] at at_
      have := (new at_).1; omega
    · have := (new ey).1
      have mem' : ⟨.loc y, true, true⟩ ∈ x.D ++ x.B := by
        obtain ⟨z, zd, zw⟩ := q
        simp only at qd qw; subst qd; subst qw
        cases z with
        | loc y' => have := vs.inj _ _ _ at_ ey; subst this; exact qm
        | par p => have := Good.obj (a := a) gd (.inl at_); omega
        | past p => have := Good.obj (a := a) gd (.inr at_); omega
        | stat => have := at_.1; have := gd.ngb; omega
      obtain ⟨a1, a2⟩ := c.adds x mem pu y t rs ls mem' ay
      exact ⟨World.dens.mono (fun _ _ => id) (fun _ _ => id) a1 dr.1, dr.2.1, dr.2.2.1, dr.2.2.2.mono (fun _ _ => id) (fun _ _ => id) a2⟩
  have glob : ∀ {o m r}, o < W.ng → ((W.inner E G σ args A F R).ok o m r ↔ r.obj < W.ng ∧ SolidA (W.view G) r) := by
    intro o m r lt
    have lb := Nat.lt_of_lt_of_le lt gd.ngb
    refine ⟨fun k => ((gd.globs o m r lt).1 (k.1 lb)).imp id (·.mono (ext_view hp)), fun k => ⟨fun _ => (gd.globs o m r lt).2 ⟨k.1, SolidA.old gd vo (Nat.lt_of_lt_of_le k.1 gd.ngb) k.2⟩, fun x t rs ls e _ => ?_⟩⟩
    have := (new e).1; omega
  -- What lies behind one reference of an argument, and what stays anyway, can be put where that can be written.
  have one : ∀ {x : Arg} {c : Addr}, x ∈ args ++ more → x.puts = true → W.dens E (W.view G) x.D true c → (W.inner E G σ args A F R).Free c := by
    intro x c mem pu dc
    have sx : x.ty.stores = true := by simp only [Arg.puts, Bool.and_eq_true] at pu; exact pu.1
    have dx := stores_deep sx
    have sub : ∀ {m r}, Behind (W.view G) (W.inner E G σ args A F R).ok true c m r → W.inB E (W.view G) R x m r ∨ Stays W.ng (W.view G) m r := fun h => by
      refine h.within (Y := fun m r => W.inB E (W.view G) R x m r ∨ Stays W.ng (W.view G) m r) (fun m r k dp => cl mem (dens_append.2 (.inl dc)) dx (by simp [sx]) dp k) (fun k a m r y dp o => ?_) (fun m r z y p => ?_) fun r y => ?_
      · rcases y with y | y
        · exact cl mem (dens_append.2 (.inr y.1)) dx (by simp [sx]) dp o
        · exact .inr ⟨(glob y.1.1).1 o, .inl (by rcases y.2 with f | f; · simp [f]
                                                 · exact absurd f dp.not_flat)⟩
      · rcases y with ⟨d, f, r', cv, fl⟩ | y
        · exact .inl ⟨part d p, f, ri.part _ _ _ r' p, cv.part p, fl⟩
        · exact .inr (y.to p)
      · rcases y with ⟨d, f, r', cv, _⟩ | y
        · exact .inl ⟨dens_down gd false d, f, ri.down false _ _ r', cv.down false, fun _ => rfl⟩
        · exact .inr ⟨y.1, .inl rfl⟩
    intro a m r ha dp h
    have h' : W.inB E (W.view G) R x m r ∨ Stays W.ng (W.view G) m r := h.elim sub .inr
    rcases ha with rfl | ha
    · exact st mem pu (dens_append.2 (.inl dc)) dp h'
    · rcases sub ha with y | y
      · exact st mem pu (dens_append.2 (.inr y.1)) dp h'
      · exact absurd (y.2.resolve_left (by simp)) dp.not_flat
  constructor
  · exact gd.sigs
  · exact gd.made
  · exact gd.ng
  · exact Nat.le_trans gd.ngb hp.base
  · intro g Q h; exact ext_view hp _ _ (gd.glob g Q h)
  · intro o l
    by_cases k : o < W.ng
    · obtain ⟨U, g⟩ := gd.typed o (Nat.lt_of_lt_of_le k gd.ngb); exact ⟨U, ext_view hp _ _ g⟩
    · obtain ⟨U, g⟩ := hp.typed o l (by omega); exact ⟨U, ve _ _ g⟩
  · intro o h
    have h : σ.next ≤ o := h
    have := gd.ngb; have := hp.base
    show W.view G o = none
    rw [view_new (by omega)]; exact (hp.none o h).1
  · intro p m a h
    obtain ⟨x, m, _, d, _⟩ := inv h
    have := c.closed x (List.mem_append_left _ m)
    simp only [KuCore.closed, Bool.and_eq_true] at this
    rcases filled_keep gd this.1 (dens_lies d) with k | k | k
    · exact .inl (.inl k)
    · exact .inr k
    · exact .inl (.inr k)
  · rintro o (h | ⟨x, t, s, e, _⟩)
    · exact .inl (gd.keep _ h)
    · exact .inr ⟨x, e⟩
  · rintro o (h | ⟨x, e⟩)
    · exact Nat.lt_of_lt_of_le (gd.live _ h) hp.base
    · exact (new e).2
  · intro o n j t h
    have h : W.view G o = _ := h
    by_cases k : o < W.ng
    · rw [view_stat k] at h; exact gd.slots _ _ _ _ h
    · rw [view_new (by omega)] at h; exact absurd (hp.slots _ _ _ _ h) k
  · rintro o (h | ⟨x, t, e, _⟩)
    · exact ⟨(gd.bare _ h).1, Nat.lt_of_lt_of_le (gd.bare _ h).2 hp.base⟩
    · exact ⟨Nat.le_trans gd.ngb (new e).1, (new e).2⟩
  · rintro o (h | ⟨x, t, s, e, a, n⟩) (k | ⟨y, t', e', a', _⟩)
    · exact gd.away _ h k
    · have := gd.live _ (gd.keep _ h); have := (new e').1; omega
    · have := (gd.bare _ k).2; have := (new e).1; omega
    · have := vs.inj _ _ _ e e'; subst this; rw [a] at a'; cases a'; exact n rfl
  · rintro p m a z ⟨x, e, d, f, r, cv, fl⟩ pt
    have to : FlatA (W.view G) a → FlatA (W.view G) z := fun q => by
      obtain ⟨w, U, t, u, rfl, g, s, _, e⟩ := pt
      exact q.to ⟨U, g, s⟩ e
    exact ⟨x, e, part d pt, fun q => to (f q), ri.part _ _ _ r pt, cv.part pt, fun a b => to (fl a b)⟩
  · rintro p m a z ⟨x, e, d, f, r, cv, fl⟩ pt
    exact ⟨x, e, part d pt, f, ri.part _ _ _ r pt, cv.part pt, fl⟩
  · rintro p m a ⟨x, e, d, f, r, cv, _⟩; exact ⟨x, e, dens_down gd false d, f, ri.down false _ _ r, cv.down false, by simp⟩
  · rintro p m a ⟨x, e, d, f, r, cv, _⟩; exact ⟨x, e, dens_down gd false d, f, ri.down false _ _ r, cv.down false, fun _ => rfl⟩
  · -- closed
    intro p w a m r h dp ok
    obtain ⟨x, mem, e, d, dd, _⟩ := inv h
    exact (cl (List.mem_append_left _ mem) d (dd dp) (invC h dp x e) dp ok).imp (fun h => ⟨x, e, h⟩) id
  · -- stores
    intro p a m r hs h dp k
    obtain ⟨x, mem, e, d, dd, _⟩ := inv h
    have sx : x.ty.stores = true := by
      cases q : x.ty.stores with
      | true => rfl
      | false => exact absurd (invC h dp x e q) (by simp)
    have pu : x.puts = true := by
      have : F.stores p = true := hs
      simp only [Fn.stores, c.ty e, Option.any_some] at this
      simp [Arg.puts, sx, this]
    refine st (List.mem_append_left _ mem) pu d dp (k.imp (fun ⟨x', e', k⟩ => ?_) id)
    rw [e] at e'; cases e'; exact k
  · -- for each reference
    rintro p a ⟨x, e, d, f, r, _, fl⟩
    have mem := List.mem_of_getElem? e
    by_cases dp : DeepA (W.view G) a
    · have sx : x.ty.stores = true := by
        cases q : x.ty.stores with
        | true => rfl
        | false => exact absurd (fl q rfl) dp.not_flat
      by_cases fn : x.ty.isFn = true
      · obtain ⟨q, qm, at_⟩ := d
        have qd := deep_of at_.2 dp.not_flat
        have qw := wide_of at_.2 dp.not_flat
        have single : (∃ y, q.at_ = .loc y ∨ q.at_ = .past y) → (W.inner E G σ args A F R).Free a := fun h => by
          obtain ⟨x', m', e', pu⟩ := c.single x mem fn sx q qm qd qw h
          exact one (List.mem_append_right _ m') pu ⟨q, by simp [e'], at_⟩
        have at' := at_.1
        cases z : q.at_ with
        | loc y => exact single ⟨y, .inl z⟩
        | past y => exact single ⟨y, .inr z⟩
        | par y =>
          rw [z] at at'
          exact free_old (V := W.inner E G σ args A F R) (ok := (W.inner E G σ args A F R).ok) gd vo (fun o m r l => ⟨fun k => k.1 l, fun k => ⟨fun _ => k, fun x t rs ls e _ => absurd (new e).1 (by omega)⟩⟩) at'
        | stat =>
          rw [z] at at'
          intro b m r hb _ h
          have sub : ∀ {m r}, Behind (W.view G) (W.inner E G σ args A F R).ok true a m r → r.obj < W.ng ∧ SolidA (W.view G) r := fun h =>
            h.within (Y := fun _ r => r.obj < W.ng ∧ SolidA (W.view G) r) (fun m r k _ => (glob at'.1).1 k) (fun _ _ _ _ y _ k => (glob y.1).1 k) (fun _ _ _ y p => ⟨p.obj ▸ y.1, y.2.to p⟩) fun _ => id
          refine (glob ?_).2 (h.elim sub (·.1))
          rcases hb with rfl | hb
          · exact at'.1
          · exact (sub hb).1
      · exact one (List.mem_append_left _ mem) (by simp [Arg.puts, sx, fn]) d
    · intro b m r hb db _
      rcases hb with rfl | hb
      · exact absurd db dp
      · exact absurd hb.deep dp
  · exact fun o m r lt => glob lt
  · intro p m a h
    obtain ⟨x, mem, _, d, _, r⟩ := inv h
    have cl := c.closed x (List.mem_append_left _ mem)
    simp only [KuCore.closed, Bool.and_eq_true] at cl
    exact .inr ⟨m, r, full r cl.1 d⟩
  · rintro a (k | ⟨m, r⟩)
    · exact Nat.lt_of_lt_of_le (gd.oldK a k) hp.base
    · obtain ⟨t, U, g, _⟩ := ri.typed _ _ r.1
      refine Nat.lt_of_not_le fun h => ?_
      have h : σ.next ≤ a.obj := h
      have := gd.ngb; have := hp.base
      rw [view_new (by omega), (hp.none _ h).1] at g; simp at g
  · rintro a (k | ⟨m, r⟩) lt
    · exact (gd.solidK a k lt).mono (ext_view hp)
    · exact (ri.solid m a r.1 lt).mono (ext_view hp)
  · intro p b r h k
    obtain ⟨_, _, _, _, _, rb⟩ := inv h
    rcases k with k | ⟨m, k⟩
    · exact ri.apart b r rb k
    · exact ri.calm b m r rb k.1

theorem inner_heap (gd : W.Good P) (hp : Heap P W G σ) (vs : Vars W G σ E A) (F : Fn) (args : List Arg) {R : Bool → Addr → Prop} (ri : Ring W E G σ A R) : Heap P (W.inner E G σ args A F R) G σ := by
  constructor
  · exact hp.fits
  · exact hp.typed
  · exact hp.none
  · intro o U g l
    have g : W.view G o = some U := g
    rw [view_new (W := W) l] at g; exact g
  · exact fun o U _ g => view_ext gd hp _ _ g
  · exact hp.stat
  · exact hp.glob
  · exact hp.slots
  · intro o n j t e c
    exact ext_view hp _ _ (hp.table o n j t e c)
  · exact Nat.le_refl _
  · rintro o (h | ⟨x, e⟩)
    · exact hp.live o h
    · have l : x < A.length := by have := (List.getElem?_eq_some_iff.1 e).1; have := vs.len; omega
      obtain ⟨o', v, e', _, _, c', _⟩ := vs.var x A[x].1 A[x].2 (by simp [l])
      rw [e] at e'; cases e'; exact ⟨v, c'⟩
  · rintro o v (h | ⟨x, t, s, e, a, n⟩) c
    · exact hp.keep o v h c
    · obtain ⟨o', v', e', _, _, c', k⟩ := vs.var x t s a
      rw [e] at e'; cases e'; rw [c] at c'; cases c'
      cases s with
      | empty => exact absurd rfl n
      | gone => exact k
      | has => exact k.1
  · rintro o v (h | ⟨x, t, e, a, z⟩) c
    · exact hp.bare o v h c
    · exact vs.done x t o v a z e c
  · intro o v m r _ c h
    refine ⟨fun l => hp.ok o v m r l c h, fun x t rs ls e a => ?_⟩
    obtain ⟨o', v', e', _, _, c', k⟩ := vs.var x t _ a
    rw [e] at e'; cases e'; rw [c] at c'; cases c'
    obtain ⟨k1, k2, k3⟩ := k.2 m r h
    have ve := view_ext gd hp.toOld
    exact ⟨k1.mono (fun _ _ => id) ve (fun _ => id), ri.held m r ⟨x, t, rs, ls, o, v, a, e, c, h⟩, fun _ _ => k2, k3.mono (fun _ _ => id) ve fun _ h _ => h⟩
  · rintro r U (k | ⟨m, k⟩) g
    · exact hp.valid r U k g
    · exact k.2 U g

/-- What a function is given that is called by a value: parameter `i` is part `i` of what the closure has, as long as there are some. Each
by itself leads to what it has, and only what lies behind that. -/
def World.open (W : World) (v : Val) (n : Nat) (S : Nat → Bool) : World where
  ng := W.ng
  base := W.base
  G₀ := W.G₀
  D p m a := (p < n ∧ ∃ w k c, v.parts[p]? = some w ∧ w.has k c ∧ (m = true → k = true) ∧ Part W.G₀ c a) ∨ n ≤ p ∧ W.D (p - n + 1) m a
  B p m a := (p < n ∧ ∃ w k c, v.parts[p]? = some w ∧ w.has k c ∧ Behind W.G₀ W.ok k c m a ∧ W.B 0 m a) ∨ n ≤ p ∧ W.B (p - n + 1) m a
  ok := W.ok
  keep := W.keep
  bare := W.bare
  live := W.live
  S := S
  K := W.K

/-- A function that is called by a value: of that it was known only that it has something, here it is seen what. -/
theorem entry_via {W : World} {F : Fn} {S : Sig} {f n : Nat} {t : Ty} {k : Bool} {v : Val} {vs : List Val} (gd : W.Good P) (e1 : F.params = t.parts ++ S.params) (e2 : F.ret = S.ret)
    (e3 : ∀ p, p ∈ F.src → (if p < t.parts.length then 0 else p - t.parts.length + 1) ∈ S.src) (ct : t.caught = true) (fv : Fits G v t)
    (en : Entry P W G σ ⟨.fn k n :: S.params, S.ret, S.src, .skip⟩ (.fn f t v :: vs)) :
    (W.open v t.parts.length F.stores).Good P ∧ Entry P (W.open v t.parts.length F.stores) G σ F (v.parts ++ vs) ∧
      ∀ w σ', Left P (W.open v t.parts.length F.stores) G F w σ' → Left P W G ⟨.fn k n :: S.params, S.ret, S.src, .skip⟩ w σ' := by
  obtain ⟨_, full, d0⟩ := en.args 0 _ _ rfl rfl
  obtain ⟨len, get⟩ := parts_fits ct fv full
  have h := en.heap
  have has : ∀ {p : Nat} {w : Val} {k : Bool} {c : Addr}, v.parts[p]? = some w → w.has k c → W.D 0 k c := fun e z => d0 _ _ (parts_has (v := v) e z)
  have toD : ∀ {p m a}, (W.open v t.parts.length F.stores).D p m a → ∃ q, (if p < t.parts.length then 0 else p - t.parts.length + 1) = q ∧ W.D q m a := by
    rintro p m a (⟨l, w, k, c, e, z, le, pt⟩ | ⟨l, d⟩)
    · refine ⟨0, by simp [l], ?_⟩
      have := gd.extD _ _ _ _ (has e z) pt
      cases m with
      | true => rw [le rfl] at this; exact this
      | false => cases k with
        | true => exact gd.downD _ _ _ this
        | false => exact this
    · exact ⟨_, by simp [Nat.not_lt.2 l], d⟩
  have toB : ∀ {p m a}, (W.open v t.parts.length F.stores).B p m a → ∃ q, (if p < t.parts.length then 0 else p - t.parts.length + 1) = q ∧ W.B q m a := by
    rintro p m a (⟨l, w, k, c, e, z, _, b⟩ | ⟨l, d⟩)
    · exact ⟨0, by simp [l], b⟩
    · exact ⟨_, by simp [Nat.not_lt.2 l], d⟩
  have both : ∀ {p m a}, (W.open v t.parts.length F.stores).D p m a ∨ (W.open v t.parts.length F.stores).B p m a → ∃ q, (if p < t.parts.length then 0 else p - t.parts.length + 1) = q ∧ (W.D q m a ∨ W.B q m a) :=
    fun h => h.elim (fun h => (toD h).imp fun _ h => ⟨h.1, .inl h.2⟩) fun h => (toB h).imp fun _ h => ⟨h.1, .inr h.2⟩
  have less : ∀ p, t.parts.length ≤ p → F.stores p = true → W.S (p - t.parts.length + 1) = true := fun p l h => by
    rw [en.here.2]; simpa [Fn.stores, e1, List.getElem?_append_right l] using h
  refine ⟨⟨gd.sigs, gd.made, gd.ng, gd.ngb, gd.glob, gd.typed, gd.none, fun p m a h => (both h).elim fun q h => gd.old q m a h.2, gd.keep, gd.live, gd.slots, gd.bare, gd.away, ?_, ?_, ?_, ?_, ?_, ?_, ?_, gd.globs,
    fun p m a h => (both h).elim fun q h => gd.known q m a h.2, gd.oldK, gd.solidK, fun p b r h => (both h).elim fun q h => gd.apart q b r h.2⟩, ?_, ?_⟩
  · rintro p m a z (⟨l, w, k, c, e, y, le, pt⟩ | ⟨l, d⟩) q
    · obtain ⟨w', U, x, u, rfl, g, s, so, e'⟩ := q
      exact .inl ⟨l, w, k, c, e, y, le, pt.step ⟨U, g, s⟩ so e'⟩
    · exact .inr ⟨l, gd.extD _ _ _ _ d q⟩
  · rintro p m a z (⟨l, w, k, c, e, y, be, b⟩ | ⟨l, d⟩) q
    · exact .inl ⟨l, w, k, c, e, y, .part be q, gd.extB _ _ _ _ b q⟩
    · exact .inr ⟨l, gd.extB _ _ _ _ d q⟩
  · rintro p m a (⟨l, w, k, c, e, y, le, pt⟩ | ⟨l, d⟩)
    · exact .inl ⟨l, w, k, c, e, y, by simp, pt⟩
    · exact .inr ⟨l, gd.downD _ _ _ d⟩
  · rintro p m a (⟨l, w, k, c, e, y, be, b⟩ | ⟨l, d⟩)
    · exact .inl ⟨l, w, k, c, e, y, be.le (by simp), gd.downB _ _ _ b⟩
    · exact .inr ⟨l, gd.downB _ _ _ d⟩
  · -- closed
    intro p w a m r hh dp ok
    by_cases l : p < t.parts.length
    · obtain ⟨q, rfl, hq⟩ := both hh
      rw [ite_eq_left l] at hq
      rcases gd.closed _ w a m r hq dp ok with b | b
      · refine .inl (.inl ⟨l, ?_⟩)
        rcases hh with (⟨_, u, k, c, e, y, le, pt⟩ | ⟨g, _⟩) | (⟨_, u, k, c, e, y, be, _⟩ | ⟨g, _⟩)
        · have ob : W.ok c.obj m r := by rw [← pt.obj]; exact ok
          exact ⟨u, k, c, e, y, (Behind.here (w := k) (pt.deep dp) ob).le (by simp only [Bool.and_eq_true]; exact fun h => ⟨le h.1, h.2⟩), b⟩
        · omega
        · exact ⟨u, k, c, e, y, .more be dp ok, b⟩
        · omega
      · exact .inr b
    · have g : t.parts.length ≤ p := Nat.not_lt.1 l
      have hq : W.D (p - t.parts.length + 1) w a ∨ W.B (p - t.parts.length + 1) w a := by
        rcases hh with (⟨q, _⟩ | ⟨_, d⟩) | (⟨q, _⟩ | ⟨_, d⟩)
        · omega
        · exact .inl d
        · omega
        · exact .inr d
      exact (gd.closed _ w a m r hq dp ok).imp (fun b => .inr ⟨g, b⟩) id
  · -- stores
    intro p a m r st hh dp b
    by_cases l : p < t.parts.length
    · have key : ∀ {u : Val} {k : Bool} {c : Addr}, v.parts[p]? = some u → u.has k c → k = true → DeepA W.G₀ c → (a = c ∨ a.obj = c.obj ∨ Behind W.G₀ W.ok true c true a) → W.ok a.obj m r := by
        intro u k c e y kt dc ha
        subst kt
        obtain ⟨x, ex, fx, _, kind⟩ := get p u e
        have fr := gd.free 0 c (has e y)
        have nf : x.isFn = false := by
          have : F.stores p = true := st
          simpa [Fn.stores, e1, List.getElem?_append_left l, ex] using this
        have fl : x.isView = true := by
          simp only [nf, Bool.false_or, Bool.or_eq_true, Bool.not_eq_true'] at kind ⊢
          rcases kind with kind | kind
          · exact kind
          · rcases fx.calm kind y with q | q
            · simp at q
            · exact absurd (q.old gd h.toOld (Good.obj gd (.inl (has e y)))) dc.not_flat
        have bb : Behind W.G₀ W.ok true c m r ∨ Stays W.ng W.G₀ m r := by
          rcases b with (⟨_, u', k', c', e', y', be, _⟩ | ⟨g, _⟩) | b
          · rw [e] at e'; cases e'
            obtain ⟨rfl, o⟩ := fx.single fl y y'
            exact .inl (be.of o.symm dc)
          · omega
          · exact .inr b
        rcases ha with rfl | ha | ha
        · exact fr _ m r (.inl rfl) dc bb
        · rw [ha]; exact fr _ m r (.inl rfl) dc bb
        · exact fr a m r (.inr ha) dp bb
      rcases hh with (⟨_, u, k, c, e, y, le, pt⟩ | ⟨g, _⟩) | (⟨_, u, k, c, e, y, be, _⟩ | ⟨g, _⟩)
      · exact key e y (le rfl) (pt.deep dp) (.inr (.inl pt.obj))
      · omega
      · cases k with
        | true => exact key e y rfl be.deep (.inr (.inr be))
        | false => exact absurd be.calm (by simp)
      · omega
    · have g : t.parts.length ≤ p := Nat.not_lt.1 l
      refine gd.stores (p - t.parts.length + 1) a m r (less p g st) ?_ dp ?_
      · rcases hh with (⟨q, _⟩ | ⟨_, d⟩) | (⟨q, _⟩ | ⟨_, d⟩)
        · omega
        · exact .inl d
        · omega
        · exact .inr d
      · rcases b with (⟨q, _⟩ | ⟨_, d⟩) | b
        · omega
        · exact .inl d
        · exact .inr b
  · rintro p a (⟨l, w, k, c, e, y, le, pt⟩ | ⟨l, d⟩)
    · rw [le rfl] at y; exact (gd.free 0 c (has e y)).part pt
    · exact gd.free _ a d
  · refine ⟨⟨en.here.1, rfl⟩, ⟨h.fits, h.typed, h.none, h.ext, h.old, h.stat, h.glob, h.slots, h.table, h.base, h.live, h.keep, h.bare, h.ok, h.valid⟩, ?_, fun i w u a b => ?_⟩
    · have := en.len; simp only [List.length_cons, Nat.add_right_cancel_iff] at this; simp [e1, len, this]
    · by_cases l : i < t.parts.length
      · rw [List.getElem?_append_left (by omega)] at a
        rw [e1, List.getElem?_append_left l] at b
        obtain ⟨u', eu, fu, lu, _⟩ := get i w a
        rw [eu] at b; cases b
        refine ⟨fu, lu, fun m r z => .inl ⟨l, w, m, r, a, z, id, ?_⟩⟩
        obtain ⟨U, x, g, s⟩ := fu.typed z
        exact .refl (Typed.old gd h.toOld (Good.obj gd (.inl (has a z))) ⟨U, g, s⟩)
      · have g : t.parts.length ≤ i := Nat.not_lt.1 l
        rw [List.getElem?_append_right (by omega), len] at a
        rw [e1, List.getElem?_append_right g] at b
        obtain ⟨x, y, z⟩ := en.args (i - t.parts.length + 1) w u (by simpa using a) (by simpa using b)
        exact ⟨x, y, fun m r q => .inr ⟨g, z m r q⟩⟩
  · rintro w σ' ⟨G', x, h, a, b, c⟩
    refine ⟨G', x, ⟨h.fits, h.typed, h.none, h.ext, h.old, h.stat, h.glob, h.slots, h.table, h.base, h.live, h.keep, h.bare, h.ok, h.valid⟩, e2 ▸ a, b, fun m r z => ?_⟩
    rcases c m r z with ⟨p, hp, q⟩ | q
    · obtain ⟨q', rfl, d⟩ := both q
      exact .inl ⟨_, e3 p hp, d⟩
    · exact .inr q

/-- What the world knows of a reference is known of it, once it leads to something. -/
theorem dens_now (gd : W.Good P) (hp : Old W G) {G₁ : Tys} (x : Ext G₁ G) {rs : List Root} {m : Bool} {r : Addr} (ty : ∃ U, G r.obj = some U) (d : W.dens E (W.view G₁) rs m r) : W.dens E G rs m r := by
  obtain ⟨q, mem, b, f⟩ := d
  suffices now : FlatA (W.view G₁) r → FlatA G r from ⟨q, mem, b, fun e => (f.1 e).imp now id, fun e z => now (f.2 e z)⟩
  intro k
  by_cases l : r.obj < W.ng
  · obtain ⟨U, t, g, s⟩ := k
    rw [view_stat l] at g
    exact FlatA.now hp (Nat.lt_of_lt_of_le l gd.ngb) ty ⟨U, t, g, s⟩
  · obtain ⟨U, t, g, s⟩ := k
    rw [view_new (by omega)] at g
    exact ⟨U, t, x _ _ g, s⟩

theorem Cover.now (gd : W.Good P) {G₁ : Tys} (x : Ext G₁ G) {ls : List Loan} {m : Bool} {r : Addr} (c : Cover W E (W.view G₁) ls m r) : Cover W E G ls m r := fun l => by
  obtain ⟨l', U', mem, e, lm, g, p⟩ := c l
  have := gd.ngb
  rw [view_new (by omega)] at g
  exact ⟨l', U', mem, e, lm, x _ _ g, p⟩

/-- What the call leaves is right for the caller. -/
theorem inner_back {G' : Tys} {σ' : Mem} (gd : W.Good P) (hp : Heap P W G σ) (vs : Vars W G σ E A) {F : Fn} {args : List Arg} {R : Bool → Addr → Prop} (ri : Ring W E G σ A R) (x : Ext G G')
    (h : Heap P (W.inner E G σ args A F R) G' σ') : Heap P W G' σ' ∧ Vars W G' σ' E A ∧ (∀ m r, Held σ' E A m r → R m r) ∧ Calm G' R ∧ ∀ m r U, R m r → Lives G σ r → G' r.obj = some U → Live G' σ' r := by
  have lv : ∀ m r U, R m r → Lives G σ r → G' r.obj = some U → Live G' σ' r := fun m r U k l g => h.valid r U (.inr ⟨m, k, l⟩) g
  have lt : ∀ {y o : Nat} {t : Ty} {s : St}, A[y]? = some (t, s) → E[y]? = some o → o < σ.next := by
    intro y o t s m e
    obtain ⟨o', v, e', _, _, c, _⟩ := vs.var y t s m
    rw [e] at e'; cases e'
    exact Nat.lt_of_not_le fun l => by rw [(hp.none o l).2] at c; simp at c
  have held : ∀ m r, Held σ' E A m r → R m r := by
    rintro m r ⟨y, t, rs, ls, o, v, a, e, c, k⟩
    exact ((h.ok o v m r (lt a e) c k).2 y t rs ls e a).2.1
  have hp' : Heap P W G' σ' := by
    constructor
    · exact h.fits
    · exact h.typed
    · exact h.none
    · exact fun o U k l => x _ _ (hp.ext _ _ k l)
    · exact fun o U l g => (view_old (W := W) hp.toOld).old _ _ l (h.old _ _ (Nat.lt_of_lt_of_le l hp.base) g)
    · exact h.stat
    · exact h.glob
    · exact h.slots
    · intro o n j t e c
      have g : W.view G o = _ := h.table o n j t e c
      by_cases k : o < W.ng
      · rw [view_stat k] at g; exact g
      · rw [view_new (by omega)] at g; exact absurd (hp.slots _ _ _ _ g) k
    · exact Nat.le_trans hp.base h.base
    · exact fun o k => h.live o (.inl k)
    · exact fun o v k => h.keep o v (.inl k)
    · exact fun o v k => h.bare o v (.inl k)
    · exact fun o v m r l c k => (h.ok o v m r (Nat.lt_of_lt_of_le l hp.base) c k).1 l
    · exact fun r U k => h.valid r U (.inl k)
  have cal : Calm G' R := fun b m r hb hr hu => by
    obtain ⟨t, ty⟩ := ri.typed _ _ hb
    obtain ⟨w, U, t, u, e, g, s⟩ := hu
    exact ri.calm b m r hb hr (Hurts.back (view_mono x) ty ⟨w, U, t, u, e, view_ext gd hp' _ _ g, s⟩)
  refine ⟨hp', ⟨vs.len, vs.inj, fun y t s m => ?_, fun y t o v m z e c => h.bare o v (.inr ⟨y, t, e, m, z⟩) c, cal.mono held⟩, held, cal, lv⟩
  obtain ⟨o, v, e, b, g, c, k⟩ := vs.var y t s m
  obtain ⟨v', c'⟩ := h.live o (.inr ⟨y, e⟩)
  refine ⟨o, v', e, b, x _ _ g, c', ?_⟩
  cases s with
  | empty => trivial
  | gone => exact h.keep o v' (.inr ⟨y, t, _, e, m, by simp⟩) c'
  | has rs ls =>
    refine ⟨h.keep o v' (.inr ⟨y, t, _, e, m, by simp⟩) c', fun m' r q => ?_⟩
    obtain ⟨k1, k2, k2', k3⟩ := (h.ok o v' m' r (lt m e) c' q).2 y t rs ls e m
    obtain ⟨U, _, f⟩ := h.fits _ _ c'
    obtain ⟨U, _, gr, _⟩ := f.typed q
    refine ⟨dens_now gd hp' x ⟨U, gr⟩ k1, lv m' r U k2 k2' gr, k3.now gd x⟩

end KuCore
