import KuCore.Writes
/-! # Calls: the world that a caller gives

What the caller knows of its arguments becomes the world of the function that is called. That it is a good one follows from what
`callOf` asks, and from nothing about the function but its type. -/
namespace KuCore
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

/-- The world of a call with these arguments; `A` is what is known when it is over. -/
def World.inner (W : World) (E : Env) (G : Tys) (σ : Mem) (args : List Arg) (A : Ctx) (F : Fn) (R : Bool → Addr → Prop) : World where
  ng := W.ng
  base := σ.next
  G₀ := W.view G
  D p m a := ∃ x, args[p]? = some x ∧ W.dens E (W.view G) x.D m a ∧ (x.ty.deep = false → FlatA (W.view G) a) ∧ R m a ∧ Cover W E (W.view G) x.ls m a
  B p m a := ∃ x, args[p]? = some x ∧ W.dens E (W.view G) x.B m a ∧ x.ty.deep = true ∧ R m a ∧ Cover W E (W.view G) x.ks m a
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
theorem after_mem (args : List Arg) : ∀ (A : Ctx) (x : Arg), x ∈ args → x.ty.stores = true → ∀ (y : Nat) (t : Ty) (rs : List Root) (ls : List Loan),
    ⟨.loc y, true⟩ ∈ x.D ++ x.B → (after args A)[y]? = some (t, .has rs ls) → (∀ r, r ∈ x.B → r ∈ rs) ∧ ∀ l, l ∈ x.ks → l.way.contains .deref = false → l ∈ ls := by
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

theorem mem_of_sub {a b : List Root} (h : sub a b = true) {r : Root} (m : r ∈ a) : r ∈ b := by
  simpa using List.all_eq_true.1 h r m

structure Checked (W : World) (A : Ctx) (F : Fn) (args : List Arg) : Prop where
  tys : args.map (·.ty) = F.params
  closed : ∀ x, x ∈ args → closed A x = true
  keeps : ∀ x, x ∈ args → x.ty.stores = true → ∀ r, r ∈ x.D ++ x.B → canKeep W.S x.B r = true
  adds : ∀ x, x ∈ args → x.ty.stores = true → ∀ (y : Nat) (t : Ty) (rs : List Root) (ls : List Loan), ⟨.loc y, true⟩ ∈ x.D ++ x.B → A[y]? = some (t, .has rs ls) →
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
  | _ => simp [Ty.stores]

theorem Checked.ty {F : Fn} {args : List Arg} (c : Checked W A F args) {p : Nat} {x : Arg} (h : args[p]? = some x) : F.params[p]? = some x.ty := by
  rw [← c.tys]; simp [h]

/-- Which object that is, where the references can be known. -/
theorem conts_who (gd : W.Good P) {rs cs : List Root} {w : Bool} {a : Addr} (dp : DeepA G a) (d : W.dens E G rs w a) (h : conts A rs = some cs) :
    (∃ (y : Nat) (t : Ty) (qs : List Root) (ls : List Loan), E[y]? = some a.obj ∧ A[y]? = some (t, .has qs ls) ∧ ∀ l, l ∈ ls → l ∈ loansAt A rs)
      ∨ a.obj < W.base ∧ ((∃ p, W.D p w a ∨ W.B p w a) ∨ a.obj < W.ng) := by
  obtain ⟨r, mem, b, fl⟩ := d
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
    · rename_i y _ t rs' ls' q'
      exact .inl ⟨y, t, rs', ls', b, q', fun l lm => List.mem_flatMap.2 ⟨r, mem, by simp [z, q', St.loans, lm]⟩⟩
    · simp at h1
  · exact .inr ⟨Good.obj gd (.inl b), .inl ⟨_, .inl b⟩⟩
  · exact .inr ⟨Good.obj gd (.inr b), .inl ⟨_, .inr b⟩⟩
  · exact .inr ⟨Nat.lt_of_lt_of_le b.1 gd.ngb, .inr b.1⟩

theorem SolidA.old (gd : W.Good P) (hp : Old W G) {a : Addr} (l : a.obj < W.base) (h : SolidA G a) : SolidA W.G₀ a := by
  obtain ⟨U, t, g, s⟩ := h; exact ⟨U, t, old_ty gd hp l g, s⟩

theorem inner_good (gd : W.Good P) (hp : Heap P W G σ) (vs : Vars W G σ E A) {F : Fn} {args : List Arg} (c : Checked W A F args) {R : Bool → Addr → Prop} (ri : Ring W E G σ A R) :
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
  constructor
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
    have := c.closed x m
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
  · rintro p m a z ⟨x, e, d, f, r, cv⟩ pt
    refine ⟨x, e, part d pt, fun q => ?_, ri.part _ _ _ r pt, cv.part pt⟩
    obtain ⟨w, U, t, u, rfl, g, s, _, e⟩ := pt
    exact (f q).to ⟨U, g, s⟩ e
  · rintro p m a z ⟨x, e, d, f, r, cv⟩ pt
    exact ⟨x, e, part d pt, f, ri.part _ _ _ r pt, cv.part pt⟩
  · rintro p m a ⟨x, e, d, f, r, cv⟩; exact ⟨x, e, dens_down gd false d, f, ri.down false _ _ r, cv.down false⟩
  · rintro p m a ⟨x, e, d, f, r, cv⟩; exact ⟨x, e, dens_down gd false d, f, ri.down false _ _ r, cv.down false⟩
  · -- closed
    intro p w a m r h dp ok
    obtain ⟨x, mem, e, d, dd, _⟩ := inv h
    have dx := dd dp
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
        World.dens.mono (fun _ _ => id) (fun _ _ => id) (fun _ k => mem_of_sub cl k) (conts_ok gd vo dp (dens_lies d) hc tq ok.1 fun x t rs ls e a => (ok.2 x t rs ls e a).1)
      refine .inl ⟨x, e, ?_, dx, ?_⟩
      · rcases conts_who gd dp d hc with ⟨y, t, qs, ls, ey, ay, _⟩ | ⟨lt, k⟩
        · obtain ⟨_, r1, _⟩ := ok.2 y t qs ls ey ay
          exact den ((ri.typed _ _ r1).elim fun _ h => h.elim fun U h => ⟨U, h.1⟩)
        · have se : W.sees (w && m) r := who lt k
          exact den ((sees_typed gd hp se).elim fun _ h => h.elim fun U h => ⟨U, h.1⟩)
      rcases conts_who gd dp d hc with ⟨y, t, qs, ls, ey, ay, sub⟩ | ⟨lt, k⟩
      · obtain ⟨_, r1, _, r2⟩ := ok.2 y t qs ls ey ay
        exact ⟨ri.down w _ _ r1, (r2.mono (fun _ _ => id) (fun _ _ => id) fun l lm _ => by simpa using List.all_eq_true.1 cls l (sub l lm)).down w⟩
      · have se : W.sees (w && m) r := who lt k
        exact ⟨ri.sees _ _ se, .old (se.old gd)⟩
    · simp at cl
  · -- stores
    intro p a m r st h dp k
    obtain ⟨x, mem, e, d, _⟩ := inv h
    have sx : x.ty.stores = true := by
      have : F.stores p = true := st
      simpa [Fn.stores, c.ty e] using this
    have dx := stores_deep sx
    have cl := c.closed x mem
    simp only [KuCore.closed, dx, Bool.not_true, Bool.false_or, Bool.and_eq_true] at cl
    have dr : W.dens E (W.view G) x.B m r ∧ R m r ∧ Lives G σ r ∧ Cover W E (W.view G) x.ks m r := by
      rcases k with ⟨x', e', d', _, k⟩ | ⟨⟨lt, so⟩, f⟩
      · rw [e] at e'; cases e'; exact ⟨d', k.1, full k.1 cl.1 (dens_append.2 (.inr d')), k.2⟩
      · have lb := Nat.lt_of_lt_of_le lt gd.ngb
        have so := SolidA.old gd vo lb so
        exact ⟨⟨⟨.stat, false⟩, by simpa using cl.2.1.1, ⟨lt, so⟩, fun _ => f.elim (fun f => .inr ⟨rfl, f⟩) .inl⟩, ri.sees _ _ (.inr ⟨lt, so⟩), fun _ g => sees_live gd hp (m := m) (.inr ⟨lt, so⟩) g, .old lb⟩
    obtain ⟨q, qm, at_⟩ := d
    have qd := root_deep at_ dp.not_flat
    replace at_ := at_.1
    refine ⟨fun o => canKeep_ok gd vo rfl qd (c.keeps x mem sx q qm) at_ ?_ o dp dr.1, fun y t rs ls ey ay => ?_⟩
    · intro y z
      rw [z] at at_
      have := (new at_).1; omega
    · have := (new ey).1
      have mem' : ⟨.loc y, true⟩ ∈ x.D ++ x.B := by
        obtain ⟨z, zd⟩ := q
        simp only at qd; subst qd
        cases z with
        | loc y' => have := vs.inj _ _ _ at_ ey; subst this; exact qm
        | par p => have := Good.obj (a := a) gd (.inl at_); omega
        | past p => have := Good.obj (a := a) gd (.inr at_); omega
        | stat => have := at_.1; have := gd.ngb; omega
      obtain ⟨a1, a2⟩ := c.adds x mem sx y t rs ls mem' ay
      exact ⟨World.dens.mono (fun _ _ => id) (fun _ _ => id) a1 dr.1, dr.2.1, dr.2.2.1, dr.2.2.2.mono (fun _ _ => id) (fun _ _ => id) a2⟩
  · -- global variables
    intro o m r lt
    have lb := Nat.lt_of_lt_of_le lt gd.ngb
    refine ⟨fun k => ((gd.globs o m r lt).1 (k.1 lb)).imp id (·.mono (ext_view hp)), fun k => ⟨fun _ => (gd.globs o m r lt).2 ⟨k.1, SolidA.old gd vo (Nat.lt_of_lt_of_le k.1 gd.ngb) k.2⟩, fun x t rs ls e _ => ?_⟩⟩
    have := (new e).1; omega
  · intro p m a h
    obtain ⟨x, mem, _, d, _, r⟩ := inv h
    have cl := c.closed x mem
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

/-- What the world knows of a reference is known of it, once it leads to something. -/
theorem dens_now (gd : W.Good P) (hp : Old W G) {G₁ : Tys} (x : Ext G₁ G) {rs : List Root} {m : Bool} {r : Addr} (ty : ∃ U, G r.obj = some U) (d : W.dens E (W.view G₁) rs m r) : W.dens E G rs m r := by
  obtain ⟨q, mem, b, f⟩ := d
  refine ⟨q, mem, b, fun e => (f e).imp (fun k => ?_) id⟩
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
