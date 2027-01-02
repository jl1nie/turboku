import KuCore.Writes
/-! # Calls: the world that a caller gives

What the caller knows of its arguments becomes the world of the function that is called. That it is a good one follows from what
`callOf` asks, and from nothing about the function but its type. -/
namespace KuCore
variable {W : World} {E : Env} {G : Tys} {P : Prog} {σ : Mem} {A : Ctx}

/-- What a function is given. -/
structure Entry (W : World) (G : Tys) (σ : Mem) (F : Fn) (vs : List Val) : Prop where
  here : W.base = σ.next ∧ W.G₀ = G ∧ W.S = F.stores
  heap : Heap W G σ
  len : vs.length = F.params.length
  args : ∀ (i : Nat) (v : Val) (t : Ty), vs[i]? = some v → F.params[i]? = some t → Fits G v t ∧ v.full = true ∧ ∀ m r, v.has m r → W.D i m r

/-- What it gives back. -/
def Left (W : World) (G : Tys) (F : Fn) : Val → Mem → Prop := fun v σ' =>
  ∃ G', Ext G G' ∧ Heap W G' σ' ∧ Fits G' v F.ret ∧ v.full = true ∧ ∀ m r, v.has m r → (∃ p, p ∈ F.src ∧ (W.D p m r ∨ W.B p m r)) ∨ (r.obj < W.ng ∧ SolidA W.G₀ r)

def CallOk (P : Prog) (call : Nat → List Val → M Val) : Prop :=
  ∀ (f : Nat) (F : Fn) (W : World) (G : Tys) (σ : Mem) (vs : List Val), P.fns[f]? = some F → W.Good P → Entry W G σ F vs → Sat (call f vs) σ (Left W G F)

/-- All that the caller can get at when it calls: what its variables and the arguments have, what was there before, and the parts of that. -/
structure Ring (W : World) (E : Env) (G : Tys) (σ : Mem) (A : Ctx) (R : Bool → Addr → Prop) : Prop where
  down : ∀ w m a, R m a → R (w && m) a
  part : ∀ m a c, R m a → Part G a c → R m c
  calm : Calm G R
  there : ∀ m a, R m a → ∃ v U t, σ.cell a.obj = some v ∧ G a.obj = some U ∧ U.sub a.way = some t ∧ (v.full = true → v.goes a.way)
  sees : ∀ m a, W.sees m a → R m a
  held : ∀ m a, Held σ E A m a → R m a
  solid : ∀ m a, R m a → a.obj < W.ng → SolidA G a
  apart : ∀ b r, R true b → W.K r → ¬ Hurts G b r

def World.ring (W : World) (G : Tys) (S : Bool → Addr → Prop) (m : Bool) (a : Addr) : Prop := ∃ b, W.or S m b ∧ Part G b a

theorem ring_ok (gd : W.Good P) (hp : Heap W G σ) (vs : Vars W G σ E A) {S : Bool → Addr → Prop} (cal : Calm G S) (held : ∀ m a, Held σ E A m a → S m a)
    (near : ∀ m a, S m a → Live G σ a ∧ ∃ rs, W.dens E G rs m a) : Ring W E G σ A (W.ring G S) := by
  have cls : ∀ m r, S m r → W.base ≤ r.obj ∨ W.sees m r := fun m r h => (near m r h).2.elim fun _ d => dens_sees gd vs d
  have cal' := calm_or gd hp cal cls
  have lv : ∀ m b, W.or S m b → Live G σ b := fun m b h => h.elim (fun ⟨_, _, h⟩ => (near _ _ h).1) (sees_live gd hp)
  constructor
  · rintro w m a ⟨b, h, p⟩; exact ⟨b, h.down gd w, p⟩
  · rintro m a c ⟨b, h, p⟩ ⟨w, U, t, u, rfl, g, s, so, e⟩; exact ⟨b, h, p.step ⟨U, g, s⟩ so e⟩
  · rintro a m r ⟨b, h, p⟩ ⟨c, k, q⟩ hu
    exact cal' _ _ _ h k (q.hurt (p.hurts hu))
  · rintro m a ⟨b, h, ⟨w, U, t, u, rfl, g, s, so, e⟩⟩
    obtain ⟨v, U', t', c, g', s', go⟩ := lv _ _ h
    rw [g] at g'; cases g'; rw [s] at s'; cases s'
    obtain ⟨U', g', f⟩ := hp.fits _ _ c
    rw [g] at g'; cases g'
    exact ⟨v, U, u, c, g, by simp [Addr.to, sub_append, s, e], fun l => goes_part f l s go so e⟩
  · intro m a h
    obtain ⟨_, U, t, _, g, s, _⟩ := sees_live gd hp h
    exact ⟨a, .inr h, .refl ⟨U, g, s⟩⟩
  · intro m a h
    obtain ⟨_, U, t, _, g, s, _⟩ := (near _ _ (held _ _ h)).1
    exact ⟨a, .inl ⟨m, id, held _ _ h⟩, .refl ⟨U, g, s⟩⟩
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
    exact (so.mono hp.ext).to p
  · rintro a r ⟨b, h, p⟩ k hu
    have hu := p.hurts hu
    rcases h with ⟨m', e, h⟩ | h
    · rcases cls _ _ h with l | l
      · have := gd.oldK r k; rw [hu.obj] at this; omega
      · exact sees_hurtK gd hp (e rfl ▸ l) k hu
    · exact sees_hurtK gd hp h k hu

/-- The world of a call with these arguments; `A` is what is known when it is over. -/
def World.inner (W : World) (E : Env) (G : Tys) (σ : Mem) (args : List Arg) (A : Ctx) (F : Fn) (R : Bool → Addr → Prop) : World where
  ng := W.ng
  base := σ.next
  G₀ := G
  D p m a := ∃ x, args[p]? = some x ∧ W.dens E G x.D m a ∧ (x.ty.deep = false → FlatA G a) ∧ R m a ∧ Cover W E G x.ls m a
  B p m a := ∃ x, args[p]? = some x ∧ W.dens E G x.B m a ∧ x.ty.deep = true ∧ R m a ∧ Cover W E G x.ks m a
  ok o m r := (o < W.base → W.ok o m r) ∧ ∀ (x : Nat) (t : Ty) (rs : List Root) (ls : List Loan), E[x]? = some o → A[x]? = some (t, .has rs ls) →
    W.dens E G rs m r ∧ R m r ∧ Live G σ r ∧ Cover W E G ls m r
  keep o := W.keep o ∨ ∃ (x : Nat) (t : Ty) (s : St), E[x]? = some o ∧ A[x]? = some (t, s) ∧ s ≠ .empty
  live o := W.live o ∨ ∃ x : Nat, E[x]? = some o
  S := F.stores
  K r := W.K r ∨ ∃ m, R m r ∧ Live G σ r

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
      obtain ⟨s', h', l⟩ := (after_le zs _).2 _ _ _ h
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

theorem SolidA.old (gd : W.Good P) (hp : Heap W G σ) {a : Addr} (l : a.obj < W.base) (h : SolidA G a) : SolidA W.G₀ a := by
  obtain ⟨U, t, g, s⟩ := h; exact ⟨U, t, old_ty gd hp l g, s⟩

theorem inner_good (gd : W.Good P) (hp : Heap W G σ) (vs : Vars W G σ E A) {F : Fn} {args : List Arg} (c : Checked W A F args) {R : Bool → Addr → Prop} (ri : Ring W E G σ A R) :
    (W.inner E G σ args A F R).Good P := by
  have inv : ∀ {p m a}, (W.inner E G σ args A F R).D p m a ∨ (W.inner E G σ args A F R).B p m a →
      ∃ x, x ∈ args ∧ args[p]? = some x ∧ W.dens E G (x.D ++ x.B) m a ∧ (DeepA G a → x.ty.deep = true) ∧ R m a := by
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
  have full : ∀ {rs : List Root} {m : Bool} {a : Addr}, R m a → filled A rs = true → W.dens E G rs m a → Live G σ a := by
    intro rs m a r fl d
    obtain ⟨v, U, t, e, g, s, go⟩ := ri.there m a r
    refine ⟨v, U, t, e, g, s, go ?_⟩
    rcases filled_keep gd fl (dens_lies d) with k | ⟨y, t, s, ey, ay, n⟩
    · exact hp.keep _ _ k e
    · obtain ⟨o, v', e', _, _, c, k⟩ := vs.var y t s ay
      rw [ey] at e'; cases e'; rw [e] at c; cases c
      cases s with
      | empty => exact absurd rfl n
      | gone => exact k
      | has => exact k.1
  have part : ∀ {rs : List Root} {m : Bool} {a c : Addr}, W.dens E G rs m a → Part G a c → W.dens E G rs m c := by
    rintro rs m a _ d ⟨w, U, t, u, rfl, g, s, so, e⟩
    exact dens_to gd hp ⟨U, g, s⟩ e (.inr so) d
  constructor
  · exact gd.ng
  · exact Nat.le_trans gd.ngb hp.base
  · intro g Q h; exact hp.ext _ _ (gd.glob g Q h)
  · exact hp.typed
  · exact fun o h => (hp.none o h).1
  · intro p m a h
    obtain ⟨x, m, _, d, _⟩ := inv h
    have := c.closed x m
    simp only [KuCore.closed, Bool.and_eq_true] at this
    exact filled_keep gd this.1 (dens_lies d)
  · rintro o (h | ⟨x, t, s, e, _⟩)
    · exact .inl (gd.keep _ h)
    · exact .inr ⟨x, e⟩
  · rintro o (h | ⟨x, e⟩)
    · exact Nat.lt_of_lt_of_le (gd.live _ h) hp.base
    · exact (new e).2
  · exact fun o h => .inl (gd.stat o h)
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
    split at cl
    · rename_i cs hc
      have den := World.dens.mono (fun _ _ => id) (fun _ _ => id) (fun _ k => mem_of_sub cl k) (conts_ok gd hp dp (dens_lies d) hc ok.1 fun x t rs ls e a => (ok.2 x t rs ls e a).1)
      refine .inl ⟨x, e, den, dx, ?_⟩
      rcases conts_who gd dp d hc with ⟨y, t, qs, ls, ey, ay, sub⟩ | ⟨lt, k⟩
      · obtain ⟨_, r1, _, r2⟩ := ok.2 y t qs ls ey ay
        exact ⟨ri.down w _ _ r1, (r2.mono (fun _ _ => id) (fun _ _ => id) fun l lm _ => by simpa using List.all_eq_true.1 cls l (sub l lm)).down w⟩
      · have se : W.sees (w && m) r := by
          rcases k with ⟨p, k⟩ | k
          · rcases gd.closed p w a m r k (dp.old gd hp lt) (ok.1 lt) with k | k
            · exact .inl ⟨p, .inr k⟩
            · exact .inr k.1
          · exact .inr ((gd.globs _ m r k).1 (ok.1 lt))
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
    have dr : W.dens E G x.B m r ∧ R m r ∧ Live G σ r ∧ Cover W E G x.ks m r := by
      rcases k with ⟨x', e', d', _, k⟩ | ⟨⟨lt, so⟩, f⟩
      · rw [e] at e'; cases e'; exact ⟨d', k.1, full k.1 cl.1 (dens_append.2 (.inr d')), k.2⟩
      · have lb := Nat.lt_of_lt_of_le lt gd.ngb
        have so := so.old gd hp lb
        exact ⟨⟨⟨.stat, false⟩, by simpa using cl.2.1.1, ⟨lt, so⟩, fun _ => f.elim (fun f => .inr ⟨rfl, f⟩) .inl⟩, ri.sees _ _ (.inr ⟨lt, so⟩), sees_live gd hp (m := m) (.inr ⟨lt, so⟩), .old lb⟩
    obtain ⟨q, qm, at_⟩ := d
    have qd := root_deep at_ dp.not_flat
    replace at_ := at_.1
    refine ⟨fun o => canKeep_ok gd hp rfl qd (c.keeps x mem sx q qm) at_ ?_ o dp dr.1, fun y t rs ls ey ay => ?_⟩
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
    refine ⟨fun k => ((gd.globs o m r lt).1 (k.1 lb)).imp id (·.mono hp.ext), fun k => ⟨fun _ => (gd.globs o m r lt).2 ⟨k.1, k.2.old gd hp (Nat.lt_of_lt_of_le k.1 gd.ngb)⟩, fun x t rs ls e _ => ?_⟩⟩
    have := (new e).1; omega
  · intro p m a h
    obtain ⟨x, mem, _, d, _, r⟩ := inv h
    have cl := c.closed x mem
    simp only [KuCore.closed, Bool.and_eq_true] at cl
    exact .inr ⟨m, r, full r cl.1 d⟩
  · rintro a (k | ⟨m, r⟩)
    · exact Nat.lt_of_lt_of_le (gd.oldK a k) hp.base
    · obtain ⟨v, _, _, e, _⟩ := r.2
      exact Nat.lt_of_not_le fun h => by rw [(hp.none _ h).2] at e; simp at e
  · rintro a (k | ⟨m, r⟩) lt
    · exact (gd.solidK a k lt).mono hp.ext
    · exact ri.solid m a r.1 lt
  · intro p b r h k
    obtain ⟨_, _, _, _, _, rb⟩ := inv h
    rcases k with k | ⟨m, k⟩
    · exact ri.apart b r rb k
    · exact ri.calm b m r rb k.1

theorem inner_heap (hp : Heap W G σ) (vs : Vars W G σ E A) (F : Fn) (args : List Arg) {R : Bool → Addr → Prop} (ri : Ring W E G σ A R) : Heap (W.inner E G σ args A F R) G σ := by
  constructor
  · exact hp.fits
  · exact hp.typed
  · exact hp.none
  · exact fun _ _ => id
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
  · intro o v m r _ c h
    refine ⟨fun l => hp.ok o v m r l c h, fun x t rs ls e a => ?_⟩
    obtain ⟨o', v', e', _, _, c', k⟩ := vs.var x t _ a
    rw [e] at e'; cases e'; rw [c] at c'; cases c'
    obtain ⟨k1, k2, k3⟩ := k.2 m r h
    exact ⟨k1, ri.held m r ⟨x, t, rs, ls, o, v, a, e, c, h⟩, k2, k3⟩
  · rintro r (k | ⟨m, k⟩)
    · exact hp.valid r k
    · exact k.2

/-- What the call leaves is right for the caller. -/
theorem inner_back {G' : Tys} {σ' : Mem} (hp : Heap W G σ) (vs : Vars W G σ E A) {F : Fn} {args : List Arg} {R : Bool → Addr → Prop} (ri : Ring W E G σ A R) (x : Ext G G')
    (h : Heap (W.inner E G σ args A F R) G' σ') : Heap W G' σ' ∧ Vars W G' σ' E A ∧ (∀ m r, Held σ' E A m r → R m r) ∧ Calm G' R ∧ ∀ m r, R m r → Live G σ r → Live G' σ' r := by
  have lv : ∀ m r, R m r → Live G σ r → Live G' σ' r := fun m r k l => h.valid r (.inr ⟨m, k, l⟩)
  have lt : ∀ {y o : Nat} {t : Ty} {s : St}, A[y]? = some (t, s) → E[y]? = some o → o < σ.next := by
    intro y o t s m e
    obtain ⟨o', v, e', _, _, c, _⟩ := vs.var y t s m
    rw [e] at e'; cases e'
    exact Nat.lt_of_not_le fun l => by rw [(hp.none o l).2] at c; simp at c
  have held : ∀ m r, Held σ' E A m r → R m r := by
    rintro m r ⟨y, t, rs, ls, o, v, a, e, c, k⟩
    exact ((h.ok o v m r (lt a e) c k).2 y t rs ls e a).2.1
  have cal : Calm G' R := fun b m r hb hr hu => by
    obtain ⟨_, U, t, _, g, s, _⟩ := ri.there _ _ hb
    exact ri.calm b m r hb hr (hu.back x ⟨U, g, s⟩)
  refine ⟨?_, ⟨vs.len, vs.inj, fun y t s m => ?_, cal.mono held⟩, held, cal, lv⟩
  · constructor
    · exact h.fits
    · exact h.typed
    · exact h.none
    · exact fun o U k => x _ _ (hp.ext _ _ k)
    · exact Nat.le_trans hp.base h.base
    · exact fun o k => h.live o (.inl k)
    · exact fun o v k => h.keep o v (.inl k)
    · exact fun o v m r l c k => (h.ok o v m r (Nat.lt_of_lt_of_le l hp.base) c k).1 l
    · exact fun r k => h.valid r (.inl k)
  · obtain ⟨o, v, e, b, g, c, k⟩ := vs.var y t s m
    obtain ⟨v', c'⟩ := h.live o (.inr ⟨y, e⟩)
    refine ⟨o, v', e, b, x _ _ g, c', ?_⟩
    cases s with
    | empty => trivial
    | gone => exact h.keep o v' (.inr ⟨y, t, _, e, m, by simp⟩) c'
    | has rs ls =>
      refine ⟨h.keep o v' (.inr ⟨y, t, _, e, m, by simp⟩) c', fun m' r q => ?_⟩
      obtain ⟨k1, k2, k2', k3⟩ := (h.ok o v' m' r (lt m e) c' q).2 y t rs ls e m
      exact ⟨World.dens.mono (fun _ _ => id) x (fun _ => id) k1, lv m' r k2 k2', k3.mono (fun _ _ => id) x fun _ h _ => h⟩

end KuCore
