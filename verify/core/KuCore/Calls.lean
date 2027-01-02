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
  ∃ G', Ext G G' ∧ Heap W G' σ' ∧ Fits G' v F.ret ∧ v.full = true ∧ ∀ m r, v.has m r → (∃ p, p ∈ F.src ∧ (W.D p m r ∨ W.B p m r)) ∨ r.obj < W.ng

def CallOk (P : Prog) (call : Nat → List Val → M Val) : Prop :=
  ∀ (f : Nat) (F : Fn) (W : World) (G : Tys) (σ : Mem) (vs : List Val), P.fns[f]? = some F → W.Good P → Entry W G σ F vs → Sat (call f vs) σ (Left W G F)

/-- The world of a call with these arguments; `A` is what is known when it is over. -/
def World.inner (W : World) (E : Env) (G : Tys) (σ : Mem) (args : List Arg) (A : Ctx) (F : Fn) : World where
  ng := W.ng
  base := σ.next
  G₀ := G
  D p m a := ∃ x, args[p]? = some x ∧ W.dens E G x.D m a ∧ (x.ty.deep = false → FlatA G a)
  B p m a := ∃ x, args[p]? = some x ∧ W.dens E G x.B m a ∧ x.ty.deep = true
  ok o m r := (o < W.base → W.ok o m r) ∧ ∀ (x : Nat) (t : Ty) (rs : List Root) (ls : List Loan), E[x]? = some o → A[x]? = some (t, .has rs ls) → W.dens E G rs m r
  keep o := W.keep o ∨ ∃ (x : Nat) (t : Ty) (s : St), E[x]? = some o ∧ A[x]? = some (t, s) ∧ s ≠ .empty
  live o := W.live o ∨ ∃ x : Nat, E[x]? = some o
  S := F.stores

/-- A part of something: the roots lead there, too. -/
theorem dens_part (gd : W.Good P) (hp : Heap W G σ) {rs : List Root} {m : Bool} {a : Addr} {t : Ty} {w : List Bool} (h : Typed G (a.to w) t) (d : W.dens E G rs m a) :
    W.dens E G rs m (a.to w) := by
  obtain ⟨U, g, s⟩ := h
  simp only [Addr.to, sub_append, Option.bind_eq_some_iff] at s
  obtain ⟨u, s1, s2⟩ := s
  exact dens_to gd hp ⟨U, g, s1⟩ s2 d

theorem flat_part {a : Addr} {t : Ty} {w : List Bool} (h : Typed G (a.to w) t) (f : FlatA G a) : FlatA G (a.to w) := by
  obtain ⟨U, g, s⟩ := h
  simp only [Addr.to, sub_append, Option.bind_eq_some_iff] at s
  obtain ⟨u, s1, s2⟩ := s
  exact f.to ⟨U, g, s1⟩ s2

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
    ⟨.loc y, true⟩ ∈ x.D ++ x.B → (after args A)[y]? = some (t, .has rs ls) → ∀ r, r ∈ x.B → r ∈ rs := by
  induction args with
  | nil => intro A x m; simp at m
  | cons z zs ih =>
    intro A x m st y t rs ls lm h r rm
    rcases List.mem_cons.1 m with rfl | m
    · simp only [after, List.foldl_cons, st, ite_true] at h
      obtain ⟨s', h', l⟩ := (after_le zs _).2 _ _ _ h
      cases s' with
      | has qs ks =>
        obtain ⟨_, _, q⟩ := getElem?_addTo h'
        rcases q with ⟨_, _, qs', ks', _, e, _, q⟩ | ⟨e, q⟩
        · cases e; exact l r (q lm r rm)
        · exact absurd e.symm (q _ _)
      | _ => exact l.elim
    · simp only [after, List.foldl_cons] at h
      exact ih _ x m st y t rs ls lm h r rm

theorem mem_of_sub {a b : List Root} (h : sub a b = true) {r : Root} (m : r ∈ a) : r ∈ b := by
  simpa using List.all_eq_true.1 h r m

structure Checked (W : World) (A : Ctx) (F : Fn) (args : List Arg) : Prop where
  tys : args.map (·.ty) = F.params
  closed : ∀ x, x ∈ args → closed A x = true
  keeps : ∀ x, x ∈ args → x.ty.stores = true → ∀ r, r ∈ x.D ++ x.B → canKeep W.S x.B r = true
  adds : ∀ x, x ∈ args → x.ty.stores = true → ∀ (y : Nat) (t : Ty) (rs : List Root) (ls : List Loan), ⟨.loc y, true⟩ ∈ x.D ++ x.B → A[y]? = some (t, .has rs ls) → ∀ r, r ∈ x.B → r ∈ rs

theorem stores_deep : ∀ {t : Ty}, t.stores = true → t.deep = true := by
  intro t
  induction t with
  | pair a b iha ihb => simp only [Ty.stores, Ty.deep, Bool.or_eq_true]; exact Or.imp iha ihb
  | arr n t ih => exact ih
  | ref m t => simp [Ty.stores, Ty.deep]
  | slice m t => simp [Ty.stores, Ty.deep]
  | _ => simp [Ty.stores]

theorem Checked.ty {F : Fn} {args : List Arg} (c : Checked W A F args) {p : Nat} {x : Arg} (h : args[p]? = some x) : F.params[p]? = some x.ty := by
  rw [← c.tys]; simp [h]

theorem inner_good (gd : W.Good P) (hp : Heap W G σ) (vs : Vars W G σ E A) {F : Fn} {args : List Arg} (c : Checked W A F args) :
    (W.inner E G σ args A F).Good P := by
  have inv : ∀ {p m a}, (W.inner E G σ args A F).D p m a ∨ (W.inner E G σ args A F).B p m a → ∃ x, x ∈ args ∧ args[p]? = some x ∧ W.dens E G (x.D ++ x.B) m a ∧ (DeepA G a → x.ty.deep = true) := by
    intro p m a h
    rcases h with ⟨x, e, d, f⟩ | ⟨x, e, d, f⟩
    · refine ⟨x, List.mem_of_getElem? e, e, dens_append.2 (.inl d), fun dp => ?_⟩
      cases q : x.ty.deep
      · exact absurd (f q) dp.not_flat
      · rfl
    · exact ⟨x, List.mem_of_getElem? e, e, dens_append.2 (.inr d), fun _ => f⟩
  have new : ∀ {x o : Nat}, E[x]? = some o → W.base ≤ o ∧ o < σ.next := by
    intro x o e
    have l : x < A.length := by have := (List.getElem?_eq_some_iff.1 e).1; have := vs.len; omega
    obtain ⟨o', v, e', b, _, c', _⟩ := vs.var x A[x].1 A[x].2 (by simp [l])
    rw [e] at e'; cases e'
    refine ⟨b, Nat.lt_of_not_le fun h => ?_⟩
    rw [(hp.none o h).2] at c'; simp at c'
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
    exact filled_keep gd this.1 d
  · rintro o (h | ⟨x, t, s, e, _⟩)
    · exact .inl (gd.keep _ h)
    · exact .inr ⟨x, e⟩
  · rintro o (h | ⟨x, e⟩)
    · exact Nat.lt_of_lt_of_le (gd.live _ h) hp.base
    · exact (new e).2
  · exact fun o h => .inl (gd.stat o h)
  · rintro p m a w t ⟨x, e, d, f⟩ ty
    exact ⟨x, e, dens_part gd hp ty d, fun q => flat_part ty (f q)⟩
  · rintro p m a w t ⟨x, e, d, f⟩ ty
    exact ⟨x, e, dens_part gd hp ty d, f⟩
  · rintro p m a ⟨x, e, d, f⟩; exact ⟨x, e, dens_down gd false d, f⟩
  · rintro p m a ⟨x, e, d, f⟩; exact ⟨x, e, dens_down gd false d, f⟩
  · -- closed
    intro p w a m r h dp ok
    obtain ⟨x, mem, e, d, dd⟩ := inv h
    have dx := dd dp
    refine .inl ⟨x, e, ?_, dx⟩
    have cl := c.closed x mem
    simp only [KuCore.closed, dx, Bool.not_true, Bool.false_or, Bool.and_eq_true] at cl
    obtain ⟨_, _, cl⟩ := cl
    split at cl
    · rename_i cs hc
      exact World.dens.mono (fun _ _ => id) (fun _ _ => id) (fun _ k => mem_of_sub cl k) (conts_ok gd hp dp d hc ok.1 ok.2)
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
    have dr : W.dens E G x.B m r := by
      rcases k with ⟨x', e', d', _⟩ | ⟨lt, f⟩
      · rw [e] at e'; cases e'; exact d'
      · exact ⟨⟨.stat, false⟩, by simpa using cl.2.1, lt, fun _ => f.elim (fun f => .inr ⟨rfl, f⟩) .inl⟩
    obtain ⟨q, qm, at_⟩ := d
    have qd := root_deep at_ dp.not_flat
    replace at_ := at_.1
    refine ⟨fun o => canKeep_ok gd hp rfl qd (c.keeps x mem sx q qm) at_ ?_ o dp dr, fun y t rs ls ey ay => ?_⟩
    · intro y z
      rw [z] at at_
      have := (new at_).1; omega
    · have := (new ey).1
      refine World.dens.mono (fun _ _ => id) (fun _ _ => id) (c.adds x mem sx y t rs ls ?_ ay) dr
      obtain ⟨z, zd⟩ := q
      simp only at qd; subst qd
      cases z with
      | loc y' => have := vs.inj _ _ _ at_ ey; subst this; exact qm
      | par p => have := Good.obj (a := a) gd (.inl at_); omega
      | past p => have := Good.obj (a := a) gd (.inr at_); omega
      | stat => have : a.obj < W.ng := at_; have := gd.ngb; omega
  · -- global variables
    intro o m r lt
    have lb := Nat.lt_of_lt_of_le lt gd.ngb
    refine ⟨fun k => (gd.globs o m r lt).1 (k.1 lb), fun k => ⟨fun _ => (gd.globs o m r lt).2 k, fun x t rs ls e _ => ?_⟩⟩
    have := (new e).1; omega

theorem inner_heap (hp : Heap W G σ) (vs : Vars W G σ E A) (F : Fn) (args : List Arg) : Heap (W.inner E G σ args A F) G σ := by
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
    exact k.2 m r h

/-- What the call leaves is right for the caller. -/
theorem inner_back {G' : Tys} {σ' : Mem} (hp : Heap W G σ) (vs : Vars W G σ E A) {F : Fn} {args : List Arg} (x : Ext G G') (h : Heap (W.inner E G σ args A F) G' σ') :
    Heap W G' σ' ∧ Vars W G' σ' E A := by
  constructor
  · constructor
    · exact h.fits
    · exact h.typed
    · exact h.none
    · exact fun o U k => x _ _ (hp.ext _ _ k)
    · exact Nat.le_trans hp.base h.base
    · exact fun o k => h.live o (.inl k)
    · exact fun o v k => h.keep o v (.inl k)
    · exact fun o v m r l c k => (h.ok o v m r (Nat.lt_of_lt_of_le l hp.base) c k).1 l
  · refine ⟨vs.len, vs.inj, fun y t s m => ?_⟩
    obtain ⟨o, v, e, b, g, c, k⟩ := vs.var y t s m
    obtain ⟨v', c'⟩ := h.live o (.inr ⟨y, e⟩)
    refine ⟨o, v', e, b, x _ _ g, c', ?_⟩
    have lt : o < σ.next := Nat.lt_of_not_le fun l => by rw [(hp.none o l).2] at c; simp at c
    cases s with
    | empty => trivial
    | gone => exact h.keep o v' (.inr ⟨y, t, _, e, m, by simp⟩) c'
    | has rs ls =>
      refine ⟨h.keep o v' (.inr ⟨y, t, _, e, m, by simp⟩) c', fun m' r q => ?_⟩
      exact World.dens.mono (fun _ _ => id) x (fun _ => id) ((h.ok o v' m' r lt c' q).2 y t rs ls e m)

end KuCore
