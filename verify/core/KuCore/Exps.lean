import KuCore.Calls
/-! # Everything that gives a value -/
namespace KuCore
variable {W : World} {E : Env} {G : Tys} {P : Prog} {σ : Mem} {A : Ctx}

/-- The value is what the rules say of it, and so is all else. -/
def GivenOk (P : Prog) (W : World) (E : Env) (G : Tys) (g : Given) : Val → Mem → Prop := fun v σ' =>
  ∃ G', Ext G G' ∧ Heap P W G' σ' ∧ Vars W G' σ' E g.A ∧ Fits G' v g.ty ∧ v.full = true ∧ (∀ m r, v.has m r → W.near E G' σ' g.rs g.ls m r) ∧ Calm G' fun m r => v.has m r ∨ Held σ' E g.A m r

theorem GivenOk.here {g : Given} {v : Val} (hp : Heap P W G σ) (vs : Vars W G σ E g.A) (f : Fits G v g.ty) (l : v.full = true) (r : ∀ m r, v.has m r → W.near E G σ g.rs g.ls m r)
    (c : Calm G fun m r => v.has m r ∨ Held σ E g.A m r) : GivenOk P W E G g v σ := ⟨G, fun _ _ => id, hp, vs, f, l, r, c⟩

theorem near_ofVal {t : Ty} {v : Val} {rs : List Root} {ls : List Loan} {m : Bool} {r : Addr} (f : Fits G v t) (h : v.has m r) (n : W.near E G σ rs ls m r) : W.near E G σ (ofVal t rs) ls m r :=
  ⟨dens_ofVal f h n.1, n.2⟩

theorem take_sat (hp : Heap P W G σ) (vs : Vars W G σ E A) {strict : Bool} {x : Nat} {g : Given} (h : take strict A x = some g) :
    Sat (var E x) σ (Here σ fun v => Vars W G σ E g.A ∧ Fits G v g.ty ∧ v.full = true ∧ (∀ m r, v.has m r → W.near E G σ g.rs g.ls m r ∧ Held σ E A m r) ∧ LeCtx A g.A) := by
  simp only [take, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨t, s⟩, e, h⟩ := h
  cases s with
  | has rs ls =>
    simp only [Option.some.injEq] at h
    subst h
    have le : LeCtx A (if t.copy then touch strict A (some x) [] false true else if strict then setSt (touch strict A (some x) [] true true) x .empty else A) := by
      split
      · exact touch_le ..
      · split
        · exact (touch_le ..).trans (setSt_le _ _ _ fun _ _ _ => by trivial)
        · exact .refl _
    refine (var_sat hp vs e (by simp)).mono fun v σ' k => ?_
    obtain ⟨rfl, f, full, k, q⟩ := k
    exact ⟨rfl, vs.le le, f, full, fun m r z => ⟨near_ofVal f z (k.2 m r z), q m r ⟨rs, ls, rfl⟩ z⟩, le⟩
  | _ => simp at h

/-- A value that variables had: nothing new comes together. -/
theorem calm_taken (vs : Vars W G σ E A) {v : Val} {B : Ctx} (le : LeCtx A B) (h : ∀ m r, v.has m r → Held σ E A m r) : Calm G fun m r => v.has m r ∨ Held σ E B m r :=
  vs.calm.mono fun m r k => k.elim (h m r) (Held.le le)

theorem num_fits {v : Int} (t : Ty) (h : Fits G (.num v) t) : ∀ G', Fits G' (.num v) t := by
  intro G'; cases t <;> simp_all [Fits]

theorem tyAt_has {x : Nat} {t : Ty} (h : tyAt A x = some t) : ∃ rs ls, A[x]? = some (t, .has rs ls) := by
  unfold tyAt at h
  split at h
  · rename_i e; simp at h; subst h; exact ⟨_, _, e⟩
  · simp at h

theorem plain_given {t : Ty} {B : Ctx} {v : Val} (hp : Heap P W G σ) (vs : Vars W G σ E A) (l : LeCtx A B) (f : Fits G v t) (full : v.full = true) (p : t.plain = true) {ls : List Loan} :
    GivenOk P W E G ⟨t, [], ls, B⟩ v σ :=
  .here hp (vs.le l) f full (fun _ _ k => absurd k (f.plain p)) (calm_taken vs l fun _ _ k => absurd k (f.plain p))

theorem tick_ok {n : Nat} (hp : Heap P W G σ) : Heap P W G { σ with tick := n } := ⟨hp.fits, hp.typed, hp.none, hp.ext, hp.old, hp.stat, hp.glob, hp.slots, hp.table, hp.base, hp.live, hp.keep, hp.ok, hp.valid⟩
theorem tick_vs {n : Nat} (vs : Vars W G σ E A) : Vars W G { σ with tick := n } E A := ⟨vs.len, vs.inj, vs.var, vs.calm⟩

theorem bool_or {o : Op} (s : Bool) (b : Nat) : (if o.isCmp then Ty.bool else Ty.int s b).plain = true := by cases o.isCmp <;> rfl

theorem isVar_sat (_vs : Vars W G σ E A) (p : Place) {i : PI} (h : place P A p = some i) : Sat (addr E p) σ (fun _ _ => True) →
    Sat (addr E p) σ (fun a _ => ∀ y, p = .var y → E[y]? = some a.obj ∧ a.way = []) := by
  intro k
  cases p with
  | var x =>
    simp only [Sat, addr] at k ⊢
    cases e : E[x]? with
    | none => simp [e, broken] at k
    | some o =>
      rintro y q
      cases q; exact ⟨e, rfl⟩
  | _ => exact k.mono fun _ _ _ y q => by cases q

theorem place_le (strict : Bool) (A : Ctx) (xs : List Nat) (x : Option Nat) (way : List Step) (w d : Bool) : LeCtx A (touch strict (nums strict A xs) x way w d) :=
  (nums_le ..).trans (touch_le ..)

/-- A reference that cannot write may come from a place that can be written. -/
theorem dens_as (gd : W.Good P) {rs : List Root} {w m : Bool} {a : Addr} (h : m = true → w = true) (d : W.dens E G rs w a) : W.dens E G rs m a := by
  cases m
  · exact dens_down gd false d
  · rw [h rfl] at d; exact d

/-! ## New references -/

theorem not_hurt_self {a : Addr} : ¬ Hurts G a a := by
  rintro ⟨w, U, t, u, e, _, _, _, so⟩
  obtain ⟨o, v⟩ := a
  simp only [Addr.to, Addr.mk.injEq, true_and] at e
  have : w = [] := by have := congrArg List.length e; simp at this; exact this
  subst this; simp [Ty.solid] at so

/-- Who still has something when a part of variable `x` was lent does not meet it. -/
theorem lent_keeps {B : Ctx} {x : Nat} {way : List Step} {m deep : Bool} (vs : Vars W G σ E (touch true B (some x) way m deep)) {o : Nat} {U : Ty} (e : E[x]? = some o) (g : G o = some U)
    {k : Bool} {r : Addr} (h : Held σ E (touch true B (some x) way m deep) k r) (ro : r.obj = o) {z : List Bool} (p : Pre U way (r.way ++ z)) (mk : m = true ∨ k = true) : False := by
  obtain ⟨y, t, rs, ls, o', v, e1, e2, c, k'⟩ := h
  obtain ⟨o'', v', e2', _, _, c', q⟩ := vs.var y t _ e1
  rw [e2] at e2'; cases e2'; rw [c] at c'; cases c'
  obtain ⟨l, U', mem, e', lm, g', p'⟩ := (q.2 _ r k').2.2 (by rw [ro]; exact own_new vs e)
  rw [ro] at e' g'
  rw [g] at g'; cases g'
  have := touch_keeps e1 mem (vs.inj _ _ _ e' e) (by rcases mk with h | h <;> simp [h, lm])
  rw [pre_meets (p'.to z) p] at this; simp at this

theorem own_back {i : PI} {a : Addr} (o : i.own = true) (bk : Back W E G σ A i a) : ∃ x U, i.x = some x ∧ E[x]? = some a.obj ∧ G a.obj = some U ∧ Way U i.way a.way ∧ i.w = true ∧ i.free = false := by
  refine bk.resolve_right fun k => ?_
  simp only [PI.own, Bool.and_eq_true, Bool.not_eq_true'] at o
  rcases k.1 with n | n
  · rw [o.2] at n; simp at n
  · simp [n] at o

/-- A new reference comes from a place: all of its variable, or nothing that matters is between. -/
def From (W : World) (E : Env) (G : Tys) (σ : Mem) (A : Ctx) (i : PI) (r : Addr) : Prop :=
  ∃ a w, Back W E G σ A i a ∧ r = a.to w ∧ (i.own = true ∨ i.shut = false ∧ Part G a r)

/-- A place is lent, or parts of it: what there is then is calm. In an own variable it may be a variant of an enum. -/
theorem lend_calm (gd : W.Good P) (hp : Heap P W G σ) (vs : Vars W G σ E A) {B : Ctx} (l : LeCtx A B) {i : PI} {N : Addr → Prop} (fr : ∀ r, N r → From W E G σ A i r)
    (self : ∀ b r, N b → N r → ¬ Hurts G b r) {m deep : Bool} (h : m = true → i.w = true) :
    Calm G fun k r => (k = m ∧ N r) ∨ Held σ E (touch true B i.x i.way m deep) k r := by
  have vs1 := vs.le (l.trans (touch_le true B i.x i.way m deep))
  rintro b k r (⟨rfl, nb⟩ | hb) (⟨rfl, nr⟩ | hr) hu
  · exact self _ _ nb nr hu
  · obtain ⟨a, w, bk, rfl, pt⟩ := fr _ nb
    rcases bk with ⟨x, U, ix, e, g, wy, _⟩ | bk'
    · rw [ix] at hr vs1
      obtain ⟨z, _, _, _, rfl, _⟩ := hu
      exact lent_keeps vs1 e g hr rfl (z := []) (by simpa [Addr.to] using (wy.pre.to w).to z) (.inl rfl)
    · exact touched gd hp vs (.inr bk') (h rfl) l hr (to_hurts hu)
  · obtain ⟨a, w, bk, rfl, pt⟩ := fr _ nr
    rcases bk with ⟨x, U, ix, e, g, wy, _⟩ | bk'
    · rw [ix] at hb vs1
      obtain ⟨z, _, _, _, e1, _⟩ := hu
      obtain ⟨o', v'⟩ := a; obtain ⟨o, v⟩ := b
      simp only [Addr.to, Addr.mk.injEq] at e1
      obtain ⟨rfl, e1⟩ := e1
      exact lent_keeps vs1 e g hb rfl (z := z) (by simpa [e1] using wy.pre.to w) (.inr rfl)
    · rcases pt with o | ⟨sh, pt⟩
      · obtain ⟨_, _, ix, _⟩ := own_back o (.inr bk')
        have o' := o
        simp only [PI.own, Bool.and_eq_true, Bool.not_eq_true'] at o'
        rcases bk'.1 with n | n
        · rw [o'.2] at n; simp at n
        · rw [ix] at n; simp at n
      · obtain ⟨_, c, hc, _, pc, _⟩ := bk'
        exact held_calm gd hp vs b _ c (.inl ⟨true, id, Held.le (l.trans (touch_le ..)) hb⟩) hc ((pc sh).hurt (pt.hurt hu))
  · exact vs1.calm b k r hb hr hu

theorem lend_cover (vs : Vars W G σ E A) {i : PI} {r : Addr} (fr : From W E G σ A i r) {m : Bool} (h : m = true → i.w = true) : Cover W E G (loanOf i m) m r := fun o => by
  obtain ⟨a, w, bk, rfl, pt⟩ := fr
  rcases bk with ⟨x, U, ix, e, g, wy, _, fr⟩ | ⟨_, b, _, ⟨v, rfl⟩, _, cv⟩
  · exact ⟨⟨x, i.way, m⟩, U, by simp [loanOf, ix, fr], e, id, g, wy.pre.to w⟩
  · obtain ⟨l, U, mem, e, lm, g, p⟩ := cv o
    exact ⟨l, U, by simp [loanOf, mem], e, fun q => lm (h q), g, by simpa [Addr.to] using p.to (v ++ w)⟩

/-- What is there when new references were made from a place. -/
theorem new_given (gd : W.Good P) (hp : Heap P W G σ) (vs : Vars W G σ E A) {B : Ctx} (l : LeCtx A B) {m : Bool} {i : PI} {t : Ty} {v : Val} {N : Addr → Prop} (f : Fits G v t) (full : v.full = true)
    (has : ∀ k r, v.has k r → k = m ∧ N r) (fr : ∀ r, N r → From W E G σ A i r ∧ W.dens E G i.rs i.w r ∧ Live G σ r)
    (self : ∀ b r, N b → N r → ¬ Hurts G b r) (h : m = true → i.w = true) : GivenOk P W E G ⟨t, ofVal t i.rs, loanOf i m, touch true B i.x i.way m true⟩ v σ := by
  refine .here hp (vs.le (l.trans (touch_le ..))) f full (fun k r q => near_ofVal f q ?_) ((lend_calm gd hp vs l (fun r n => (fr r n).1) self h).mono fun k r => Or.imp (has k r) id)
  obtain ⟨rfl, n⟩ := has k r q
  obtain ⟨a, b, c⟩ := fr r n
  exact ⟨dens_as gd h b, c, lend_cover vs a h⟩

/-- A part of a place that can be lent. -/
theorem part_from (gd : W.Good P) (hp : Heap P W G σ) (vs : Vars W G σ E A) {i : PI} {a : Addr} (pl : PlaceOk W E G σ A i a) {w : List Bool} {u : Ty} (k : i.ty.sub w = some u)
    (ok : i.own = true ∨ i.shut = false ∧ i.ty.solid w = true) : From W E G σ A i (a.to w) ∧ W.dens E G i.rs i.w (a.to w) := by
  obtain ⟨ty, d, lv, bk, sh⟩ := pl
  refine ⟨⟨a, w, bk, rfl, ok.imp id fun s => ⟨s.1, (Part.refl ty).step ty s.2 k⟩⟩, ?_⟩
  rcases ok with o | s
  · obtain ⟨x, U, _, e, _⟩ := own_back o bk
    exact lies_new gd (own_new vs e) (lies_to ty k d)
  · exact dens_to gd hp ty k (.inr s.2) (sh s.1)

theorem lends_or {i : PI} (h : i.lends = true) : i.own = true ∨ i.shut = false := by
  simp only [PI.lends, Bool.or_eq_true, Bool.not_eq_true'] at h; exact h.symm

theorem lend_given (gd : W.Good P) (hp : Heap P W G σ) (vs : Vars W G σ E A) {B : Ctx} (l : LeCtx A B) {a : Addr} {m : Bool} {i : PI} (pl : PlaceOk W E G σ A i a)
    (ok : i.lends = true) (h : m = true → i.w = true) : GivenOk P W E G ⟨.ref m i.ty, ofVal (.ref m i.ty) i.rs, loanOf i m, touch true B i.x i.way m true⟩ (.ref m a) σ := by
  have ty := pl.1
  have k := part_from gd hp vs pl (w := []) (u := i.ty) (by simp [Ty.sub]) ((lends_or ok).imp id fun s => ⟨s, by simp [Ty.solid]⟩)
  rw [to_nil] at k
  exact new_given gd hp vs l (N := (· = a)) ⟨rfl, ty⟩ rfl (fun _ _ q => q) (fun r n => by subst n; exact ⟨k.1, k.2, pl.2.2.1⟩) (fun b r n n' => by subst n; subst n'; exact not_hurt_self) h

theorem elem_more (a : Addr) (l i : Nat) : (a.to (List.replicate l true)).to (elem i) = a.to (elem (l + i)) := by
  simp [Addr.to, elem, ← List.replicate_append_replicate]

/-- Elements are apart from each other. -/
theorem elems_calm {a : Addr} {i j : Nat} : ¬ Hurts G (a.to (elem i)) (a.to (elem j)) := by
  rintro ⟨w, U, t, u, e, g, s, k, so⟩
  simp only [Addr.to, Addr.mk.injEq, true_and, List.append_assoc, List.append_cancel_left_eq] at e
  have := (elem_inj (i := j) (j := i) (v := []) (w := w) (by simpa using e)).2
  subst this; simp [Ty.solid] at so

theorem cut_given (gd : W.Good P) (hp : Heap P W G σ) (vs : Vars W G σ E A) {B : Ctx} (l : LeCtx A B) {a : Addr} {m : Bool} {t : Ty} {i : PI} {k n : Nat} {lo hi : Int}
    (pl : PlaceOk W E G σ A i a) (q : i.ty.items = some (k, t)) (h : m = true → i.w = true) (nk : n ≤ k) (small : n < 2 ^ sizeBits)
    (lv : ∀ j, j < n → Live G σ (a.to (elem j))) (ok : i.own = true ∨ i.shut = false ∧ ∀ j, j < n → i.ty.solid (elem j) = true) :
    Sat (cut m a n lo hi) σ (GivenOk P W E G ⟨.slice m t, ofVal (.slice m t) i.rs, loanOf i m, touch true B i.x i.way m true⟩) := by
  unfold cut
  split
  · rename_i c
    obtain ⟨q', sb, it⟩ := items_skip q (i := lo.toNat) (by omega)
    obtain ⟨U, g, s⟩ := pl.1.to sb
    refine new_given gd hp vs l (N := fun r => ∃ j, j < n ∧ r = a.to (elem j)) (v := .slice m (a.to (List.replicate lo.toNat true)) (hi - lo).toNat) ⟨rfl, U, _, _, g, s, it, by omega, by omega⟩ rfl ?_ ?_ ?_ h
    · rintro k r ⟨rfl, j, lt, rfl⟩
      exact ⟨rfl, lo.toNat + j, by omega, elem_more ..⟩
    · rintro r ⟨j, lt, rfl⟩
      have := part_from gd hp vs pl (items_elem q (show j < k by omega)) (ok.imp id fun s => ⟨s.1, s.2 j lt⟩)
      exact ⟨this.1, this.2, lv j lt⟩
    · rintro b r ⟨j, _, rfl⟩ ⟨j', _, rfl⟩; exact elems_calm
  · trivial

/-- A part of a slice. -/
theorem slice_given (gd : W.Good P) (hp : Heap P W G σ) (vs : Vars W G σ E A) {B : Ctx} (l : LeCtx A B) {b : Addr} {m : Bool} {t q : Ty} {i : PI} {k n : Nat} {lo hi : Int} {U : Ty}
    (g : G b.obj = some U) (s : U.sub b.way = some q) (q : q.items = some (k, t)) (h : m = true → i.w = true) (nk : n ≤ k) (small : n < 2 ^ sizeBits) (sh : i.shut = false)
    (el : ∀ j, j < n → Back W E G σ A i (b.to (elem j)) ∧ W.dens E G i.rs i.w (b.to (elem j)) ∧ Live G σ (b.to (elem j))) :
    Sat (cut m b n lo hi) σ (GivenOk P W E G ⟨.slice m t, ofVal (.slice m t) i.rs, loanOf i m, touch true B i.x i.way m true⟩) := by
  unfold cut
  split
  · rename_i c
    obtain ⟨q', sb, it⟩ := items_skip q (i := lo.toNat) (by omega)
    refine new_given gd hp vs l (N := fun r => ∃ j, j < n ∧ r = b.to (elem j)) (v := .slice m (b.to (List.replicate lo.toNat true)) (hi - lo).toNat)
      ⟨rfl, U, _, _, g, by simp only [Addr.to, sub_append, s, Option.bind_some]; exact sb, it, by omega, by omega⟩ rfl ?_ ?_ ?_ h
    · rintro k r ⟨rfl, j, lt, rfl⟩
      exact ⟨rfl, lo.toNat + j, by omega, elem_more ..⟩
    · rintro r ⟨j, lt, rfl⟩
      obtain ⟨x, y, z⟩ := el j lt
      refine ⟨⟨_, [], x, (to_nil _).symm, .inr ⟨sh, ?_⟩⟩, y, z⟩
      exact .refl (t := t) ⟨U, g, by simp only [Addr.to, sub_append, s, Option.bind_some]; exact items_elem q (by omega)⟩
    · rintro b r ⟨j, _, rfl⟩ ⟨j', _, rfl⟩; exact elems_calm
  · trivial

/-- The elements that are there. -/
theorem list_live {a : Addr} {v : Val} {t : Ty} {k c : Nat} (ty : Typed G a (.list k t)) {V : Val} (e : σ.cell a.obj = some V) (gv : V.get a.way = some v)
    (el : ∀ i, i < c → ∃ x, v.get (elem i) = some x ∧ Fits G x t) (ck : c ≤ k) (j : Nat) (l : j < c) : Live G σ (a.to (elem j)) := by
  obtain ⟨y, gy, _⟩ := el j l
  obtain ⟨U, g, s⟩ := ty
  exact ⟨V, U, t, e, g, by simp only [Addr.to, sub_append, s, Option.bind_some]; exact list_elem _ _ _ (by omega), .inl ⟨y, by simp [Addr.to, get_append, gv, gy]⟩⟩

/-- The value in a place that `get` or `swap` takes. -/
theorem value_sat (gd : W.Good P) (hp : Heap P W G σ) (vs : Vars W G σ E A) {i : PI} {a : Addr} (pl : PlaceOk W E G σ A i a) {rs : List Root} (h : valueOf A i = some rs)
    (cw : i.ty.copy = true ∨ i.w = true) : Sat (load a) σ (Here σ fun v => Fits G v i.ty ∧ v.full = true ∧
      ∀ m r, v.has m r → W.near E G σ rs (if i.ty.plain then [] else loansAt A i.rs) m r ∧ W.or (Held σ E A) m r) := by
  obtain ⟨ty, d, lv, _, _⟩ := pl
  unfold valueOf at h
  split at h
  · rename_i p
    split at h
    · exact (load_fill gd hp vs ty lv d ‹_›).mono fun v σ' k => ⟨k.1, k.2.1, k.2.2.1, fun m r q => absurd q (k.2.1.plain p)⟩
    · simp at h
  · rename_i p
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨cs, c, rfl⟩ := h
    refine (load_sat gd hp vs ty lv d (by simpa using p) c).mono fun v σ' k => ⟨k.1, k.2.1, k.2.2.1, fun m r q => ?_⟩
    have e : (i.w && m) = m := by
      rcases cw with c | c
      · simp [k.2.1.copied c q]
      · simp [c]
    have := k.2.2.2 m r q
    rw [e] at this
    rw [ite_eq_right (by simpa using p)]
    exact ⟨near_ofVal k.2.1 q this.1, this.2⟩

/-- The values are what the rules say of them. -/
def Passed (W : World) (E : Env) (G : Tys) (σ : Mem) : List (Ty × List Root × List Loan) → List Val → Prop
  | [], [] => True
  | q :: l, v :: vs => (Fits G v q.1 ∧ v.full = true ∧ ∀ m r, v.has m r → W.near E G σ q.2.1 q.2.2 m r) ∧ Passed W E G σ l vs
  | _, _ => False

theorem takes_sat (hp : Heap P W G σ) {strict : Bool} : ∀ (xs : List Nat) (A : Ctx) (l : List (Ty × List Root × List Loan)) (B : Ctx), Vars W G σ E A → takes strict A xs = some (l, B) →
    Sat (vars E xs) σ (Here σ fun vs => Vars W G σ E B ∧ Passed W E G σ l vs ∧ LeCtx A B ∧ ∀ v, v ∈ vs → ∀ m r, v.has m r → Held σ E A m r) := by
  intro xs
  induction xs with
  | nil => intro A l B v h; simp [takes] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, v, trivial, .refl _, by simp⟩
  | cons x xs ih =>
    intro A l B v h
    simp only [takes, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨g, hg, ⟨l', B'⟩, ht, h⟩ := h
    simp at h; obtain ⟨rfl, rfl⟩ := h
    refine sat_bind.2 ((take_sat hp v hg).mono fun w σ' k => ?_)
    obtain ⟨rfl, v1, f, full, r, le⟩ := k
    refine sat_bind.2 ((ih _ _ _ v1 ht).mono fun ws σ' k => ?_)
    obtain ⟨rfl, v2, ps, le2, hs⟩ := k
    refine ⟨rfl, v2, ⟨⟨f, full, fun m q z => (r m q z).1⟩, ps⟩, le.trans le2, fun u mem m q z => ?_⟩
    rcases List.mem_cons.1 mem with rfl | mem
    · exact (r m q z).2
    · exact (hs u mem m q z).le le

theorem argOf_eq {a : Ty × List Root × List Loan} {x : Arg} (h : argOf A a = some x) : x.ty = a.1 ∧ x.D = a.2.1 ∧ x.ls = a.2.2 ++ x.ks := by
  unfold argOf at h
  split at h
  · simp at h; subst h; exact ⟨rfl, rfl, by simp⟩
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨b, _, c, _, h⟩ := h
    simp at h; subst h; exact ⟨rfl, rfl, rfl⟩

theorem argsOf_get : ∀ (l : List (Ty × List Root × List Loan)) (args : List Arg) (vs : List Val), argsOf A l = some args → Passed W E G σ l vs →
    vs.length = args.length ∧ ∀ (i : Nat) (v : Val), vs[i]? = some v → ∃ x, args[i]? = some x ∧ Fits G v x.ty ∧ v.full = true ∧ ∀ m r, v.has m r → W.near E G σ x.D x.ls m r := by
  intro l
  induction l with
  | nil =>
    intro args vs h p
    simp [argsOf] at h; subst h
    cases vs with
    | nil => simp
    | cons => exact p.elim
  | cons q l ih =>
    intro args vs h p
    simp only [argsOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, xs, hs, h⟩ := h
    simp at h; subst h
    obtain ⟨t, d, ls⟩ := argOf_eq hx
    cases vs with
    | nil => exact p.elim
    | cons v vs =>
      obtain ⟨len, k⟩ := ih xs vs hs p.2
      refine ⟨by simp [len], fun i w e => ?_⟩
      cases i with
      | zero => simp at e; subst e; exact ⟨x, by simp, by rw [t, d, ls]; exact ⟨p.1.1, p.1.2.1, fun m r k => ⟨(p.1.2.2 m r k).1, (p.1.2.2 m r k).2.1, (p.1.2.2 m r k).2.2.mono (fun _ _ => id) (fun _ _ => id) fun _ h _ => List.mem_append_left _ h⟩⟩⟩
      | succ i => simpa using k i w (by simpa using e)

theorem call_sat {call : Nat → List Val → M Val} (hc : CallOk P call) (gd : W.Good P) (hp : Heap P W G σ) {A₀ : Ctx} (vs₀ : Vars W G σ E A₀) (l₀ : LeCtx A₀ A) {f : Nat} {F : Fn} (hf : P.fns[f]? = some F)
    {l : List (Ty × List Root × List Loan)} {ws : List Val} (ps : Passed W E G σ l ws) (hw : ∀ v, v ∈ ws → ∀ m r, v.has m r → Held σ E A₀ m r) {g : Given} (h : callOf W.S A F l = some g) :
    Sat (call f ws) σ (GivenOk P W E G g) := by
  simp only [callOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨args, ha, h⟩ := h
  split at h
  · rename_i c
    simp at h; subst h
    obtain ⟨c1, c2, c3⟩ := c
    have ck : Checked W (after args A) F args := by
      refine ⟨c1, fun x m => List.all_eq_true.1 c2 x m, fun x m st => ?_, fun x m st => after_mem args A x m st⟩
      have := List.all_eq_true.1 c3 x m
      simp only [st, Bool.not_true, Bool.false_or] at this
      exact fun r m' => List.all_eq_true.1 this r m'
    have vs1 := vs₀.le (l₀.trans (after_le args A))
    have ri : Ring W E G σ (after args A) (W.ring G (Held σ E A₀)) := ring_ok gd hp vs1 vs₀.calm (fun _ _ => Held.le (l₀.trans (after_le args A))) fun m a h => h.near vs₀
    obtain ⟨len, get⟩ := argsOf_get l args ws ha ps
    have en : Entry P (W.inner E G σ args (after args A) F (W.ring G (Held σ E A₀))) G σ F ws := by
      refine ⟨⟨rfl, rfl⟩, inner_heap gd hp vs1 F args ri, by rw [len, ← c1]; simp, fun i v t e pt => ?_⟩
      obtain ⟨x, ex, fx, full, r⟩ := get i v e
      rw [ck.ty ex] at pt; cases pt
      have ve := view_ext gd hp.toOld
      refine ⟨fx, full, fun m q k => ⟨x, ex, (r m q k).1.mono (fun _ _ => id) ve (fun _ => id), fun d => (fx.flat d k).mono ve, ?_, (r m q k).2.2.mono (fun _ _ => id) ve fun _ h _ => h⟩⟩
      obtain ⟨_, U, t, _, g, s, _⟩ := (r m q k).2.1
      exact ⟨q, .inl ⟨m, id, hw v (List.mem_of_getElem? e) m q k⟩, .refl ⟨U, ve _ _ g, s⟩⟩
    refine (hc f F _ G σ ws hf (inner_good gd hp vs1 ck ri) en).mono fun v σ' k => ?_
    obtain ⟨G', ex, hp', fv, full, r⟩ := k
    obtain ⟨hp'', vs', held, cal, _⟩ := inner_back gd hp vs1 ri ex hp'
    have good := inner_good gd hp vs1 ck ri
    have key : ∀ m q, v.has m q → W.ring G (Held σ E A₀) m q ∧ W.near E G' σ' (⟨.stat, true⟩ :: ((args.zipIdx.filter fun a => F.src.contains a.2).map (·.1)).flatMap fun a => a.D ++ a.B)
        (((args.zipIdx.filter fun a => F.src.contains a.2).map (·.1)).flatMap (·.ls)) m q := by
      intro m q k
      obtain ⟨Uq, _, gq, _⟩ := fv.typed k
      rcases r m q k with ⟨p, src, pq⟩ | ⟨lt, so⟩
      · have lv := hp'.valid q Uq (good.known p m q pq) gq
        have fin : ∀ x, args[p]? = some x → x ∈ (args.zipIdx.filter fun a => F.src.contains a.2).map (·.1) := fun x e =>
          List.mem_map.2 ⟨(x, p), List.mem_filter.2 ⟨by rw [List.mem_zipIdx_iff_getElem?]; exact e, by simpa using src⟩, rfl⟩
        have ks : ∀ x, args[p]? = some x → ∀ l, l ∈ x.ks → l ∈ x.ls := fun x e l h => by
          have : ∀ (l : List (Ty × List Root × List Loan)) (args : List Arg), argsOf A l = some args → ∀ x, x ∈ args → ∃ a, argOf A a = some x := by
            intro l
            induction l with
            | nil => intro args h x m; simp [argsOf] at h; subst h; simp at m
            | cons a l ih =>
              intro args h x m
              simp only [argsOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
              obtain ⟨y, hy, ys, hs, h⟩ := h
              simp at h; subst h
              rcases List.mem_cons.1 m with rfl | m
              · exact ⟨a, hy⟩
              · exact ih ys hs x m
          obtain ⟨a, ha⟩ := this _ _ ha x (List.mem_of_getElem? e)
          rw [(argOf_eq ha).2.2]; exact List.mem_append_right _ h
        have one : ∃ x, args[p]? = some x ∧ W.dens E (W.view G) (x.D ++ x.B) m q ∧ W.ring G (Held σ E A₀) m q ∧ Cover W E (W.view G) x.ls m q := by
          rcases pq with ⟨x, e, d, _, r, cv⟩ | ⟨x, e, d, _, r, cv⟩
          · exact ⟨x, e, dens_append.2 (.inl d), r, cv⟩
          · exact ⟨x, e, dens_append.2 (.inr d), r, cv.mono (fun _ _ => id) (fun _ _ => id) fun l h _ => ks x e l h⟩
        obtain ⟨x, e, d, r, cv⟩ := one
        exact ⟨r, World.dens.mono (fun _ _ => id) (fun _ _ => id) (fun z m => List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨x, fin x e, m⟩)) (dens_now gd hp'' ex ⟨Uq, gq⟩ d), lv,
          (cv.now gd ex).mono (fun _ _ => id) (fun _ _ => id) fun l h _ => List.mem_flatMap.2 ⟨x, fin x e, h⟩⟩
      · have lb := Nat.lt_of_lt_of_le (show q.obj < W.ng from lt) gd.ngb
        have se : W.sees m q := .inr ⟨lt, SolidA.old gd (view_old hp.toOld) lb so⟩
        exact ⟨ri.sees _ _ se, ⟨⟨.stat, true⟩, List.mem_cons_self, ⟨lt, SolidA.old gd (view_old hp.toOld) lb so⟩, by simp⟩, sees_live gd hp'' se gq, .old lb⟩
    exact ⟨G', ex, hp'', vs', fv, full, fun m q k => near_ofVal fv k (key m q k).2, cal.mono fun m q k => k.elim (fun k => (key m q k).1) (held m q)⟩
  · simp at h

/-- A variant of its type, with what it holds. -/
theorem inj_ok : ∀ {t u : Ty} {j : Nat} {v : Val}, t.variant j = some u → Fits G v u → v.full = true → Fits G (t.inj j v) t ∧ (t.inj j v).full = true ∧ ∀ m r, (t.inj j v).has m r → v.has m r := by
  intro t u j v h f l
  fun_induction Ty.variant t j
  · simp at h; subst h; exact ⟨⟨rfl, rfl, f⟩, l, fun _ _ => id⟩
  · rename_i ih; obtain ⟨a, b, c⟩ := ih h; exact ⟨⟨rfl, rfl, a⟩, b, c⟩
  · simp at h

/-- A node is made, maybe where there was one: what was known before is known still, and the types of what was not there yet are known now. -/
theorem make_sat (gd : W.Good P) (hp : Heap P W G σ) {n j : Nat} {v : Val} {t : Ty} (c : P.content n j = some t) (f : Fits G v t) (full : v.full = true)
    (st : ∀ m r, v.has m r → r.obj < W.ng ∧ SolidA W.G₀ r) :
    Sat (make n j v) σ fun w σ' => ∃ G', Ext G G' ∧ Heap P W G' σ' ∧ (∀ E A, Vars W G σ E A → Vars W G' σ' E A) ∧ Fits G' w (.node n) ∧ w.full = true ∧ ∀ m r, ¬ w.has m r := by
  unfold make Sat
  by_cases sl : σ.slot (σ.pick σ.time (n, j)) = some (n, j)
  case neg => simp [sl]
  simp only [sl, ite_true]
  generalize σ.pick σ.time (n, j) = o at *
  have g0 := hp.table _ _ _ _ sl c
  have lt := (gd.slots _ _ _ _ g0).1
  have lb := Nat.lt_of_lt_of_le lt gd.ngb
  let G' : Tys := fun p => if p = o then some (.slot n j t) else G p
  have here : G' o = some (.slot n j t) := by simp [G']
  have off : ∀ p, p ≠ o → G' p = G p := fun p h => by simp [G', h]
  have ex : Ext G G' := fun p U g => by
    by_cases q : p = o
    · subst q; rw [hp.old _ _ lb g] at g0; cases g0; exact here
    · rw [off _ q]; exact g
  let σ' : Mem := { σ with cell := fun p => if p = o then some (.pair (.kind n j) v) else σ.cell p, time := σ.time + 1 }
  have cell : σ'.cell o = some (.pair (.kind n j) v) := by simp [σ']
  have celf : ∀ p, p ≠ o → σ'.cell p = σ.cell p := fun p h => by simp [σ', h]
  have fits : Fits G' (.pair (.kind n j) v) (.slot n j t) := ⟨rfl, f.mono ex⟩
  have fl : (Val.pair (.kind n j) v).full = true := by simp [Val.full, full]
  have at_ : ∀ r, r.obj = o → SolidA W.G₀ r → Live G' σ' r := fun r q so => by
    obtain ⟨U, u, g, s, k⟩ := so
    rw [q, g0] at g; cases g
    exact ⟨_, _, u, by rw [q]; exact cell, by rw [q]; exact here, s, goes_solid fits fl k s⟩
  have live : ∀ r, Live G σ r → (r.obj = o → SolidA W.G₀ r) → Live G' σ' r := fun r l so => by
    by_cases q : r.obj = o
    · exact at_ r q (so q)
    · obtain ⟨v, U, u, e, g, k⟩ := l
      exact ⟨v, U, u, by rw [celf _ q]; exact e, ex _ _ g, k⟩
  have hp' : Heap P W G' σ' := by
    constructor
    · intro p w e
      by_cases q : p = o
      · subst q; rw [cell] at e; cases e; exact ⟨_, here, fits⟩
      · rw [celf _ q] at e; obtain ⟨U, g, f⟩ := hp.fits _ _ e; exact ⟨U, ex _ _ g, f.mono ex⟩
    · intro p l k; obtain ⟨U, g⟩ := hp.typed p l k; exact ⟨U, ex _ _ g⟩
    · intro p l
      have l : σ.next ≤ p := l
      have := hp.base
      have q : p ≠ o := by omega
      rw [celf _ q, off _ q]; exact hp.none p l
    · intro p U g l; exact ex _ _ (hp.ext _ _ g l)
    · intro p U l g
      by_cases q : p = o
      · subst q; rw [here] at g; cases g; exact g0
      · rw [off _ q] at g; exact hp.old _ _ l g
    · intro p U l g
      by_cases q : p = o
      · subst q; exact ⟨_, cell, fl⟩
      · rw [off _ q] at g; rw [celf _ q]; exact hp.stat _ _ l g
    · intro g Q e; exact ex _ _ (hp.glob g Q e)
    · intro p n' j' t' g
      by_cases q : p = o
      · subst q; exact lt
      · rw [off _ q] at g; exact hp.slots _ _ _ _ g
    · exact hp.table
    · exact hp.base
    · intro p l
      by_cases q : p = o
      · subst q; exact ⟨_, cell⟩
      · rw [celf _ q]; exact hp.live p l
    · intro p w k e
      by_cases q : p = o
      · subst q; rw [cell] at e; cases e; exact fl
      · rw [celf _ q] at e; exact hp.keep _ _ k e
    · intro p w m r l e k
      by_cases q : p = o
      · subst q; rw [cell] at e; cases e
        exact (gd.globs _ m r lt).2 (st m r (k.resolve_left id))
      · rw [celf _ q] at e; exact hp.ok _ _ _ _ l e k
    · intro r U k g
      by_cases q : r.obj = o
      · exact at_ r q (gd.solidK r k (by rw [q]; exact lt))
      · rw [off _ q] at g; exact live r (hp.valid r U k g) fun h => absurd h q
  refine ⟨G', ex, hp', fun E A vs => ?_, ⟨j, t, here⟩, rfl, fun _ _ => id⟩
  have own : ∀ {x p : Nat}, E[x]? = some p → p ≠ o := fun e => by have := own_new vs e; omega
  have near : ∀ m r, Held σ E A m r → r.obj = o → SolidA W.G₀ r := fun m r h q => by
    obtain ⟨rs, d⟩ := (h.near vs).2
    rcases dens_sees gd vs d with l | s
    · omega
    · exact s.elim (fun ⟨_, h⟩ => gd.solidK _ (gd.known _ _ _ h) (by rw [q]; exact lt)) (·.2)
  have held : ∀ m r, Held σ' E A m r → Held σ E A m r := by
    rintro m r ⟨x, t, rs, ls, p, w, a, e, k, h⟩
    rw [celf _ (own e)] at k
    exact ⟨x, t, rs, ls, p, w, a, e, k, h⟩
  refine ⟨vs.len, vs.inj, fun x u s a => ?_, fun b m r hb hr hu => ?_⟩
  · obtain ⟨p, w, e, b, g, k, h⟩ := vs.var x u s a
    refine ⟨p, w, e, b, ex _ _ g, by rw [celf _ (own e)]; exact k, ?_⟩
    cases s with
    | empty => trivial
    | gone => exact h
    | has rs ls =>
      exact ⟨h.1, fun m r q => ⟨(h.2 m r q).1.mono (fun _ _ => id) ex fun _ => id, live r (h.2 m r q).2.1 (near m r ⟨x, u, rs, ls, p, w, a, e, k, q⟩),
        (h.2 m r q).2.2.mono (fun _ _ => id) ex fun _ h _ => h⟩⟩
  · have hb := held _ _ hb
    obtain ⟨_, U, t, _, g, s, _⟩ := (hb.near vs).1
    exact vs.calm b m r hb (held _ _ hr) (hu.back ex ⟨U, g, s⟩)

theorem exp_sat {call : Nat → List Val → M Val} (hc : CallOk P call) (inp : Nat → Int) (gd : W.Good P) (hp : Heap P W G σ) (vs : Vars W G σ E A) (e : Exp)
    {g : Given} (h : exp true W.S P A e = some g) : Sat (eval inp call E e) σ (GivenOk P W E G g) := by
  cases e with
  | lit t n =>
    simp only [exp] at h
    split at h
    · split at h
      · simp at h; subst h; exact plain_given hp vs (.refl _) (by simpa [Fits]) rfl rfl
      · simp at h
    · split at h
      · simp at h; subst h; exact plain_given hp vs (.refl _) (by simpa [Fits]) rfl rfl
      · simp at h
    · simp at h
  | unit => simp [exp] at h; subst h; exact plain_given hp vs (.refl _) (by simp [Fits]) rfl rfl
  | ask t =>
    simp only [exp] at h
    split at h
    · simp at h; subst h
      exact plain_given (tick_ok hp) (tick_vs vs) (.refl _) (by simp [Fits, wrap_in]) rfl rfl
    · simp at h
  | start t =>
    simp only [exp] at h
    split at h
    · rename_i st
      simp at h; subst h
      have k := startV_ok (G := G) inp t σ.tick st
      exact .here (g := ⟨t, [], [], A⟩) (tick_ok hp) (tick_vs vs) k.1 k.2.1 (fun m r q => absurd q (k.2.2 m r)) (calm_taken vs (.refl _) fun m r q => absurd q (k.2.2 m r))
    · simp at h
  | op s b o x y =>
    simp only [exp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨t, tx, u, ty, h⟩ := h
    obtain ⟨rs, ls, ax⟩ := tyAt_has tx
    obtain ⟨rs', ls', ay⟩ := tyAt_has ty
    have res : g = ⟨if o.isCmp then .bool else .int s b, [], [], nums true A [x, y]⟩ ∧ (t = .bool ∨ ∃ s b, t = .int s b) ∧ (u = .bool ∨ ∃ s b, u = .int s b) := by
      split at h
      · rename_i c
        simp at h
        refine ⟨h.symm, .inr ⟨_, _, c.1⟩, ?_⟩
        rcases c.2 with c' | c'
        · exact .inr ⟨_, _, c'.trans c.1⟩
        · exact .inr ⟨_, _, c'.1⟩
      · split at h
        · rename_i c; simp at h; exact ⟨h.symm, .inl c.1, .inl c.2.1⟩
        · simp at h
    obtain ⟨rfl, it, iu⟩ := res
    refine sat_bind.2 ((num_sat hp vs ax it).mono fun m σ' k => ?_)
    obtain ⟨rfl, _⟩ := k
    refine sat_bind.2 ((num_sat hp vs ay iu).mono fun n σ' k => ?_)
    obtain ⟨rfl, _⟩ := k
    exact plain_given hp vs (nums_le ..) (eval_fits ..) rfl (bool_or ..)
  | conv t x =>
    simp only [exp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, tx, h⟩ := h
    obtain ⟨rs, ls, ax⟩ := tyAt_has tx
    have res : ∃ s b, t = .int s b ∧ g = ⟨t, [], [], nums true A [x]⟩ ∧ (u = .bool ∨ ∃ s b, u = .int s b) := by
      split at h
      · simp at h; exact ⟨_, _, rfl, h.symm, .inr ⟨_, _, rfl⟩⟩
      · simp at h; exact ⟨_, _, rfl, h.symm, .inl rfl⟩
      · simp at h
    obtain ⟨s, b, rfl, rfl, iu⟩ := res
    refine sat_bind.2 ((num_sat hp vs ax iu).mono fun m σ' k => ?_)
    obtain ⟨rfl, _⟩ := k
    exact plain_given hp vs (nums_le ..) (by simp [Fits, wrap_in]) rfl rfl
  | get p =>
    simp only [exp] at h
    split at h
    · rename_i x
      have := take_sat hp vs h
      unfold var at this
      show Sat (addr E (.var x) >>= load) σ _
      refine sat_bind.2 ?_
      cases e : E[x]? with
      | none => simp only [e] at this; exact this.elim
      | some o =>
        simp only [e] at this
        simp only [addr, e]
        refine sat_pure.2 ?_
        refine Sat.mono this fun v σ' k => ?_
        obtain ⟨rfl, a, b, c, d, le⟩ := k
        exact .here hp a b c (fun m r k => (d m r k).1) (calm_taken vs le fun m r k => (d m r k).2)
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨i, pi, rs, vo, h⟩ := h
      refine sat_bind.2 ((addr_sat gd hp vs _ i pi).mono fun a σ' k => ?_)
      obtain ⟨rfl, pl⟩ := k
      have cw : i.ty.copy = true ∨ i.w = true := by
        split at h
        · rename_i c; simp at c; exact .inl c
        · split at h
          · split at h
            · rename_i c; simp only [Bool.and_eq_true] at c; exact .inr c.1
            · simp at h
          · simp at h
      refine (value_sat gd hp vs pl vo cw).mono fun v σ' k => ?_
      obtain ⟨rfl, f, full, r⟩ := k
      have fin : ∀ {B : Ctx}, LeCtx A B → GivenOk P W E G ⟨i.ty, rs, if i.ty.plain then [] else loansAt A i.rs, B⟩ v σ' := fun le =>
        .here hp (vs.le le) f full (fun m q k => (r m q k).1) ((held_calm gd hp vs).mono fun m q k => k.elim (fun k => (r m q k).2) fun k => .inl ⟨m, id, k.le le⟩)
      split at h
      · simp at h; subst h; exact fin (place_le ..)
      · split at h
        · split at h
          · simp at h; subst h
            exact fin ((touch_le ..).trans (setSt_le _ _ _ fun _ _ _ => by trivial))
          · simp at h
        · simp at h
  | swap p x =>
    simp only [exp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨g1, t1, i, pi, rs, vo, h⟩ := h
    generalize hls : (if i.ty.plain then [] else loansAt g1.A i.rs) = ls at h
    split at h
    · simp at h
    rename_i nc
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨B, pu, h⟩ := h
    simp at h; subst h
    refine sat_bind.2 ((take_sat hp vs t1).mono fun v σ' k => ?_)
    obtain ⟨rfl, vs1, f, full, r, le⟩ := k
    have pl := addr_sat gd hp vs1 p i pi
    refine sat_bind.2 ((pl.and (isVar_sat vs1 p pi (pl.mono fun _ _ _ => trivial))).mono fun a σ' k => ?_)
    obtain ⟨⟨rfl, pl⟩, iv⟩ := k
    have iw : i.w = true := by
      cases k : i.w
      · simp [put, k] at pu
      · rfl
    refine sat_bind.2 ((value_sat gd hp vs1 pl vo (.inr iw)).mono fun old σ' k => ?_)
    obtain ⟨rfl, f', full', r'⟩ := k
    rw [hls] at r'
    have cal := calm_taken vs le fun m q k => (r m q k).2
    refine sat_bind.2 ((put_here gd hp vs1 (nums_le true p.nums _) pu pl iv f full (fun m q k => (r m q k).1) cal).mono fun _ σ' k => ?_)
    obtain ⟨hp', vs', live, sub⟩ := k
    have cls : ∀ m q, v.has m q → ∃ rs, W.dens E G rs m q := fun m q k => ⟨_, (r m q k).1.1⟩
    have or : ∀ m q, old.has m q → W.or (fun m q => v.has m q ∨ Held _ E g1.A m q) m q := fun m q k => (r' m q k).2.mono fun _ _ => .inr
    refine .here hp' vs' f' full' (fun m q k => ?_) ?_
    · obtain ⟨⟨n1, n2, n3⟩, _⟩ := r' m q k
      refine ⟨n1, live q n2 (unhurt gd hp vs1 cal cls pl.2.2.2.1 iw (or m q k) n3 (deep := true) fun l mem e => ?_), n3⟩
      cases z : meets true l.way i.way
      · rfl
      · refine absurd ?_ nc
        simp only [Bool.true_and, List.any_eq_true]
        exact ⟨l, mem, by simp [← e, z]⟩
    · refine (calm_or gd hp cal ?_).mono fun m q k => k.elim (or m q) fun k => .inl ⟨m, id, sub m q k⟩
      rintro m q (k | k)
      · obtain ⟨_, d⟩ := cls m q k; exact dens_sees gd vs1 d
      · obtain ⟨_, _, d⟩ := k.near vs1; exact dens_sees gd vs1 d
  | lend m p =>
    simp only [exp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨i, pi, h⟩ := h
    split at h
    · simp at h
    · rename_i c
      simp at h; subst h
      refine sat_bind.2 ((addr_sat gd hp vs p i pi).mono fun a σ' k => ?_)
      obtain ⟨rfl, pl⟩ := k
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at c
      exact lend_given gd hp vs (nums_le ..) pl c.2 fun q => by simpa [q] using c.1
  | cutA m p n lo hi =>
    simp only [exp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨i, pi, h⟩ := h
    split at h
    · simp at h
    rename_i c
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at c
    split at h
    · rename_i k t q
      split at h
      · rename_i c'
        simp at h; subst h
        obtain ⟨rfl, small⟩ := c'
        refine sat_bind.2 ((addr_sat gd hp vs p i pi).mono fun a σ' k => ?_)
        obtain ⟨rfl, pl⟩ := k
        refine sat_bind.2 ((isInt_sat hp vs c.1.2).mono fun l σ' k => ?_)
        obtain ⟨rfl, _⟩ := k
        refine sat_bind.2 ((isInt_sat hp vs c.2).mono fun u σ' k => ?_)
        obtain ⟨rfl, _⟩ := k
        have sb := fun j (l : j < k) => sub_elem t j k l
        have st := fun j (l : j < k) => still_elem t j k l
        rw [← q] at sb st
        exact cut_given gd hp vs (nums_le ..) pl (by rw [q]; rfl) (fun q => by simpa [q] using c.1.1.1) (Nat.le_refl _) small (fun j l => pl.2.2.1.step hp pl.1 (st j l) (sb j l))
          ((lends_or c.1.1.2).imp id fun s => ⟨s, fun j l => still_solid (st j l)⟩)
      · simp at h
    · simp at h
  | cutS m p lo hi =>
    simp only [exp, exp.sliceAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨i, ⟨j, pj, hi'⟩, h⟩ := h
    split at h
    · simp at h
    rename_i c
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at c
    split at hi'
    · rename_i m' t q
      simp only [Option.bind_eq_some_iff] at hi'
      obtain ⟨rs, co, hi'⟩ := hi'
      simp at hi' h; subst hi'; subst h
      refine sat_bind.2 ((addr_sat gd hp vs p j pj).mono fun a σ' k => ?_)
      obtain ⟨rfl, ty, d, lv, _⟩ := k
      refine sat_bind.2 ((load_sat gd hp vs ty lv d (by simp [q, Ty.plain]) co).mono fun v σ' k => ?_)
      obtain ⟨rfl, f, full, r⟩ := k
      refine sat_bind.2 ((isInt_sat hp vs c.1.2).mono fun l σ' k => ?_)
      obtain ⟨rfl, _⟩ := k
      refine sat_bind.2 ((isInt_sat hp vs c.2).mono fun u σ' k => ?_)
      obtain ⟨rfl, _⟩ := k
      rw [q] at f
      cases v <;> simp [Fits, Val.full] at f full
      · rename_i k' b n
        obtain ⟨rfl, U, g, q', s, k, it, nk, small⟩ := f
        refine slice_given gd hp vs (nums_le ..) g s it (fun q => by simpa [q] using c.1.1) nk small rfl fun j l => ?_
        have ty : Typed G (b.to (elem j)) t := ⟨U, g, by simp only [Addr.to, sub_append, s, Option.bind_some]; exact items_elem it (by omega)⟩
        obtain ⟨⟨d', lv', cv⟩, see⟩ := r _ _ ⟨rfl, j, l, rfl⟩
        exact ⟨.inr ⟨.inl (by simp), _, see, ⟨[], (to_nil _).symm⟩, fun _ => .refl ty, cv.mono (fun _ _ => id) (fun _ _ => id) fun _ m _ => List.mem_append_right _ m⟩, dens_ofPlace ty d', lv'⟩
      · simp only
        split
        · exact .here hp (vs.le (place_le ..)) (by simp [Fits]) rfl (by simp [Val.has]) (calm_taken vs (place_le ..) (by simp [Val.has]))
        · trivial
    · simp at hi'
  | cutL m p lo hi =>
    simp only [exp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨i, pi, h⟩ := h
    split at h
    · simp at h
    rename_i c
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at c
    split at h
    · rename_i k t q
      split at h
      · rename_i c'
        simp at h; subst h
        obtain ⟨small, le⟩ := c'
        refine sat_bind.2 ((addr_sat gd hp vs p i pi).mono fun a σ' z => ?_)
        obtain ⟨rfl, pl⟩ := z
        refine sat_bind.2 ((load_fill gd hp vs pl.1 pl.2.2.1 pl.2.1 c.2).mono fun v σ' z => ?_)
        obtain ⟨rfl, f, _, there⟩ := z
        refine sat_bind.2 ((isInt_sat hp vs c.1.1.2).mono fun l σ' z => ?_)
        obtain ⟨rfl, _⟩ := z
        refine sat_bind.2 ((isInt_sat hp vs c.1.2).mono fun u σ' z => ?_)
        obtain ⟨rfl, _⟩ := z
        rw [q] at f
        obtain ⟨n, r, ls, cn, el, _⟩ := list_ok f
        obtain ⟨V, cv, gv⟩ := there (by rw [q]; rfl)
        simp only [ls]
        refine cut_given gd hp vs (nums_le ..) pl (by rw [q]; rfl) (fun q => by simpa [q] using c.1.1.1) (by omega) (by omega) (list_live (q ▸ pl.1) cv gv el (by omega)) ?_
        refine (lends_or le).imp id fun s => ?_
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at s
        exact ⟨s.1, fun j l => by rw [q]; exact solid_elem s.2 (by omega)⟩
      · simp at h
    · simp at h
  | count p =>
    simp only [exp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨i, pi, h⟩ := h
    split at h
    · rename_i k t q
      split at h
      · rename_i c
        simp at h; subst h
        refine sat_bind.2 ((addr_sat gd hp vs p i pi).mono fun a σ' z => ?_)
        obtain ⟨rfl, pl⟩ := z
        refine sat_bind.2 ((load_fill gd hp vs pl.1 pl.2.2.1 pl.2.1 c.1).mono fun v σ' z => ?_)
        obtain ⟨rfl, f, _⟩ := z
        rw [q] at f
        obtain ⟨n, r, ls, cn, _⟩ := list_ok f
        simp only [ls]
        exact plain_given hp vs (place_le ..) (by have := c.2; simp [Fits, InRange, half]; simp only [sizeBits] at *; omega) rfl rfl
      · simp at h
    · simp at h
  | push p x =>
    simp only [exp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨g1, t1, i, pi, h⟩ := h
    split at h
    · simp at h
    rename_i fl
    split at h
    · rename_i k t q
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨B, pu, h⟩ := h
      simp at h; subst h
      refine sat_bind.2 ((take_sat hp vs t1).mono fun v σ' z => ?_)
      obtain ⟨rfl, vs1, fv, full, r, le⟩ := z
      refine sat_bind.2 ((addr_sat gd hp vs1 p i pi).mono fun a σ' z => ?_)
      obtain ⟨rfl, pl⟩ := z
      refine sat_bind.2 ((load_fill gd hp vs1 pl.1 pl.2.2.1 pl.2.1 (by simpa using fl)).mono fun l σ' z => ?_)
      obtain ⟨rfl, f, _, there⟩ := z
      obtain ⟨V, cv, gv⟩ := there (by rw [q]; rfl)
      rw [q] at f
      obtain ⟨c, n, ls, cn, _, _, tail⟩ := list_ok f
      simp only [ls]
      have cal := calm_taken vs le fun m q k => (r m q k).2
      obtain ⟨ty, d, _, bk, _⟩ := pl
      rw [q] at ty
      have gt : g1.ty = t := by
        by_cases z : g1.ty = t
        · exact z
        · simp [put, z] at pu
      cases n with
      | zero => exact plain_given hp vs1 ((nums_le ..).trans (put_le pu (by simp))) (by simp [Fits]) rfl rfl
      | succ n =>
        have sb : (Ty.list k t).sub (List.replicate c true) = some (.list (n + 1) t) := by
          have := list_skip t c k (by omega); rwa [show k - c = n + 1 by omega] at this
        have ty' := ty.to sb
        have lv' : Live G σ' (a.to (List.replicate c true)) := by
          obtain ⟨U, g, s⟩ := ty'
          exact ⟨V, U, _, cv, g, s, .inl ⟨_, by simp only [Addr.to, get_append, gv, Option.bind_some]; exact tail⟩⟩
        refine sat_bind.2 ((put_sat gd hp vs1 (nums_le true p.nums _) pu (fun n => ty.elim fun U s => ⟨U, _, s.1, s.2, n⟩) d bk ty' lv' (X := .pair v (.gap n t true))
          ⟨n, rfl, gt ▸ fv, rfl, rfl⟩ (by simp [Val.full, full]) (fun m r h => h.elim id False.elim) (by simp) fv full (fun m q k => (r m q k).1) cal).mono fun _ σ' z => ?_)
        obtain ⟨hp', vs', _⟩ := z
        exact plain_given hp' vs' (.refl _) (by simp [Fits]) rfl rfl
    · simp at h
  | last p =>
    simp only [exp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨i, pi, h⟩ := h
    split at h
    · simp at h
    rename_i c
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at c
    obtain ⟨iw, fl⟩ := c
    split at h
    · rename_i k t q
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨rs, vo, h⟩ := h
      generalize hls : (if t.plain then [] else loansAt A (ofPlace t i.rs)) = ls at h
      split at h
      · simp at h
      rename_i nc
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨B, pu, h⟩ := h
      simp at h; subst h
      refine sat_bind.2 ((addr_sat gd hp vs p i pi).mono fun a σ' z => ?_)
      obtain ⟨rfl, pl⟩ := z
      refine sat_bind.2 ((load_fill gd hp vs pl.1 pl.2.2.1 pl.2.1 fl).mono fun l σ' z => ?_)
      obtain ⟨rfl, f, fulll, there⟩ := z
      obtain ⟨V, cv, gv⟩ := there (by rw [q]; rfl)
      rw [q] at f
      obtain ⟨c, n, ls', cn, el, _, tail⟩ := list_ok f
      simp only [ls']
      cases c with
      | zero => trivial
      | succ c =>
        obtain ⟨y, gy, fy⟩ := el c (by omega)
        simp only [gy]
        have pe := pl.ent gd hp q (m := c) (by omega) cv gv gy
        have val := value_sat gd hp vs pe vo (.inr iw)
        have ly : y.full = true := get_full gy fulll
        simp only [Sat, load, Addr.to, cv, get_append, gv, Option.bind_some, gy, ly, ite_true] at val
        obtain ⟨_, _, _, r'⟩ := val
        rw [hls] at r'
        obtain ⟨ty, d, _, bk, _⟩ := pl
        have ty0 := ty
        rw [q] at ty
        have sb : (Ty.list k t).sub (List.replicate c true) = some (.list (n + 1) t) := by
          have := list_skip t c k (by omega); rwa [show k - c = n + 1 by omega] at this
        have ty' := ty.to sb
        have ge : ∃ z, l.get (List.replicate c true) = some z := by
          rw [← List.replicate_append_replicate (n := c) (m := 1), get_append] at tail
          cases e : l.get (List.replicate c true) with
          | none => simp [e] at tail
          | some z => exact ⟨z, rfl⟩
        obtain ⟨z, ge⟩ := ge
        have lv' : Live G σ' (a.to (List.replicate c true)) := by
          obtain ⟨U, g, s⟩ := ty'
          exact ⟨V, U, _, cv, g, s, .inl ⟨_, by simp only [Addr.to, get_append, gv, Option.bind_some]; exact ge⟩⟩
        have cal : Calm G fun m r => (Val.unit).has m r ∨ Held σ' E A m r := vs.calm.mono fun _ _ h => h.elim False.elim id
        refine sat_bind.2 ((put_sat gd hp vs (nums_le true p.nums _) pu (by simp [Ty.plain]) d bk ty' lv' (X := .gap (n + 1) t true)
          ⟨rfl, rfl⟩ rfl (fun m r h => h.elim) (by simp) (x := .unit) trivial rfl (fun m q k => k.elim) cal).mono fun _ σ' z => ?_)
        obtain ⟨hp', vs', live, sub⟩ := z
        have or : ∀ m q, y.has m q → W.or (fun m q => (Val.unit).has m q ∨ Held _ E A m q) m q := fun m q k => (r' m q k).2.mono fun _ _ => .inr
        refine .here hp' vs' fy ly (fun m q k => ?_) ?_
        · obtain ⟨⟨n1, n2, n3⟩, _⟩ := r' m q k
          refine ⟨n1, live q n2 (unhurt gd hp vs cal (fun _ _ k => k.elim) bk iw (or m q k) n3 (deep := true) fun l mem e => ?_), n3⟩
          cases z : meets true l.way i.way
          · rfl
          · refine absurd ?_ nc
            simp only [Bool.true_and, List.any_eq_true]
            exact ⟨l, mem, by simp [← e, z]⟩
        · refine (calm_or gd hp cal ?_).mono fun m q k => k.elim (or m q) fun k => .inl ⟨m, id, sub m q k⟩
          rintro m q (k | k)
          · exact k.elim
          · obtain ⟨_, _, d⟩ := k.near vs; exact dens_sees gd vs d
    · simp at h
  | len p =>
    simp only [exp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨i, pi, h⟩ := h
    split at h
    · rename_i m t q
      split at h
      · rename_i fl
        simp at h; subst h
        refine sat_bind.2 ((addr_sat gd hp vs p i pi).mono fun a σ' k => ?_)
        obtain ⟨rfl, ty, d, lv, _⟩ := k
        refine sat_bind.2 ((load_fill gd hp vs ty lv d fl).mono fun v σ' k => ?_)
        obtain ⟨rfl, f, full, _⟩ := k
        rw [q] at f
        cases v <;> simp [Fits, Val.full] at f full
        · rename_i b n
          obtain ⟨_, U, g, q, s, k, it, nk, small⟩ := f
          exact plain_given hp vs (place_le ..) (by simp [Fits, InRange, half]; have := small; simp only [sizeBits] at *; omega) rfl rfl
        · exact plain_given hp vs (place_le ..) (by simp [Fits, InRange, half, sizeBits]) rfl rfl
      · simp at h
    · simp at h
  | mk x y =>
    simp only [exp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, h⟩ := h
    simp at h; subst h
    refine sat_bind.2 ((take_sat hp vs ha).mono fun v σ' k => ?_)
    obtain ⟨rfl, vs1, f1, l1, r1, le1⟩ := k
    refine sat_bind.2 ((take_sat hp vs1 hb).mono fun w σ' k => ?_)
    obtain ⟨rfl, vs2, f2, l2, r2, le2⟩ := k
    have f : Fits G (.pair v w) (.pair a.ty b.ty) := ⟨f1, f2⟩
    refine .here hp vs2 f (by simp [Val.full, l1, l2]) (fun m r q => near_ofVal f q ?_) (calm_taken vs (le1.trans le2) fun m r q => q.elim (fun q => (r1 m r q).2) fun q => (r2 m r q).2.le le1)
    rcases q with q | q
    · obtain ⟨⟨n1, n2, n3⟩, _⟩ := r1 m r q
      exact ⟨dens_append.2 (.inl n1), n2, n3.mono (fun _ _ => id) (fun _ _ => id) fun _ h _ => List.mem_append_left _ h⟩
    · obtain ⟨⟨n1, n2, n3⟩, _⟩ := r2 m r q
      exact ⟨dens_append.2 (.inr n1), n2, n3.mono (fun _ _ => id) (fun _ _ => id) fun _ h _ => List.mem_append_right _ h⟩
  | inj t j x =>
    simp only [exp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, h⟩ := h
    split at h
    · rename_i vt
      simp at h; subst h
      refine sat_bind.2 ((take_sat hp vs ha).mono fun v σ' k => ?_)
      obtain ⟨rfl, vs1, f1, l1, r1, le1⟩ := k
      obtain ⟨f, l, sub⟩ := inj_ok vt f1 l1
      exact .here hp vs1 f l (fun m r q => near_ofVal f q (r1 m r (sub m r q)).1) (calm_taken vs le1 fun m r q => (r1 m r (sub m r q)).2)
    · simp at h
  | call f xs =>
    simp only [exp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨F, hf, ⟨l, B⟩, ht, h⟩ := h
    refine sat_bind.2 ((takes_sat hp xs A l B vs ht).mono fun ws σ' k => ?_)
    obtain ⟨rfl, vs1, ps, le, hw⟩ := k
    exact call_sat hc gd hp vs le hf ps hw h
  | new n j x =>
    simp only [exp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨g', tk, t, ct, h⟩ := h
    split at h
    · rename_i k
      simp at h; subst h
      obtain ⟨rfl, k⟩ := k
      refine sat_bind.2 ((take_sat hp vs tk).mono fun v σ' z => ?_)
      obtain ⟨rfl, vs', f, full, nr, _⟩ := z
      refine (make_sat gd hp ct f full fun m r q => ?_).mono fun w σ' z => ?_
      · rcases k with k | k
        · exact absurd q (f.plain k)
        · obtain ⟨⟨root, mem, b, _⟩, _⟩ := (nr m r q).1
          have : root.at_ = .stat := by simpa using List.all_eq_true.1 k root mem
          rw [this] at b; exact b
      · obtain ⟨G', ex, hp', vs1, fw, lw, no⟩ := z
        have vs1 := vs1 _ _ vs'
        exact ⟨G', ex, hp', vs1, fw, lw, fun m r q => absurd q (no m r), calm_taken vs1 (.refl _) fun m r q => absurd q (no m r)⟩
    · simp at h
  | same x y =>
    simp only [exp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨t, tx, u, ty, h⟩ := h
    obtain ⟨rs, ls, ax⟩ := tyAt_has tx
    obtain ⟨rs', ls', ay⟩ := tyAt_has ty
    split at h
    · split at h
      · simp at h; subst h
        refine sat_bind.2 ((var_sat hp vs ax (by simp)).mono fun v σ' k => ?_)
        obtain ⟨rfl, f, l, _⟩ := k
        refine sat_bind.2 ((var_sat hp vs ay (by simp)).mono fun w σ' k => ?_)
        obtain ⟨rfl, f', l', _⟩ := k
        cases v <;> simp [Fits, Val.full] at f l
        cases w <;> simp [Fits, Val.full] at f' l'
        exact plain_given hp vs (nums_le ..) (by simp only [Fits]; split <;> simp) rfl rfl
      · simp at h
    · simp at h

end KuCore
