import KuCore.Places
/-! # Writing: what holds before holds afterwards -/
namespace KuCore
variable {W : World} {E : Env} {G : Tys} {P : Prog} {σ : Mem} {A : Ctx}

theorem Sat.and {m : M α} {σ : Mem} {Q R : α → Mem → Prop} (h : Sat m σ Q) (k : Sat m σ R) : Sat m σ fun a σ' => Q a σ' ∧ R a σ' := by
  unfold Sat at *
  split <;> simp_all

/-- A value that fits is put there. -/
def putIn (σ : Mem) (o : Nat) (w : Val) : Mem := { σ with cell := fun p => if p = o then some w else σ.cell p }

theorem store_sat (hp : Heap W G σ) {a : Addr} {t : Ty} {x v : Val} (ty : Typed G a t) (e : σ.cell a.obj = some v) (fx : Fits G x t) (full : x.full = true)
    (ok : a.obj < W.base → ∀ m r, x.has m r → W.ok a.obj m r) :
    Sat (store a x) σ fun _ σ' => ∃ w, σ' = putIn σ a.obj w ∧ Heap W G (putIn σ a.obj w) ∧ (∀ m r, w.has m r → v.has m r ∨ x.has m r) ∧ (v.full = true → w.full = true)
      ∧ (a.way = [] → w = x) := by
  obtain ⟨U, g, f⟩ := hp.fits _ _ e
  obtain ⟨U', g', s⟩ := ty
  rw [g] at g'; cases g'
  obtain ⟨y, gy, fy⟩ := f.get s
  obtain ⟨w, sw, fw, hw, lw⟩ := Fits.set fx f s
  simp only [Sat, store, e, gy, sw, fy.like fx, ite_true]
  refine ⟨w, rfl, ?_, hw, fun h => lw h full, fun h => ?_⟩
  · constructor
    · intro o u h
      simp only [putIn] at h
      split at h
      · rename_i q; subst q; cases h; exact ⟨U, g, fw⟩
      · exact hp.fits _ _ h
    · exact hp.typed
    · intro o h
      refine ⟨(hp.none o h).1, ?_⟩
      simp only [putIn]
      split
      · rename_i q; subst q; rw [(hp.none _ h).1] at g; simp at g
      · exact (hp.none o h).2
    · exact hp.ext
    · exact hp.base
    · intro o h
      simp only [putIn]
      split
      · exact ⟨w, rfl⟩
      · exact hp.live o h
    · intro o u h h'
      simp only [putIn] at h'
      split at h'
      · rename_i q; subst q; cases h'; exact lw (hp.keep _ _ h e) full
      · exact hp.keep _ _ h h'
    · intro o u m r h h' h''
      simp only [putIn] at h'
      split at h'
      · rename_i q; subst q; cases h'
        rcases hw m r h'' with k | k
        · exact hp.ok _ _ _ _ h e k
        · exact ok h m r k
      · exact hp.ok _ _ _ _ h h' h''
  · rw [h] at sw; simp [Val.set] at sw; exact sw.symm

theorem getElem?_addTo {rs : List Root} {ls : List Loan} {to : List Root} {A : Ctx} {y : Nat} {t : Ty} {s : St} (h : (addTo rs ls to A)[y]? = some (t, s)) :
    ∃ s', A[y]? = some (t, s') ∧ ((∃ qs ks qs' ks', s' = .has qs ks ∧ s = .has qs' ks' ∧ (∀ r, r ∈ qs → r ∈ qs') ∧ (⟨.loc y, true⟩ ∈ to → ∀ r, r ∈ rs → r ∈ qs'))
      ∨ s = s' ∧ ∀ qs ks, s' ≠ .has qs ks) := by
  simp only [addTo, List.getElem?_mapIdx, Option.map_eq_some_iff] at h
  obtain ⟨⟨t', s'⟩, m, e⟩ := h
  simp at e; obtain ⟨rfl, rfl⟩ := e
  refine ⟨s', m, ?_⟩
  cases s' with
  | has qs ks =>
    left
    dsimp only
    split
    · refine ⟨qs, ks, _, _, rfl, rfl, fun r h => List.mem_append_left _ h, fun _ r h => ?_⟩
      by_cases k : r ∈ qs
      · exact List.mem_append_left _ k
      · exact List.mem_append_right _ (List.mem_filter.2 ⟨h, by simpa using k⟩)
    · rename_i n
      exact ⟨qs, ks, _, _, rfl, rfl, fun _ => id, fun k => absurd k (by simpa using n)⟩
  | _ => right; simp

/-- What may be kept where the root leads is allowed there. -/
theorem canKeep_ok {stores : Nat → Bool} (gd : W.Good P) (hp : Heap W G σ) (hS : W.S = stores) {rs : List Root} {r : Root} {m : Bool} {a b : Addr} (rd : r.deep = true)
    (k : canKeep stores rs r = true) (at_ : W.at_ E r.at_ true a) (nl : ∀ x, r.at_ ≠ .loc x) (old : a.obj < W.base) (dp : DeepA G a) (d : W.dens E G rs m b) : W.ok a.obj m b := by
  obtain ⟨s, mem, b', f⟩ := d
  have dp' : DeepA W.G₀ a := by
    obtain ⟨U, t, g, s, p⟩ := dp
    obtain ⟨V, g', s'⟩ := Typed.old gd hp old (t := t) ⟨U, g, s⟩
    exact ⟨V, t, g', s', p⟩
  have both : ∀ p, r.at_ = .par p ∨ r.at_ = .past p → W.ok a.obj m b := by
    intro p q
    have at' : W.D p true a ∨ W.B p true a := by rcases q with q | q <;> simp [q, World.at_] at at_ <;> simp [at_]
    have k' : stores p = true ∧ ∀ s, s ∈ rs → s.at_ = .past p ∨ s = ⟨.stat, false⟩ := by
      rcases q with q | q <;> simpa [canKeep, rd, q] using k
    refine gd.stores p a m b (hS ▸ k'.1) at' dp' ?_
    rcases k'.2 s mem with e | e
    · rw [e] at b'; exact .inl b'
    · subst e
      have lt : b.obj < W.ng := b'
      exact .inr ⟨lt, (f rfl).elim (fun f => .inr (f.old gd hp (Nat.lt_of_lt_of_le lt gd.ngb))) fun f => .inl f.2⟩
  cases q : r.at_ with
  | loc x => exact absurd q (nl x)
  | par p => exact both p (.inl q)
  | past p => exact both p (.inr q)
  | stat =>
    simp only [canKeep, rd, q, Bool.not_true, Bool.false_or, List.all_eq_true, beq_iff_eq] at k
    rw [q] at at_; rw [k s mem] at b'
    exact (gd.globs _ _ _ at_).2 b'

/-- A root that leads to something with references by a way that can be written is a deep one. -/
theorem root_deep {r : Root} {a : Addr} (k : W.root E G r true a) (n : ¬ FlatA G a) : r.deep = true := by
  cases q : r.deep
  · rcases k.2 q with f | ⟨_, f⟩
    · exact absurd f n
    · simp at f
  · rfl

theorem Vars.put (vs : Vars W G σ E A) {o : Nat} {w : Val} {B : Ctx} (len : A.length = B.length)
    (h : ∀ (y : Nat) (t : Ty) (s : St), B[y]? = some (t, s) → ∃ s', A[y]? = some (t, s') ∧ (E[y]? ≠ some o → LeSt s' s)
      ∧ (E[y]? = some o → ∀ v, σ.cell o = some v → G o = some t → W.stOk E G v s' → W.stOk E G w s)) : Vars W G (putIn σ o w) E B where
  len := vs.len.trans len
  inj := vs.inj
  var y t s m := by
    obtain ⟨s', m', k, l⟩ := h y t s m
    obtain ⟨o', v, e, b, g, c, q⟩ := vs.var y t s' m'
    by_cases x : o' = o
    · subst x
      exact ⟨o', w, e, b, g, by simp [putIn], l e v c g q⟩
    · refine ⟨o', v, e, b, g, by simp [putIn, x, c], q.le (k ?_)⟩
      intro h; rw [e] at h; cases h; exact x rfl

theorem put_sat (gd : W.Good P) (hp : Heap W G σ) (vs : Vars W G σ E A) {strict deep : Bool} {i : PI} {p : Place} {g : Given} {a : Addr} {x : Val} {B : Ctx}
    (h : put strict W.S A i p g deep = some B) (ty : Typed G a i.ty) (d : W.dens E G i.rs i.w a) (isVar : ∀ y, p = .var y → E[y]? = some a.obj ∧ a.way = [])
    (fx : Fits G x g.ty) (full : x.full = true) (rx : ∀ m r, x.has m r → W.dens E G g.rs m r) :
    Sat (store a x) σ fun _ σ' => Heap W G σ' ∧ Vars W G σ' E B := by
  unfold put at h
  split at h
  · simp at h
  rename_i c
  have te : g.ty = i.ty := by
    by_cases k : g.ty = i.ty
    · exact k
    · simp [k] at c
  have wt : i.w = true := by
    cases k : i.w
    · simp [k] at c
    · rfl
  rw [wt] at d
  rw [te] at fx
  have le : LeCtx A (forget (touch strict A i.x i.way true deep) i.x i.way) := (touch_le ..).trans (forget_le ..)
  obtain ⟨v, e⟩ := dens_live gd hp vs d
  dsimp only at h
  split at h
  · -- a variable as a whole
    rename_i y
    obtain ⟨ey, aw⟩ := isVar y rfl
    have vs1 := vs.le le
    generalize forget (touch strict A i.x i.way true deep) i.x i.way = A1 at *
    have ylt : y < A1.length := by have := (List.getElem?_eq_some_iff.1 ey).1; have := vs1.len; omega
    obtain ⟨o, v', e', bo, _, c', _⟩ := vs1.var y A1[y].1 A1[y].2 (by simp [ylt])
    rw [ey] at e'; cases e'
    refine (store_sat hp ty e fx full (fun l => absurd l (by omega))).mono fun _ σ' ⟨w, e1, hp', _, _, wx⟩ => ?_
    subst e1; rw [wx aw] at hp' ⊢
    refine ⟨hp', vs1.put (by simp at h; subst h; simp [setSt]; split <;> simp) fun z t s m => ?_⟩
    simp only [Option.some.injEq] at h; subst h
    have q : A1[y]? = some (A1[y].1, A1[y].2) := by simp [ylt]
    simp only [setSt, q] at m
    by_cases yz : y = z
    · subst yz
      simp [ylt] at m
      obtain ⟨m1, m2⟩ := m
      refine ⟨A1[y].2, by simp [ylt, ← m1], fun n => absurd ey n, fun _ _ _ _ _ => ?_⟩
      rw [← m2]; exact ⟨full, rx⟩
    · rw [List.getElem?_set_ne yz] at m
      exact ⟨s, m, fun _ => .refl s, fun n => absurd (vs.inj _ _ _ ey n) yz⟩
  · -- a part of something, or behind a reference
    have okc : g.ty.plain = true ∨ i.rs.all (canKeep W.S g.rs) = true := by
      split at h
      · exact .inl ‹_›
      · split at h
        · exact .inr ‹_›
        · simp at h
    have okW : a.obj < W.base → ∀ m r, x.has m r → W.ok a.obj m r := by
      intro l m' r k
      rcases okc with pl | ck
      · exact absurd k (fx.plain (te ▸ pl))
      · have np : i.ty.plain = false := by
          cases q : i.ty.plain
          · rfl
          · exact absurd k (fx.plain q)
        obtain ⟨q, m, at_⟩ := d
        have rd := root_deep at_ (not_flat_deep ty np)
        replace at_ := at_.1
        refine canKeep_ok gd hp rfl rd (List.all_eq_true.1 ck q m) at_ ?_ l ?_ (rx m' r k)
        · intro y z
          rw [z] at at_
          have at' : E[y]? = some a.obj := at_
          have ylt : y < A.length := by have := (List.getElem?_eq_some_iff.1 at').1; have := vs.len; omega
          obtain ⟨o, v', e', bo, _⟩ := vs.var y A[y].1 A[y].2 (by simp [ylt])
          rw [at'] at e'; cases e'; omega
        · obtain ⟨U, b, c⟩ := ty; exact ⟨U, _, b, c, np⟩
    refine (store_sat hp ty e fx full okW).mono fun _ σ' ⟨w, e1, hp', hw, lw, _⟩ => ?_
    subst e1
    refine ⟨hp', ?_⟩
    by_cases pl : g.ty.plain = true
    · simp only [pl, ite_true, Option.some.injEq] at h; subst h
      refine vs.put le.1 fun y t s m => ?_
      obtain ⟨s', m', l⟩ := le.2 y t s m
      refine ⟨s', m', fun _ => l, fun _ u eu _ k => World.stOk.le ?_ l⟩
      rw [e] at eu; cases eu
      have same : ∀ m r, w.has m r → v.has m r := fun m r k => (hw m r k).elim id fun k => absurd k (fx.plain (te ▸ pl))
      cases s' with
      | empty => trivial
      | gone => exact lw k
      | has => exact ⟨lw k.1, fun m r q => k.2 m r (same m r q)⟩
    · have ck := okc.resolve_left pl
      simp only [pl, ck, ite_true] at h
      simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at h; subst h
      have vs1 := vs.le le
      generalize forget (touch strict A i.x i.way true deep) i.x i.way = A1 at *
      refine vs1.put (by simp [addTo]) fun y t s m => ?_
      obtain ⟨s', m', l⟩ := (addTo_le _ _ _ _).2 y t s m
      obtain ⟨s'', m'', q⟩ := getElem?_addTo m
      rw [m'] at m''; cases m''
      refine ⟨s', m', fun _ => l, fun ey u eu _ k => ?_⟩
      rw [e] at eu; cases eu
      rcases q with ⟨qs, ks, qs', ks', rfl, rfl, q1, q2⟩ | ⟨rfl, q⟩
      · refine ⟨lw k.1, fun md r z => ?_⟩
        rcases hw md r z with z | z
        · exact World.dens.mono (fun _ _ => id) (fun _ _ => id) q1 (k.2 md r z)
        · refine World.dens.mono (fun _ _ => id) (fun _ _ => id) (q2 ?_) (rx md r z)
          have np : i.ty.plain = false := by rw [← te]; simpa using pl
          obtain ⟨q, mem, at_⟩ := d
          have rd := root_deep at_ (not_flat_deep ty np)
          replace at_ := at_.1
          obtain ⟨o, _, e', bo, _⟩ := vs1.var y t _ m'
          rw [ey] at e'; cases e'
          obtain ⟨z, zd⟩ := q
          simp only at rd; subst rd
          cases z with
          | loc y' => have := vs.inj _ _ _ at_ ey; subst this; exact mem
          | par p => have := Good.obj (a := a) gd (.inl at_); omega
          | past p => have := Good.obj (a := a) gd (.inr at_); omega
          | stat => have : a.obj < W.ng := at_; have := gd.ngb; omega
      · cases s with
        | empty => trivial
        | gone => exact lw k
        | has qs ks => exact absurd rfl (q qs ks)

end KuCore
