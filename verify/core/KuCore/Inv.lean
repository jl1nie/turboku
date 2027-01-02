import KuCore.Values
/-! # What holds while a function runs

A call has a *world*: the objects that were there before it, and for each parameter two sets of references: where it leads (`D`), and
what lies behind that (`B`), each with whether it can be written by that way. The world is chosen by who calls. Of the caller nothing else is said: no list of what the function does. -/
namespace KuCore

structure World where
  /-- how many global variables -/
  ng : Nat
  /-- the objects before the call are those below -/
  base : Nat
  G₀ : Tys
  D : Nat → Bool → Addr → Prop
  B : Nat → Bool → Addr → Prop
  /-- this reference may be in this object -/
  ok : Nat → Bool → Addr → Prop
  /-- these have a value as a whole -/
  keep : Nat → Prop
  /-- these are there -/
  live : Nat → Prop
  /-- references can be put where the parameter leads -/
  S : Nat → Bool

/-- It leads to something with references in it. -/
def DeepA (G : Tys) (a : Addr) : Prop := ∃ U t, G a.obj = some U ∧ U.sub a.way = some t ∧ t.plain = false

/-- It leads to something. -/
def Typed (G : Tys) (a : Addr) (t : Ty) : Prop := ∃ U, G a.obj = some U ∧ U.sub a.way = some t

/-- It leads to a global variable, and nobody writes references by way of it. -/
def Stays (ng : Nat) (G : Tys) (m : Bool) (a : Addr) : Prop := a.obj < ng ∧ (m = false ∨ FlatA G a)

structure World.Good (W : World) (P : Prog) : Prop where
  ng : W.ng = P.globs.length
  ngb : W.ng ≤ W.base
  glob : ∀ g Q, P.globs[g]? = some Q → W.G₀ g = some Q.ty
  typed : ∀ o, o < W.base → ∃ U, W.G₀ o = some U
  none : ∀ o, W.base ≤ o → W.G₀ o = none
  old : ∀ p m a, W.D p m a ∨ W.B p m a → W.keep a.obj
  keep : ∀ o, W.keep o → W.live o
  live : ∀ o, W.live o → o < W.base
  stat : ∀ o, o < W.ng → W.keep o
  /-- a part of what the parameter leads to is that, too -/
  extD : ∀ p m a w t, W.D p m a → Typed W.G₀ (a.to w) t → W.D p m (a.to w)
  extB : ∀ p m a w t, W.B p m a → Typed W.G₀ (a.to w) t → W.B p m (a.to w)
  /-- what can be written can be read only, too -/
  downD : ∀ p m a, W.D p m a → W.D p false a
  downB : ∀ p m a, W.B p m a → W.B p false a
  /-- what lies there lies behind it -/
  closed : ∀ p w a m r, W.D p w a ∨ W.B p w a → DeepA W.G₀ a → W.ok a.obj m r → W.B p (w && m) r ∨ Stays W.ng W.G₀ (w && m) r
  /-- what lies behind it can be put there, and what stays anyway -/
  stores : ∀ p a m r, W.S p = true → W.D p true a ∨ W.B p true a → DeepA W.G₀ a → W.B p m r ∨ Stays W.ng W.G₀ m r → W.ok a.obj m r
  globs : ∀ o m r, o < W.ng → (W.ok o m r ↔ r.obj < W.ng)

/-- The memory is right, as far as it was there before. -/
structure Heap (W : World) (G : Tys) (σ : Mem) : Prop where
  fits : ∀ o v, σ.cell o = some v → ∃ U, G o = some U ∧ Fits G v U
  typed : ∀ o, o < σ.next → ∃ U, G o = some U
  none : ∀ o, σ.next ≤ o → G o = none ∧ σ.cell o = none
  ext : ∀ o U, W.G₀ o = some U → G o = some U
  base : W.base ≤ σ.next
  live : ∀ o, W.live o → ∃ v, σ.cell o = some v
  keep : ∀ o v, W.keep o → σ.cell o = some v → v.full = true
  ok : ∀ o v m r, o < W.base → σ.cell o = some v → v.has m r → W.ok o m r

/-! ## Where a reference leads -/

def World.at_ (W : World) (E : Env) (r : At) (m : Bool) (a : Addr) : Prop :=
  match r with
  | .loc x => E[x]? = some a.obj
  | .par p => W.D p m a
  | .past p => W.B p m a
  | .stat => a.obj < W.ng

def World.root (W : World) (E : Env) (G : Tys) (r : Root) (m : Bool) (a : Addr) : Prop :=
  W.at_ E r.at_ m a ∧ (r.deep = false → FlatA G a ∨ r.at_ = .stat ∧ m = false)

/-- One of the roots leads there; `m`: by a way that can be written. -/
def World.dens (W : World) (E : Env) (G : Tys) (rs : List Root) (m : Bool) (a : Addr) : Prop := ∃ r, r ∈ rs ∧ W.root E G r m a

/-- The value is what is known of the variable. -/
def World.stOk (W : World) (E : Env) (G : Tys) (v : Val) : St → Prop
  | .empty => True
  | .gone => v.full = true
  | .has rs _ => v.full = true ∧ ∀ m r, v.has m r → W.dens E G rs m r

structure Vars (W : World) (G : Tys) (σ : Mem) (E : Env) (A : Ctx) : Prop where
  len : E.length = A.length
  inj : ∀ (x y o : Nat), E[x]? = some o → E[y]? = some o → x = y
  var : ∀ (x : Nat) (t : Ty) (s : St), A[x]? = some (t, s) → ∃ o v, E[x]? = some o ∧ W.base ≤ o ∧ G o = some t ∧ σ.cell o = some v ∧ W.stOk E G v s

/-! ## They hold on -/

abbrev Ext (G G' : Tys) : Prop := ∀ o U, G o = some U → G' o = some U

theorem World.dens.mono {W : World} {E E' : Env} {G G' : Tys} {rs rs' : List Root} {m : Bool} {a : Addr} (hE : ∀ (x o : Nat), E[x]? = some o → E'[x]? = some o) (hG : Ext G G')
    (hr : ∀ r, r ∈ rs → r ∈ rs') : W.dens E G rs m a → W.dens E' G' rs' m a := by
  rintro ⟨r, m, k, d⟩
  refine ⟨r, hr r m, ?_, fun h => (d h).imp (·.mono hG) id⟩
  unfold World.at_ at *
  split at k <;> simp_all

/-- What the second says is no more than what the first says. -/
def LeSt : St → St → Prop
  | _, .empty => True
  | .empty, _ => False
  | _, .gone => True
  | .gone, _ => False
  | .has a _, .has b _ => ∀ r, r ∈ a → r ∈ b

theorem LeSt.refl : ∀ s, LeSt s s
  | .empty => trivial
  | .gone => trivial
  | .has _ _ => fun _ h => h

theorem LeSt.trans : ∀ {a b c : St}, LeSt a b → LeSt b c → LeSt a c
  | a, b, .empty, _, _ => by cases a <;> trivial
  | a, .empty, .gone, _, h => h.elim
  | a, .empty, .has .., _, h => h.elim
  | .empty, .gone, .gone, h, _ => h
  | .gone, .gone, .gone, _, _ => trivial
  | .has .., .gone, .gone, _, _ => trivial
  | _, .gone, .has .., _, h => h.elim
  | .empty, .has .., .gone, h, _ => h
  | .gone, .has .., .gone, _, _ => trivial
  | .has .., .has .., .gone, _, _ => trivial
  | .empty, .has .., .has .., h, _ => h
  | .gone, .has .., .has .., h, _ => h
  | .has .., .has .., .has .., h, k => fun r m => k r (h r m)

theorem World.stOk.le {W : World} {E : Env} {G : Tys} {v : Val} {s s' : St} (h : W.stOk E G v s) (l : LeSt s s') : W.stOk E G v s' := by
  cases s' with
  | empty => trivial
  | gone =>
    cases s with
    | empty => exact l.elim
    | gone => exact h
    | has => exact h.1
  | has rs' ls' =>
    cases s with
    | has rs ls => exact ⟨h.1, fun m r k => World.dens.mono (fun _ _ => id) (fun _ _ => id) l (h.2 m r k)⟩
    | _ => exact l.elim

/-- The second context knows no more than the first, variable by variable. -/
def LeCtx (A B : Ctx) : Prop := A.length = B.length ∧ ∀ (x : Nat) (t : Ty) (s : St), B[x]? = some (t, s) → ∃ s', A[x]? = some (t, s') ∧ LeSt s' s

theorem LeCtx.refl (A : Ctx) : LeCtx A A := ⟨rfl, fun _ _ s h => ⟨s, h, .refl s⟩⟩

theorem LeCtx.trans {A B C : Ctx} (h : LeCtx A B) (k : LeCtx B C) : LeCtx A C :=
  ⟨h.1.trans k.1, fun x t s m => by
    obtain ⟨s', m', l⟩ := k.2 x t s m
    obtain ⟨s'', m'', l'⟩ := h.2 x t s' m'
    exact ⟨s'', m'', l'.trans l⟩⟩

theorem Vars.le {W : World} {G : Tys} {σ : Mem} {E : Env} {A B : Ctx} (h : Vars W G σ E A) (l : LeCtx A B) : Vars W G σ E B where
  len := h.len.trans l.1
  inj := h.inj
  var x t s m := by
    obtain ⟨s', m', k⟩ := l.2 x t s m
    obtain ⟨o, v, a, b, c, d, e⟩ := h.var x t s' m'
    exact ⟨o, v, a, b, c, d, e.le k⟩

/-- A map that changes only what is known. -/
theorem LeCtx.map (A : Ctx) (f : Ty × St → St) (h : ∀ (x : Nat) (t : Ty) (s : St), A[x]? = some (t, s) → LeSt s (f (t, s))) : LeCtx A (A.map fun p => (p.1, f p)) := by
  refine ⟨by simp, fun x t s m => ?_⟩
  simp only [List.getElem?_map, Option.map_eq_some_iff] at m
  obtain ⟨⟨t', s'⟩, m, e⟩ := m
  simp at e; obtain ⟨rfl, rfl⟩ := e
  exact ⟨s', m, h x _ _ m⟩

theorem LeSt.gone_of_has {rs ls} : LeSt (.has rs ls) .gone := trivial

theorem touch_le (strict : Bool) (A : Ctx) (x : Option Nat) (way : List Step) (w deep : Bool) : LeCtx A (touch strict A x way w deep) := by
  refine LeCtx.map A _ fun x t s _ => ?_
  cases s with
  | has rs ls => dsimp only; split
                 · trivial
                 · exact LeSt.refl _
  | _ => exact LeSt.refl _

theorem forget_le (A : Ctx) (x : Option Nat) (way : List Step) : LeCtx A (forget A x way) := by
  refine LeCtx.map A _ fun x t s _ => ?_
  cases s with
  | has rs ls => exact fun _ h => h
  | _ => exact LeSt.refl _

theorem nums_le (strict : Bool) (xs : List Nat) : ∀ A : Ctx, LeCtx A (nums strict A xs) := by
  induction xs with
  | nil => exact LeCtx.refl
  | cons x xs ih => intro A; simp only [nums, List.foldl_cons]; exact (touch_le ..).trans (ih _)

theorem addTo_le (rs : List Root) (ls : List Loan) (to : List Root) (A : Ctx) : LeCtx A (addTo rs ls to A) := by
  refine ⟨by simp [addTo], fun x t s m => ?_⟩
  simp only [addTo, List.getElem?_mapIdx, Option.map_eq_some_iff] at m
  obtain ⟨⟨t', s'⟩, m, e⟩ := m
  simp at e; obtain ⟨rfl, rfl⟩ := e
  refine ⟨s', m, ?_⟩
  cases s' with
  | has qs ks => dsimp only; split
                 · exact fun r h => List.mem_append_left _ h
                 · exact LeSt.refl _
  | _ => exact LeSt.refl _

theorem setSt_le (A : Ctx) (x : Nat) (s : St) (h : ∀ t s', A[x]? = some (t, s') → LeSt s' s) : LeCtx A (setSt A x s) := by
  unfold setSt
  split
  · rename_i t s' e
    refine ⟨by simp, fun y u q m => ?_⟩
    by_cases k : x = y
    · subst k
      have : x < A.length := (List.getElem?_eq_some_iff.1 e).1
      simp [this] at m
      obtain ⟨rfl, rfl⟩ := m
      exact ⟨s', e, h _ _ e⟩
    · rw [List.getElem?_set_ne k] at m; exact ⟨q, m, .refl q⟩
  · exact .refl A

/-! ## Roots -/

variable {W : World} {E : Env} {G : Tys}

theorem dens_flat {rs : List Root} {m : Bool} {a : Addr} (h : W.dens E G rs m a) (f : FlatA G a) : W.dens E G (flat rs) m a := by
  obtain ⟨r, mem, k, _⟩ := h
  exact ⟨{ r with deep := false }, List.mem_map.2 ⟨r, mem, rfl⟩, k, fun _ => .inl f⟩

theorem dens_ofVal {t : Ty} {v : Val} {rs : List Root} {m : Bool} {r : Addr} (f : Fits G v t) (h : v.has m r) (d : W.dens E G rs m r) : W.dens E G (ofVal t rs) m r := by
  unfold ofVal
  split
  · exact absurd h (f.plain ‹_›)
  · split
    · rename_i _ n; exact dens_flat d (f.flat (by simpa using n) h)
    · split
      · exact d
      · rename_i n
        obtain ⟨q, mem, k, l⟩ := d
        refine ⟨_, List.mem_map.2 ⟨q, mem, rfl⟩, ?_⟩
        split
        · rename_i e
          simp only [beq_iff_eq] at e; rw [e] at k
          exact ⟨k, fun _ => (f.calm (by simpa using n) h).elim (fun x => .inr ⟨rfl, x⟩) .inl⟩
        · exact ⟨k, l⟩

theorem not_flat_deep {a : Addr} {t : Ty} (h : Typed G a t) (p : t.plain = false) : ¬ FlatA G a := by
  rintro ⟨U, u, b, c, d⟩
  obtain ⟨V, b', c'⟩ := h
  rw [b] at b'; cases b'; rw [c] at c'; cases c'; simp [p] at d

theorem dens_ofPlace {t : Ty} {rs : List Root} {m : Bool} {a : Addr} (h : Typed G a t) (d : W.dens E G rs m a) : W.dens E G (ofPlace t rs) m a := by
  unfold ofPlace
  split
  · obtain ⟨U, b, c⟩ := h; exact dens_flat d ⟨U, t, b, c, ‹_›⟩
  · rename_i n
    obtain ⟨r, mem, k, f⟩ := d
    refine ⟨r, List.mem_filter.2 ⟨mem, ?_⟩, k, f⟩
    cases e : r.deep
    · rcases f e with f | ⟨f, _⟩
      · exact absurd f (not_flat_deep h (by simpa using n))
      · simp [f]
    · rfl

theorem dens_append {rs qs : List Root} {m : Bool} {a : Addr} : W.dens E G (rs ++ qs) m a ↔ W.dens E G rs m a ∨ W.dens E G qs m a := by
  simp only [World.dens, List.mem_append]
  constructor
  · rintro ⟨r, mem | mem, k⟩
    · exact .inl ⟨r, mem, k⟩
    · exact .inr ⟨r, mem, k⟩
  · rintro (⟨r, mem, k⟩ | ⟨r, mem, k⟩)
    · exact ⟨r, .inl mem, k⟩
    · exact ⟨r, .inr mem, k⟩

theorem Typed.to {a : Addr} {t u : Ty} {w : List Bool} (h : Typed G a t) (k : t.sub w = some u) : Typed G (a.to w) u := by
  obtain ⟨U, b, c⟩ := h
  exact ⟨U, b, by simp [Addr.to, sub_append, c, k]⟩

theorem FlatA.to {a : Addr} {t u : Ty} {w : List Bool} (f : FlatA G a) (h : Typed G a t) (k : t.sub w = some u) : FlatA G (a.to w) := by
  obtain ⟨U, b, c⟩ := h
  obtain ⟨V, v, b', c', d⟩ := f
  rw [b] at b'; cases b'; rw [c] at c'; cases c'
  exact ⟨U, u, b, by simp [Addr.to, sub_append, c, k], sub_plain k d⟩

variable {P : Prog} {σ : Mem}

theorem Typed.old {a : Addr} {t : Ty} (gd : W.Good P) (hp : Heap W G σ) (o : a.obj < W.base) (h : Typed G a t) : Typed W.G₀ a t := by
  obtain ⟨U, b, c⟩ := h
  obtain ⟨V, d⟩ := gd.typed _ o
  have := hp.ext _ _ d
  rw [b] at this; cases this
  exact ⟨_, d, c⟩

theorem FlatA.old {a : Addr} (gd : W.Good P) (hp : Heap W G σ) (o : a.obj < W.base) (h : FlatA G a) : FlatA W.G₀ a := by
  obtain ⟨U, t, b, c, d⟩ := h
  obtain ⟨V, b', c'⟩ := Typed.old gd hp o (t := t) ⟨U, b, c⟩
  exact ⟨V, t, b', c', d⟩

theorem Good.obj (gd : W.Good P) {p : Nat} {m : Bool} {a : Addr} (h : W.D p m a ∨ W.B p m a) : a.obj < W.base := gd.live _ (gd.keep _ (gd.old _ _ _ h))

/-- What can be written can be read only, too. -/
theorem dens_down (gd : W.Good P) {rs : List Root} {m : Bool} (w : Bool) {a : Addr} (d : W.dens E G rs m a) : W.dens E G rs (w && m) a := by
  cases w with
  | true => simpa using d
  | false =>
    obtain ⟨r, mem, b, f⟩ := d
    refine ⟨r, mem, ?_, fun e => (f e).imp id fun x => ⟨x.1, by simp⟩⟩
    unfold World.at_ at *
    split at b
    · exact b
    · exact gd.downD _ _ _ b
    · exact gd.downB _ _ _ b
    · exact b

/-- A part of where the roots lead: there they lead too. -/
theorem dens_to (gd : W.Good P) (hp : Heap W G σ) {rs : List Root} {m : Bool} {a : Addr} {t u : Ty} {w : List Bool} (h : Typed G a t) (k : t.sub w = some u) (d : W.dens E G rs m a) :
    W.dens E G rs m (a.to w) := by
  obtain ⟨r, mem, b, f⟩ := d
  refine ⟨r, mem, ?_, fun e => (f e).imp (·.to h k) id⟩
  have ty := h.to k
  unfold World.at_ at *
  split at b
  · exact b
  · exact gd.extD _ _ _ _ _ b (ty.old gd hp (Good.obj (a := a) gd (.inl b)))
  · exact gd.extB _ _ _ _ _ b (ty.old gd hp (Good.obj (a := a) gd (.inr b)))
  · exact b

/-- Where roots lead there is something. -/
theorem dens_live (gd : W.Good P) (hp : Heap W G σ) {A : Ctx} (vs : Vars W G σ E A) {rs : List Root} {m : Bool} {a : Addr} (d : W.dens E G rs m a) : ∃ v, σ.cell a.obj = some v := by
  obtain ⟨r, m, b, f⟩ := d
  unfold World.at_ at b
  split at b
  · rename_i x _
    obtain ⟨l, _⟩ := List.getElem?_eq_some_iff.1 b
    have l' : x < A.length := vs.len ▸ l
    obtain ⟨o, v, e, _, _, c, _⟩ := vs.var x A[x].1 A[x].2 (by simp [l'])
    rw [b] at e; cases e; exact ⟨v, c⟩
  · exact hp.live _ (gd.keep _ (gd.old _ _ _ (.inl b)))
  · exact hp.live _ (gd.keep _ (gd.old _ _ _ (.inr b)))
  · exact hp.live _ (gd.keep _ (gd.stat _ b))

end KuCore
