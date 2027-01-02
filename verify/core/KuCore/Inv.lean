import KuCore.Values
/-! # What holds while a function runs

A call has a *world*: the objects that were there before it, and for each parameter two sets of references: where it leads (`D`), and
what lies behind that (`B`), each with whether it can be written by that way. The world is chosen by who calls. Of the caller nothing else is said: no list of what the function does. -/
namespace KuCore
set_option linter.unusedSectionVars false
variable [Sigs]

structure World where
  /-- how many global variables and places for nodes: these objects are there as long as the program runs -/
  ng : Nat
  /-- the objects before the call are those below -/
  base : Nat
  /-- their types; of a place for a node also when there was none yet -/
  G₀ : Tys
  D : Nat → Bool → Addr → Prop
  B : Nat → Bool → Addr → Prop
  /-- this reference may be in this object -/
  ok : Nat → Bool → Addr → Prop
  /-- these have a value as a whole -/
  keep : Nat → Prop
  /-- variables of somebody who called that nobody has to clean up: that stays so -/
  bare : Nat → Prop
  /-- these are there -/
  live : Nat → Prop
  /-- references can be put where the parameter leads -/
  S : Nat → Bool
  /-- whoever called still looks there: no other variant may be put where that matters -/
  K : Addr → Prop

/-- It leads to something with references in it. -/
def DeepA (G : Tys) (a : Addr) : Prop := ∃ U t, G a.obj = some U ∧ U.sub a.way = some t ∧ t.plain = false

/-- It leads to something. -/
def Typed (G : Tys) (a : Addr) (t : Ty) : Prop := ∃ U, G a.obj = some U ∧ U.sub a.way = some t

/-- On the way there is no enum that matters. -/
def SolidA (G : Tys) (a : Addr) : Prop := ∃ U t, G a.obj = some U ∧ U.sub a.way = some t ∧ U.solid a.way = true

/-- It leads to a global variable, and nobody writes references by way of it. -/
def Stays (ng : Nat) (G : Tys) (m : Bool) (a : Addr) : Prop := (a.obj < ng ∧ SolidA G a) ∧ (m = false ∨ FlatA G a)

/-- `c` is a part of what `a` leads to, and no enum that matters is between them. -/
def Part (G : Tys) (a c : Addr) : Prop := ∃ w U t u, c = a.to w ∧ G a.obj = some U ∧ U.sub a.way = some t ∧ t.solid w = true ∧ t.sub w = some u

/-- A value put where `b` leads can put another variant there than the one that `r` leads into. -/
def Hurts (G : Tys) (b r : Addr) : Prop := ∃ w U t u, r = b.to w ∧ G b.obj = some U ∧ U.sub b.way = some t ∧ t.sub w = some u ∧ t.solid w = false

/-- Nobody who can write by one of these ways can take away what another one leads into. -/
def Calm (G : Tys) (S : Bool → Addr → Prop) : Prop := ∀ b m r, S true b → S m r → ¬ Hurts G b r

/-- One can look there: the variants on the way are those that are there, or all is integers. -/
def Live (G : Tys) (σ : Mem) (r : Addr) : Prop := ∃ v U t, σ.cell r.obj = some v ∧ G r.obj = some U ∧ U.sub r.way = some t ∧ v.goes r.way

/-- The way of a loan begins the way in the object: `U` is the type of that. -/
def Pre : Ty → List Step → List Bool → Prop
  | _, [], _ => True
  | .pair a _, .fld false :: l, false :: w => Pre a l w
  | .pair _ b, .fld true :: l, true :: w => Pre b l w
  | .own _ t, .fld true :: l, true :: w => Pre t l w
  | .arr _ t, .elem :: l, w | .list _ t, .elem :: l, w => ∃ i w', w = elem i ++ w' ∧ Pre t l w'
  | _, _, _ => False

/-- What lies behind `c`, as far as one gets: what may be in the object that it leads to, and so on. `w`: whether `c` can be written. -/
inductive Behind (G : Tys) (ok : Nat → Bool → Addr → Prop) (w : Bool) (c : Addr) : Bool → Addr → Prop
  | here {m r} : DeepA G c → ok c.obj m r → Behind G ok w c (w && m) r
  | more {k a m r} : Behind G ok w c k a → DeepA G a → ok a.obj m r → Behind G ok w c (k && m) r
  | part {m r z} : Behind G ok w c m r → Part G r z → Behind G ok w c m z
  | down {r} : Behind G ok w c true r → Behind G ok w c false r

/-- All that lies behind `c`, and what stays anyway, can be put there, and where that can be written. -/
def World.Free (W : World) (c : Addr) : Prop := ∀ a m r, a = c ∨ Behind W.G₀ W.ok true c true a → DeepA W.G₀ a →
  Behind W.G₀ W.ok true c m r ∨ Stays W.ng W.G₀ m r → W.ok a.obj m r

structure World.Good (W : World) (P : Prog) : Prop where
  /-- what is meant by a signature is what the program says -/
  sigs : ∀ f t n, Sigs.ok f t n → P.fits f t n = true
  made : ∀ f t n, P.fits f t n = true → Sigs.ok f t n
  ng : P.globs.length ≤ W.ng
  ngb : W.ng ≤ W.base
  glob : ∀ g Q, P.globs[g]? = some Q → W.G₀ g = some Q.ty
  typed : ∀ o, o < W.base → ∃ U, W.G₀ o = some U
  none : ∀ o, W.base ≤ o → W.G₀ o = none
  old : ∀ p m a, W.D p m a ∨ W.B p m a → W.keep a.obj ∨ a.obj < W.ng
  keep : ∀ o, W.keep o → W.live o
  live : ∀ o, W.live o → o < W.base
  slots : ∀ o n j t, W.G₀ o = some (.slot n j t) → o < W.ng ∧ P.content n j = some t
  bare : ∀ o, W.bare o → W.ng ≤ o ∧ o < W.base
  away : ∀ o, W.keep o → ¬ W.bare o
  /-- a part of what the parameter leads to is that, too -/
  extD : ∀ p m a c, W.D p m a → Part W.G₀ a c → W.D p m c
  extB : ∀ p m a c, W.B p m a → Part W.G₀ a c → W.B p m c
  /-- what can be written can be read only, too -/
  downD : ∀ p m a, W.D p m a → W.D p false a
  downB : ∀ p m a, W.B p m a → W.B p false a
  /-- what lies there lies behind it -/
  closed : ∀ p w a m r, W.D p w a ∨ W.B p w a → DeepA W.G₀ a → W.ok a.obj m r → W.B p (w && m) r ∨ Stays W.ng W.G₀ (w && m) r
  /-- what lies behind it can be put there, and what stays anyway -/
  stores : ∀ p a m r, W.S p = true → W.D p true a ∨ W.B p true a → DeepA W.G₀ a → W.B p m r ∨ Stays W.ng W.G₀ m r → W.ok a.obj m r
  /-- and for each reference by itself: of a closure it is not known which of its variables has it -/
  free : ∀ p c, W.D p true c → W.Free c
  globs : ∀ o m r, o < W.ng → (W.ok o m r ↔ r.obj < W.ng ∧ SolidA W.G₀ r)
  /-- nobody takes away what the parameters lead into, or what the caller still looks at -/
  known : ∀ p m a, W.D p m a ∨ W.B p m a → W.K a
  oldK : ∀ a, W.K a → a.obj < W.base
  solidK : ∀ a, W.K a → a.obj < W.ng → SolidA W.G₀ a
  apart : ∀ p b r, W.D p true b ∨ W.B p true b → W.K r → ¬ Hurts W.G₀ b r

/-- The memory is right, as far as it was there before. -/
structure Heap (P : Prog) (W : World) (G : Tys) (σ : Mem) : Prop where
  fits : ∀ o v, σ.cell o = some v → ∃ U, G o = some U ∧ Fits G v U
  typed : ∀ o, o < σ.next → W.ng ≤ o → ∃ U, G o = some U
  none : ∀ o, σ.next ≤ o → G o = none ∧ σ.cell o = none
  ext : ∀ o U, W.G₀ o = some U → W.ng ≤ o → G o = some U
  old : ∀ o U, o < W.base → G o = some U → W.G₀ o = some U
  /-- a global variable, or a node that was made: it is there, and has a value as a whole -/
  stat : ∀ o U, o < W.ng → G o = some U → ∃ v, σ.cell o = some v ∧ v.full = true
  glob : ∀ (g : Nat) (Q : Glob), P.globs[g]? = some Q → G g = some Q.ty
  /-- only the places for nodes have such a type -/
  slots : ∀ o n j t, G o = some (.slot n j t) → o < W.ng
  /-- what the machine takes for the place of a node is one -/
  table : ∀ o n j t, σ.slot o = some (n, j) → P.content n j = some t → W.G₀ o = some (.slot n j t)
  base : W.base ≤ σ.next
  live : ∀ o, W.live o → ∃ v, σ.cell o = some v
  keep : ∀ o v, W.keep o → σ.cell o = some v → v.full = true
  bare : ∀ o v, W.bare o → σ.cell o = some v → v.owns = false
  ok : ∀ o v m r, o < W.base → σ.cell o = some v → v.has m r → W.ok o m r
  valid : ∀ r U, W.K r → G r.obj = some U → Live G σ r

/-- What is known of a type was known before. -/
structure Old (W : World) (G : Tys) : Prop where
  old : ∀ o U, o < W.base → G o = some U → W.G₀ o = some U

theorem Heap.toOld {P : Prog} {W : World} {G : Tys} {σ : Mem} (hp : Heap P W G σ) : Old W G := ⟨hp.old⟩
instance {P : Prog} {W : World} {G : Tys} {σ : Mem} : CoeOut (Heap P W G σ) (Old W G) := ⟨Heap.toOld⟩

/-! ## What lies behind a reference -/

theorem Behind.deep {G : Tys} {ok : Nat → Bool → Addr → Prop} {w m : Bool} {c r : Addr} (h : Behind G ok w c m r) : DeepA G c := by
  induction h with
  | here d _ => exact d
  | more _ _ _ ih => exact ih
  | part _ _ ih => exact ih
  | down _ ih => exact ih

theorem Behind.calm {G : Tys} {ok : Nat → Bool → Addr → Prop} {m : Bool} {c r : Addr} (h : Behind G ok false c m r) : m = false := by
  induction h with
  | here _ _ => rfl
  | more _ _ _ ih => simp [ih]
  | part _ _ ih => exact ih
  | down _ _ => rfl

/-- It is within whatever is closed. -/
theorem Behind.within {G : Tys} {ok : Nat → Bool → Addr → Prop} {w : Bool} {c : Addr} {Y : Bool → Addr → Prop} (first : ∀ m r, ok c.obj m r → DeepA G c → Y (w && m) r)
    (next : ∀ k a m r, Y k a → DeepA G a → ok a.obj m r → Y (k && m) r) (part : ∀ m r z, Y m r → Part G r z → Y m z) (down : ∀ r, Y true r → Y false r) {m : Bool} {r : Addr}
    (h : Behind G ok w c m r) : Y m r := by
  induction h with
  | here d k => exact first _ _ k d
  | more _ d k ih => exact next _ _ _ _ ih d k
  | part _ p ih => exact part _ _ _ ih p
  | down _ ih => exact down _ ih

theorem Behind.le {G : Tys} {ok : Nat → Bool → Addr → Prop} {w m k : Bool} {c r : Addr} (h : Behind G ok w c k r) (l : m = true → k = true) : Behind G ok w c m r := by
  cases m with
  | true => rw [l rfl] at h; exact h
  | false => cases k with
    | true => exact .down h
    | false => exact h

/-- What lies behind a part of something lies behind that, and what lies behind a slice lies behind each of its elements. -/
theorem Behind.of {G : Tys} {ok : Nat → Bool → Addr → Prop} {w m : Bool} {c a r : Addr} (h : Behind G ok w a m r) (o : a.obj = c.obj) (d : DeepA G c) : Behind G ok w c m r :=
  h.within (Y := Behind G ok w c) (fun _ _ k _ => .here d (o ▸ k)) (fun _ _ _ _ y d k => .more y d k) (fun _ _ _ y p => .part y p) fun _ y => .down y

theorem Part.deep {G : Tys} {c a : Addr} (p : Part G c a) (d : DeepA G a) : DeepA G c := by
  obtain ⟨w, U, t, u, rfl, g, s, _, e⟩ := p
  obtain ⟨U', t', g', s', pl⟩ := d
  simp only [Addr.to] at g' s'
  rw [g] at g'; cases g'
  have : t' = u := by
    have : U.sub (c.way ++ w) = some u := by rw [sub_append, s]; exact e
    rw [this] at s'; cases s'; rfl
  subst this
  refine ⟨U, t, g, s, ?_⟩
  cases q : t.plain with
  | false => rfl
  | true => rw [sub_plain e q] at pl; exact absurd pl (by simp)

theorem World.Free.part {W : World} {c a : Addr} (h : W.Free c) (p : Part W.G₀ c a) : W.Free a := by
  have o : a.obj = c.obj := by obtain ⟨_, _, _, _, rfl, _⟩ := p; rfl
  intro b m r hb db k
  have dc : DeepA W.G₀ c := hb.elim (fun e => p.deep (e ▸ db)) fun h => p.deep h.deep
  have k' : Behind W.G₀ W.ok true c m r ∨ Stays W.ng W.G₀ m r := k.imp (fun k => k.of o dc) id
  rcases hb with e | hb
  · rw [e, o]; exact h c m r (.inl rfl) dc k'
  · exact h b m r (.inr (hb.of o dc)) db k'

/-! ## Where a reference leads -/

def World.at_ (W : World) (E : Env) (r : At) (m : Bool) (a : Addr) : Prop :=
  match r with
  | .loc x => E[x]? = some a.obj
  | .par p => W.D p m a
  | .past p => W.B p m a
  | .stat => a.obj < W.ng ∧ SolidA W.G₀ a

def World.root (W : World) (E : Env) (G : Tys) (r : Root) (m : Bool) (a : Addr) : Prop :=
  W.at_ E r.at_ m a ∧ (r.deep = false → FlatA G a ∨ r.at_ = .stat ∧ m = false) ∧ (r.w = false → m = true → FlatA G a)

/-- One of the roots leads there; `m`: by a way that can be written. -/
def World.dens (W : World) (E : Env) (G : Tys) (rs : List Root) (m : Bool) (a : Addr) : Prop := ∃ r, r ∈ rs ∧ W.root E G r m a

/-- Where a place may be that has this root: in something that one of the roots leads to. What is between does not matter, so it is less
than what is known of a reference. -/
def World.lie (W : World) (E : Env) (r : At) (m : Bool) (a : Addr) : Prop :=
  match r with
  | .loc x => E[x]? = some a.obj
  | .par p => ∃ c w, W.D p m c ∧ a = c.to w
  | .past p => ∃ c w, W.B p m c ∧ a = c.to w
  | .stat => a.obj < W.ng

def World.lies (W : World) (E : Env) (G : Tys) (rs : List Root) (m : Bool) (a : Addr) : Prop :=
  ∃ r, r ∈ rs ∧ W.lie E r.at_ m a ∧ (r.deep = false → FlatA G a ∨ r.at_ = .stat ∧ m = false) ∧ (r.w = false → m = true → FlatA G a)

/-- A reference to something in a variable of this function is there by one of the loans. -/
def Cover (W : World) (E : Env) (G : Tys) (ls : List Loan) (m : Bool) (r : Addr) : Prop :=
  W.base ≤ r.obj → ∃ l U, l ∈ ls ∧ E[l.x]? = some r.obj ∧ (m = true → l.m = true) ∧ G r.obj = some U ∧ Pre U l.way r.way

/-- What is known of a reference that can be used. -/
def World.near (W : World) (E : Env) (G : Tys) (σ : Mem) (rs : List Root) (ls : List Loan) (m : Bool) (r : Addr) : Prop :=
  W.dens E G rs m r ∧ Live G σ r ∧ Cover W E G ls m r

/-- The value is what is known of the variable. -/
def World.stOk (W : World) (E : Env) (G : Tys) (σ : Mem) (v : Val) : St → Prop
  | .empty => True
  | .gone => v.full = true
  | .has rs ls => v.full = true ∧ ∀ m r, v.has m r → W.near E G σ rs ls m r

/-- A variable that can be used has this reference. -/
def Held (σ : Mem) (E : Env) (A : Ctx) (m : Bool) (r : Addr) : Prop :=
  ∃ (x : Nat) (t : Ty) (rs : List Root) (ls : List Loan) (o : Nat) (v : Val), A[x]? = some (t, .has rs ls) ∧ E[x]? = some o ∧ σ.cell o = some v ∧ v.has m r

structure Vars (W : World) (G : Tys) (σ : Mem) (E : Env) (A : Ctx) : Prop where
  len : E.length = A.length
  inj : ∀ (x y o : Nat), E[x]? = some o → E[y]? = some o → x = y
  var : ∀ (x : Nat) (t : Ty) (s : St), A[x]? = some (t, s) → ∃ o v, E[x]? = some o ∧ W.base ≤ o ∧ G o = some t ∧ σ.cell o = some v ∧ W.stOk E G σ v s
  /-- what had an owner there has another one now -/
  done : ∀ (x : Nat) (t : Ty) (o : Nat) (v : Val), A[x]? = some (t, .empty) → t.owns = true → E[x]? = some o → σ.cell o = some v → v.owns = false
  calm : Calm G (Held σ E A)

/-! ## They hold on -/

abbrev Ext (G G' : Tys) : Prop := ∀ o U, G o = some U → G' o = some U

theorem World.dens.mono {W : World} {E E' : Env} {G G' : Tys} {rs rs' : List Root} {m : Bool} {a : Addr} (hE : ∀ (x o : Nat), E[x]? = some o → E'[x]? = some o) (hG : Ext G G')
    (hr : ∀ r, r ∈ rs → r ∈ rs') : W.dens E G rs m a → W.dens E' G' rs' m a := by
  rintro ⟨r, m, k, d⟩
  refine ⟨r, hr r m, ?_, fun h => (d.1 h).imp (·.mono hG) id, fun h e => (d.2 h e).mono hG⟩
  unfold World.at_ at *
  split at k <;> simp_all

/-- What the second says is no more than what the first says. -/
def LeSt : St → St → Prop
  | _, .empty => True
  | .empty, _ => False
  | _, .gone => True
  | .gone, _ => False
  | .has a k, .has b l => (∀ r, r ∈ a → r ∈ b) ∧ ∀ q, q ∈ k → q.way.contains .deref = false → q ∈ l

theorem LeSt.refl : ∀ s, LeSt s s
  | .empty => trivial
  | .gone => trivial
  | .has _ _ => ⟨fun _ h => h, fun _ h _ => h⟩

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
  | .has .., .has .., .has .., h, k => ⟨fun r m => k.1 r (h.1 r m), fun q m n => k.2 q (h.2 q m n) n⟩

/-- A loan of a way with a reference on it says nothing of a variable. -/
theorem Pre.flat {U : Ty} {l : List Step} {w : List Bool} (h : Pre U l w) : l.contains .deref = false := by
  fun_induction Pre U l w
  · rfl
  · rename_i ih; simpa using ih h
  · rename_i ih; simpa using ih h
  · rename_i ih; simpa using ih h
  · rename_i ih; obtain ⟨_, _, _, h⟩ := h; simpa using ih _ h
  · rename_i ih; obtain ⟨_, _, _, h⟩ := h; simpa using ih _ h
  · exact h.elim

theorem Cover.mono {W : World} {E E' : Env} {G G' : Tys} {ls ls' : List Loan} {m : Bool} {r : Addr} (hE : ∀ (x o : Nat), E[x]? = some o → E'[x]? = some o) (hG : Ext G G')
    (hl : ∀ q, q ∈ ls → q.way.contains .deref = false → q ∈ ls') (h : Cover W E G ls m r) : Cover W E' G' ls' m r := fun o => by
  obtain ⟨l, U, mem, e, lm, g, p⟩ := h o
  exact ⟨l, U, hl l mem p.flat, hE _ _ e, lm, hG _ _ g, p⟩

theorem Live.mono {G G' : Tys} {σ : Mem} {r : Addr} (hG : Ext G G') (h : Live G σ r) : Live G' σ r := by
  obtain ⟨v, U, t, a, b, c⟩ := h; exact ⟨v, U, t, a, hG _ _ b, c⟩

theorem Calm.mono {G : Tys} {S T : Bool → Addr → Prop} (h : Calm G S) (k : ∀ m r, T m r → S m r) : Calm G T := fun b m r x y => h b m r (k _ _ x) (k _ _ y)

theorem World.stOk.le {W : World} {E : Env} {G : Tys} {σ : Mem} {v : Val} {s s' : St} (h : W.stOk E G σ v s) (l : LeSt s s') : W.stOk E G σ v s' := by
  cases s' with
  | empty => trivial
  | gone =>
    cases s with
    | empty => exact l.elim
    | gone => exact h
    | has => exact h.1
  | has rs' ls' =>
    cases s with
    | has rs ls => exact ⟨h.1, fun m r k => ⟨World.dens.mono (fun _ _ => id) (fun _ _ => id) l.1 (h.2 m r k).1, (h.2 m r k).2.1, (h.2 m r k).2.2.mono (fun _ _ => id) (fun _ _ => id) l.2⟩⟩
    | _ => exact l.elim

/-- The second context knows no more than the first, variable by variable. -/
def LeCtx (A B : Ctx) : Prop := A.length = B.length ∧ ∀ (x : Nat) (t : Ty) (s : St), B[x]? = some (t, s) → ∃ s', A[x]? = some (t, s') ∧ LeSt s' s ∧ (t.owns = true → s = .empty → s' = .empty)

theorem LeCtx.refl (A : Ctx) : LeCtx A A := ⟨rfl, fun _ _ s h => ⟨s, h, .refl s, fun _ => id⟩⟩

theorem LeCtx.trans {A B C : Ctx} (h : LeCtx A B) (k : LeCtx B C) : LeCtx A C :=
  ⟨h.1.trans k.1, fun x t s m => by
    obtain ⟨s', m', l, o⟩ := k.2 x t s m
    obtain ⟨s'', m'', l', o'⟩ := h.2 x t s' m'
    exact ⟨s'', m'', l'.trans l, fun z e => o' z (o z e)⟩⟩

theorem Held.le {σ : Mem} {E : Env} {A B : Ctx} (l : LeCtx A B) {m : Bool} {r : Addr} (h : Held σ E B m r) : Held σ E A m r := by
  obtain ⟨x, t, rs, ls, o, v, a, b⟩ := h
  obtain ⟨s', a', k, _⟩ := l.2 x t _ a
  cases s' with
  | has rs' ls' => exact ⟨x, t, rs', ls', o, v, a', b⟩
  | _ => exact k.elim

theorem Vars.le {W : World} {G : Tys} {σ : Mem} {E : Env} {A B : Ctx} (h : Vars W G σ E A) (l : LeCtx A B) : Vars W G σ E B where
  len := h.len.trans l.1
  inj := h.inj
  var x t s m := by
    obtain ⟨s', m', k, _⟩ := l.2 x t s m
    obtain ⟨o, v, a, b, c, d, e⟩ := h.var x t s' m'
    exact ⟨o, v, a, b, c, d, e.le k⟩
  done x t o v m z e c := by
    obtain ⟨s', m', _, k⟩ := l.2 x t _ m
    rw [k z rfl] at m'
    exact h.done x t o v m' z e c
  calm := h.calm.mono fun _ _ => Held.le l

/-- A map that changes only what is known. -/
theorem LeCtx.map (A : Ctx) (f : Ty × St → St) (h : ∀ (x : Nat) (t : Ty) (s : St), A[x]? = some (t, s) → LeSt s (f (t, s)) ∧ (f (t, s) = .empty → s = .empty)) : LeCtx A (A.map fun p => (p.1, f p)) := by
  refine ⟨by simp, fun x t s m => ?_⟩
  simp only [List.getElem?_map, Option.map_eq_some_iff] at m
  obtain ⟨⟨t', s'⟩, m, e⟩ := m
  simp at e; obtain ⟨rfl, rfl⟩ := e
  exact ⟨s', m, (h x _ _ m).1, fun _ => (h x _ _ m).2⟩

theorem LeSt.gone_of_has {rs ls} : LeSt (.has rs ls) .gone := trivial

theorem touch_le (strict : Bool) (A : Ctx) (x : Option Nat) (way : List Step) (w deep : Bool) : LeCtx A (touch strict A x way w deep) := by
  refine LeCtx.map A _ fun x t s _ => ?_
  cases s with
  | has rs ls => dsimp only; split
                 · exact ⟨trivial, by simp⟩
                 · exact ⟨LeSt.refl _, id⟩
  | _ => exact ⟨LeSt.refl _, id⟩

theorem forget_le (A : Ctx) (x : Option Nat) (way : List Step) : LeCtx A (forget A x way) := by
  refine LeCtx.map A _ fun x t s _ => ?_
  cases s with
  | has rs ls =>
    refine ⟨⟨fun _ h => h, fun q h n => ?_⟩, by simp⟩
    unfold over; split
    · exact h
    · refine List.mem_filter.2 ⟨h, ?_⟩
      have : (q.way.drop way.length).contains .deref = false := by
        simp only [List.contains_eq_mem, decide_eq_false_iff_not] at n ⊢
        exact fun h => n (List.mem_of_mem_drop h)
      simp only [this, Bool.and_false, Bool.not_false]
  | _ => exact ⟨LeSt.refl _, id⟩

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
                 · exact ⟨⟨fun r h => List.mem_append_left _ h, fun r h _ => List.mem_append_left _ h⟩, by simp⟩
                 · exact ⟨LeSt.refl _, fun _ => id⟩
  | _ => exact ⟨LeSt.refl _, fun _ => id⟩

theorem setSt_le (A : Ctx) (x : Nat) (s : St) (h : ∀ t s', A[x]? = some (t, s') → LeSt s' s ∧ (t.owns = true → s = .empty → s' = .empty)) : LeCtx A (setSt A x s) := by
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
    · rw [List.getElem?_set_ne k] at m; exact ⟨q, m, .refl q, fun _ => id⟩
  · exact .refl A

/-! ## Roots -/

variable {W : World} {E : Env} {G : Tys}

theorem dens_flat {rs : List Root} {m : Bool} {a : Addr} (h : W.dens E G rs m a) (f : FlatA G a) : W.dens E G (flat rs) m a := by
  obtain ⟨r, mem, k, _⟩ := h
  exact ⟨{ r with deep := false, w := false }, List.mem_map.2 ⟨r, mem, rfl⟩, k, fun _ => .inl f, fun _ _ => f⟩

/-- What leads nowhere else. -/
theorem dens_within {rs qs : List Root} {m : Bool} {a : Addr} (h : within rs qs = true) (d : W.dens E G rs m a) : W.dens E G qs m a := by
  obtain ⟨r, mem, k, l⟩ := d
  obtain ⟨q, mq, e⟩ := List.any_eq_true.1 (List.all_eq_true.1 h r mem)
  simp only [Bool.and_eq_true, beq_iff_eq] at e
  obtain ⟨⟨e, dd⟩, ww⟩ := e
  exact ⟨q, mq, e ▸ k, fun z => e ▸ l.1 (by simpa [z] using dd), fun z => l.2 (by simpa [z] using ww)⟩

/-- It is looked at, or there are no references. -/
theorem root_calm {q : Root} {m : Bool} {a : Addr} (h : W.root E G q m a) (c : m = false ∨ FlatA G a) : W.root E G q.calm m a := by
  obtain ⟨k, l⟩ := h
  have w : m = true → FlatA G a := fun e => c.resolve_left (by simp [e])
  unfold Root.calm
  split
  · rename_i e
    simp only [beq_iff_eq] at e; rw [e] at k
    exact ⟨k, fun _ => c.elim (fun x => .inr ⟨rfl, x⟩) .inl, fun _ => w⟩
  · exact ⟨k, l.1, fun _ => w⟩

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
        exact ⟨_, List.mem_map.2 ⟨q, mem, rfl⟩, root_calm ⟨k, l⟩ (f.calm (by simpa using n) h)⟩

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
    · rcases f.1 e with f | ⟨f, _⟩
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

theorem Typed.old {a : Addr} {t : Ty} (gd : W.Good P) (hp : Old W G) (o : a.obj < W.base) (h : Typed G a t) : Typed W.G₀ a t := by
  obtain ⟨U, b, c⟩ := h
  exact ⟨_, hp.old _ _ o b, c⟩

theorem FlatA.old {a : Addr} (gd : W.Good P) (hp : Old W G) (o : a.obj < W.base) (h : FlatA G a) : FlatA W.G₀ a := by
  obtain ⟨U, t, b, c, d⟩ := h
  obtain ⟨V, b', c'⟩ := Typed.old gd hp o (t := t) ⟨U, b, c⟩
  exact ⟨V, t, b', c', d⟩

theorem Good.obj (gd : W.Good P) {p : Nat} {m : Bool} {a : Addr} (h : W.D p m a ∨ W.B p m a) : a.obj < W.base :=
  (gd.old _ _ _ h).elim (fun k => gd.live _ (gd.keep _ k)) fun k => Nat.lt_of_lt_of_le k gd.ngb

/-- No parameter leads to a variable of the caller that is empty. -/
theorem Good.nobare (gd : W.Good P) {p : Nat} {m : Bool} {a : Addr} (h : W.D p m a ∨ W.B p m a) : ¬ W.bare a.obj :=
  (gd.old _ _ _ h).elim (gd.away _) fun k b => by have := (gd.bare _ b).1; omega

/-- What can be written can be read only, too. -/
theorem dens_down (gd : W.Good P) {rs : List Root} {m : Bool} (w : Bool) {a : Addr} (d : W.dens E G rs m a) : W.dens E G rs (w && m) a := by
  cases w with
  | true => simpa using d
  | false =>
    obtain ⟨r, mem, b, f⟩ := d
    refine ⟨r, mem, ?_, fun e => (f.1 e).imp id fun x => ⟨x.1, by simp⟩, by simp⟩
    unfold World.at_ at *
    split at b
    · exact b
    · exact gd.downD _ _ _ b
    · exact gd.downB _ _ _ b
    · exact b

/-! ## Parts -/

theorem to_to (a : Addr) (v w : List Bool) : (a.to v).to w = a.to (v ++ w) := by simp [Addr.to]
theorem to_nil (a : Addr) : a.to [] = a := by simp [Addr.to]

theorem Part.refl {a : Addr} {t : Ty} (h : Typed G a t) : Part G a a := by
  obtain ⟨U, g, s⟩ := h; exact ⟨[], U, t, t, (to_nil a).symm, g, s, rfl, rfl⟩

theorem Part.mono {G' : Tys} {a c : Addr} (hG : Ext G G') (h : Part G a c) : Part G' a c := by
  obtain ⟨w, U, t, u, e, g, s⟩ := h; exact ⟨w, U, t, u, e, hG _ _ g, s⟩

theorem Part.obj {a c : Addr} (h : Part G a c) : c.obj = a.obj := by obtain ⟨w, _, _, _, rfl, _⟩ := h; rfl

/-- What is known of a type before the call is what is known of it now. -/
theorem old_ty (gd : W.Good P) (hp : Old W G) {o : Nat} {U : Ty} (l : o < W.base) (g : G o = some U) : W.G₀ o = some U := by
  exact hp.old _ _ l g

theorem Part.old (gd : W.Good P) (hp : Old W G) {a c : Addr} (o : a.obj < W.base) (h : Part G a c) : Part W.G₀ a c := by
  obtain ⟨w, U, t, u, e, g, s⟩ := h; exact ⟨w, U, t, u, e, old_ty gd hp o g, s⟩

theorem Hurts.obj {b r : Addr} (h : Hurts G b r) : r.obj = b.obj := by obtain ⟨w, _, _, _, rfl, _⟩ := h; rfl

theorem Hurts.old (gd : W.Good P) (hp : Old W G) {b r : Addr} (o : b.obj < W.base) (h : Hurts G b r) : Hurts W.G₀ b r := by
  obtain ⟨w, U, t, u, e, g, s⟩ := h; exact ⟨w, U, t, u, e, old_ty gd hp o g, s⟩

/-- Types do not change, so nothing that is harmless comes to hurt. -/
theorem Hurts.back {G' : Tys} (hG : Ext G G') {b r : Addr} {t : Ty} (ty : Typed G b t) (h : Hurts G' b r) : Hurts G b r := by
  obtain ⟨U, g, _⟩ := ty
  obtain ⟨w, U', t, u, e, g', s⟩ := h
  rw [hG _ _ g] at g'; cases g'
  exact ⟨w, U, t, u, e, g, s⟩

/-- Who can write a part can write no more than who can write the whole. -/
theorem Part.hurts {b c r : Addr} (h : Part G b c) (k : Hurts G c r) : Hurts G b r := by
  obtain ⟨w, U, t, u, rfl, g, s, so, e⟩ := h
  obtain ⟨w', U', t', u', rfl, g', s', e', so'⟩ := k
  simp only [Addr.to] at g' s'
  rw [g] at g'; cases g'
  simp only [sub_append, s, Option.bind_some, e, Option.some.injEq] at s'; subst s'
  refine ⟨w ++ w', U, t, u', to_to .., g, s, by simp [sub_append, e, e'], ?_⟩
  cases q : t.solid (w ++ w')
  · rfl
  · rw [solid_tail q e e'] at so'; simp at so'

theorem append_cases {a b c d : List Bool} (h : a ++ b = c ++ d) : (∃ e, c = a ++ e ∧ b = e ++ d) ∨ ∃ e, a = c ++ e ∧ d = e ++ b := by
  rcases List.append_eq_append_iff.1 h with ⟨e, h, k⟩ | ⟨e, h, k⟩
  · exact .inl ⟨e, h, k⟩
  · exact .inr ⟨e, h, k⟩

/-- And nobody who could not hurt the whole hurts a part. -/
theorem Part.hurt {b r c : Addr} (h : Part G r c) (k : Hurts G b c) : Hurts G b r := by
  obtain ⟨w, U, t, u, rfl, g, s, so, e⟩ := h
  obtain ⟨w', U', t', u', e1, g', s', e', so'⟩ := k
  obtain ⟨o, v⟩ := r; obtain ⟨o', v'⟩ := b
  simp only [Addr.to, Addr.mk.injEq] at e1 g g' s s'
  obtain ⟨rfl, e1⟩ := e1
  rw [g] at g'; cases g'
  rcases append_cases e1 with ⟨z, rfl, rfl⟩ | ⟨z, rfl, rfl⟩
  · -- what is written lies inside of `r`
    simp only [sub_append, s, Option.bind_some] at s'
    simp only [sub_append, s', Option.bind_some, e', Option.some.injEq] at e
    rw [solid_tail so s' e'] at so'; simp at so'
  · simp only [sub_append, s', Option.bind_some] at s
    refine ⟨z, U, t', t, by simp [Addr.to], g, s', s, ?_⟩
    cases q : t'.solid z
    · rfl
    · rw [solid_append q s so e] at so'; simp at so'

theorem SolidA.to {a c : Addr} (h : SolidA G a) (k : Part G a c) : SolidA G c := by
  obtain ⟨w, U, t, u, rfl, g, s, so, e⟩ := k
  obtain ⟨U', t', g', s', so'⟩ := h
  rw [g] at g'; cases g'; rw [s] at s'; cases s'
  exact ⟨U, u, g, by simp [Addr.to, sub_append, s, e], solid_append so' s so e⟩

theorem SolidA.not_hurt {b r : Addr} (h : SolidA G r) : ¬ Hurts G b r := by
  rintro ⟨w, U, t, u, rfl, g, s, e, so⟩
  obtain ⟨U', t', g', s', so'⟩ := h
  simp only [Addr.to] at g' s' so'
  rw [g] at g'; cases g'
  rw [solid_tail so' s e] at so; simp at so

theorem SolidA.mono {G' : Tys} (hG : Ext G G') {a : Addr} (h : SolidA G a) : SolidA G' a := by
  obtain ⟨U, t, g, s⟩ := h; exact ⟨U, t, hG _ _ g, s⟩

/-- A part of where the roots lead: there they lead too. In an own variable it does not matter which enums are between. -/
theorem dens_to (gd : W.Good P) (hp : Old W G) {rs : List Root} {m : Bool} {a : Addr} {t u : Ty} {w : List Bool} (h : Typed G a t) (k : t.sub w = some u)
    (so : W.base ≤ a.obj ∨ t.solid w = true) (d : W.dens E G rs m a) : W.dens E G rs m (a.to w) := by
  obtain ⟨r, mem, b, f⟩ := d
  refine ⟨r, mem, ?_, fun e => (f.1 e).imp (·.to h k) id, fun e z => (f.2 e z).to h k⟩
  have part : a.obj < W.base → Part W.G₀ a (a.to w) := fun l => by
    obtain ⟨U, g, s⟩ := h
    exact Part.old gd hp l ⟨w, U, t, u, rfl, g, s, so.resolve_left (by omega), k⟩
  unfold World.at_ at *
  split at b
  · exact b
  · exact gd.extD _ _ _ _ b (part (Good.obj (a := a) gd (.inl b)))
  · exact gd.extB _ _ _ _ b (part (Good.obj (a := a) gd (.inr b)))
  · exact ⟨b.1, b.2.to (part (Nat.lt_of_lt_of_le b.1 gd.ngb))⟩

theorem dens_lies {rs : List Root} {m : Bool} {a : Addr} (d : W.dens E G rs m a) : W.lies E G rs m a := by
  obtain ⟨r, mem, b, f⟩ := d
  refine ⟨r, mem, ?_, f⟩
  unfold World.at_ at b; unfold World.lie
  split at b
  · exact b
  · exact ⟨a, [], b, (to_nil a).symm⟩
  · exact ⟨a, [], b, (to_nil a).symm⟩
  · exact b.1

theorem lies_ofPlace {t : Ty} {rs : List Root} {m : Bool} {a : Addr} (h : Typed G a t) (d : W.lies E G rs m a) : W.lies E G (ofPlace t rs) m a := by
  obtain ⟨r, mem, k, f⟩ := d
  unfold ofPlace
  split
  · obtain ⟨U, b, c⟩ := h
    exact ⟨{ r with deep := false, w := false }, List.mem_map.2 ⟨r, mem, rfl⟩, k, fun _ => .inl ⟨U, t, b, c, ‹_›⟩, fun _ _ => ⟨U, t, b, c, ‹_›⟩⟩
  · rename_i n
    refine ⟨r, List.mem_filter.2 ⟨mem, ?_⟩, k, f⟩
    cases e : r.deep
    · rcases f.1 e with f | ⟨f, _⟩
      · exact absurd f (not_flat_deep h (by simpa using n))
      · simp [f]
    · rfl

theorem lies_to {rs : List Root} {m : Bool} {a : Addr} {t u : Ty} {w : List Bool} (h : Typed G a t) (k : t.sub w = some u) (d : W.lies E G rs m a) : W.lies E G rs m (a.to w) := by
  obtain ⟨r, mem, b, f⟩ := d
  refine ⟨r, mem, ?_, fun e => (f.1 e).imp (·.to h k) id, fun e z => (f.2 e z).to h k⟩
  unfold World.lie at *
  split at b
  · exact b
  · obtain ⟨c, v, b, rfl⟩ := b; exact ⟨c, v ++ w, b, to_to ..⟩
  · obtain ⟨c, v, b, rfl⟩ := b; exact ⟨c, v ++ w, b, to_to ..⟩
  · exact b

/-- In a variable of this function the two are the same. -/
theorem lies_new (gd : W.Good P) {rs : List Root} {m : Bool} {a : Addr} (n : W.base ≤ a.obj) (d : W.lies E G rs m a) : W.dens E G rs m a := by
  obtain ⟨r, mem, b, f⟩ := d
  refine ⟨r, mem, ?_, f⟩
  unfold World.lie at b; unfold World.at_
  split at b
  · exact b
  · obtain ⟨c, v, b, rfl⟩ := b; have := Good.obj (a := c) gd (.inl b); simp only [Addr.to] at n; omega
  · obtain ⟨c, v, b, rfl⟩ := b; have := Good.obj (a := c) gd (.inr b); simp only [Addr.to] at n; omega
  · have := gd.ngb; omega

/-- What was there before the call has a value as a whole. -/
theorem Heap.whole (hp : Heap P W G σ) {o : Nat} {v : Val} (k : W.keep o ∨ o < W.ng) (e : σ.cell o = some v) : v.full = true := by
  rcases k with k | k
  · exact hp.keep _ _ k e
  · obtain ⟨U, g, _⟩ := hp.fits _ _ e
    obtain ⟨v', e', f⟩ := hp.stat _ _ k g
    rw [e] at e'; cases e'; exact f

/-- In a global variable, or a node that was made, one can look at whatever a reference may lead to. -/
theorem stat_live (hp : Heap P W G σ) {b : Addr} {U : Ty} (l : b.obj < W.ng) (h : SolidA W.G₀ b) (lb : b.obj < W.base) (g : G b.obj = some U) : Live G σ b := by
  obtain ⟨v, e, full⟩ := hp.stat _ _ l g
  obtain ⟨U', t, g', s, so⟩ := h
  rw [hp.old _ _ lb g] at g'; cases g'
  obtain ⟨U', g', f⟩ := hp.fits _ _ e
  rw [g] at g'; cases g'
  exact ⟨v, U, t, e, g, s, goes_solid f full so s⟩

/-! ## Who sees what -/

/-- It was there before the call: a parameter leads there, or it is in a global variable. -/
def World.sees (W : World) (m : Bool) (b : Addr) : Prop := (∃ p, W.D p m b ∨ W.B p m b) ∨ (b.obj < W.ng ∧ SolidA W.G₀ b)

/-- Somebody in `S` has it, or it was there before the call. -/
def World.or (W : World) (S : Bool → Addr → Prop) (m : Bool) (b : Addr) : Prop := (∃ m', (m = true → m' = true) ∧ S m' b) ∨ W.sees m b

theorem World.sees.old (gd : W.Good P) {m : Bool} {b : Addr} (h : W.sees m b) : b.obj < W.base := by
  rcases h with ⟨p, h⟩ | h
  · exact Good.obj gd h
  · exact Nat.lt_of_lt_of_le h.1 gd.ngb

/-- Roots say of a reference to what was there before how it is known. -/
theorem dens_sees (gd : W.Good P) (vs : Vars W G σ E A) {rs : List Root} {m : Bool} {a : Addr} (d : W.dens E G rs m a) : W.base ≤ a.obj ∨ W.sees m a := by
  obtain ⟨r, _, b, _⟩ := d
  unfold World.at_ at b
  split at b
  · rename_i x _
    have l := (List.getElem?_eq_some_iff.1 b).1
    have l' : x < A.length := vs.len ▸ l
    obtain ⟨o, v, e, k, _⟩ := vs.var x A[x].1 A[x].2 (by simp [l'])
    rw [b] at e; cases e; exact .inl k
  · exact .inr (.inl ⟨_, .inl b⟩)
  · exact .inr (.inl ⟨_, .inr b⟩)
  · exact .inr (.inr b)

theorem sees_hurt (gd : W.Good P) (hp : Old W G) {b r : Addr} {m : Bool} (hb : W.sees true b) (hr : W.sees m r) : ¬ Hurts G b r := fun h => by
  have h' := h.old gd hp (hb.old gd)
  rcases hr with ⟨p, hr⟩ | hr
  · rcases hb with ⟨q, hb⟩ | hb
    · exact gd.apart q b r hb (gd.known _ _ _ hr) h'
    · have k := gd.known _ _ _ hr
      exact (gd.solidK r k (by rw [h.obj]; exact hb.1)).not_hurt h'
  · exact hr.2.not_hurt h'

/-- If nobody in `S` can hurt another one, then nobody at all can: who called has seen to the rest. -/
theorem calm_or (gd : W.Good P) (hp : Old W G) {S : Bool → Addr → Prop} (cal : Calm G S) (cls : ∀ m r, S m r → W.base ≤ r.obj ∨ W.sees m r) : Calm G (W.or S) := by
  rintro b m r (⟨m1, e1, sb⟩ | sb) (⟨m2, _, sr⟩ | sr) h
  · rw [e1 rfl] at sb; exact cal _ _ _ sb sr h
  · rw [e1 rfl] at sb
    rcases cls _ _ sb with l | k
    · have := sr.old gd; rw [h.obj] at this; omega
    · exact sees_hurt gd hp k sr h
  · rcases cls _ _ sr with l | k
    · have := sb.old gd; rw [h.obj] at l; omega
    · exact sees_hurt gd hp sb k h
  · exact sees_hurt gd hp sb sr h

theorem sees_live (gd : W.Good P) (hp : Heap P W G σ) {m : Bool} {b : Addr} (h : W.sees m b) {U : Ty} (g : G b.obj = some U) : Live G σ b := by
  rcases h with ⟨p, h⟩ | ⟨l, h⟩
  · exact hp.valid _ _ (gd.known _ _ _ h) g
  · exact stat_live hp l h (Nat.lt_of_lt_of_le l gd.ngb) g

/-- What a variable has is there, and its roots say what was there before. -/
theorem Held.near (vs : Vars W G σ E A) {m : Bool} {r : Addr} (h : Held σ E A m r) : Live G σ r ∧ ∃ rs, W.dens E G rs m r := by
  obtain ⟨x, t, rs, ls, o, v, a, e, c, k⟩ := h
  obtain ⟨o', v', e', _, _, c', q⟩ := vs.var x t _ a
  rw [e] at e'; cases e'; rw [c] at c'; cases c'
  exact ⟨(q.2 m r k).2.1, rs, (q.2 m r k).1⟩

theorem held_calm (gd : W.Good P) (hp : Heap P W G σ) (vs : Vars W G σ E A) : Calm G (W.or (Held σ E A)) :=
  calm_or gd hp vs.calm fun _ _ h => (h.near vs).2.elim fun _ d => dens_sees gd vs d

theorem or_live (gd : W.Good P) (hp : Heap P W G σ) (vs : Vars W G σ E A) {m : Bool} {b : Addr} (h : W.or (Held σ E A) m b) {U : Ty} (g : G b.obj = some U) : Live G σ b :=
  h.elim (fun ⟨_, _, h⟩ => (h.near vs).1) fun h => sees_live gd hp h g

theorem World.or.down (gd : W.Good P) {S : Bool → Addr → Prop} {m : Bool} (w : Bool) {b : Addr} (h : W.or S m b) : W.or S (w && m) b := by
  rcases h with ⟨m', e, h⟩ | ⟨p, h⟩ | h
  · exact .inl ⟨m', fun k => e (by simp at k; exact k.2), h⟩
  · cases w
    · exact .inr (.inl ⟨p, h.imp (gd.downD _ _ _) (gd.downB _ _ _)⟩)
    · exact .inr (.inl ⟨p, by simpa using h⟩)
  · exact .inr (.inr h)

theorem World.or.mono {S T : Bool → Addr → Prop} (k : ∀ m r, S m r → T m r) {m : Bool} {b : Addr} (h : W.or S m b) : W.or T m b :=
  h.imp (fun ⟨m', e, h⟩ => ⟨m', e, k _ _ h⟩) id

theorem Cover.old {ls : List Loan} {m : Bool} {r : Addr} (h : r.obj < W.base) : Cover W E G ls m r := fun l => absurd l (by omega)

theorem Cover.down {ls : List Loan} {m : Bool} (w : Bool) {r : Addr} (h : Cover W E G ls m r) : Cover W E G ls (w && m) r := fun o => by
  obtain ⟨l, U, a, b, c, d⟩ := h o
  exact ⟨l, U, a, b, fun k => c (by simp at k; exact k.2), d⟩

theorem Pre.to : ∀ {U : Ty} {l : List Step} {v : List Bool} (w : List Bool), Pre U l v → Pre U l (v ++ w) := by
  intro U l v w h
  fun_induction Pre U l v
  · simp only [Pre]
  · rename_i ih; exact ih h
  · rename_i ih; exact ih h
  · rename_i ih; exact ih h
  · rename_i ih; obtain ⟨i, w', rfl, h⟩ := h; exact ⟨i, w' ++ w, by simp, ih _ h⟩
  · rename_i ih; obtain ⟨i, w', rfl, h⟩ := h; exact ⟨i, w' ++ w, by simp, ih _ h⟩
  · exact h.elim

theorem Cover.part {ls : List Loan} {m : Bool} {r c : Addr} (h : Cover W E G ls m r) (k : Part G r c) : Cover W E G ls m c := fun o => by
  obtain ⟨w, _, _, _, rfl, _⟩ := k
  obtain ⟨l, U, a, b, d, g, p⟩ := h o
  exact ⟨l, U, a, b, d, g, p.to w⟩

theorem elem_inj : ∀ {i j : Nat} {v w : List Bool}, elem i ++ v = elem j ++ w → i = j ∧ v = w := by
  intro i
  induction i with
  | zero => intro j v w h; cases j <;> simp [elem, List.replicate_succ] at h; exact ⟨rfl, h⟩
  | succ i ih =>
    intro j v w h
    cases j with
    | zero => simp [elem, List.replicate_succ] at h
    | succ j => have := @ih j v w (by simpa [elem, List.replicate_succ] using h); exact ⟨by omega, this.2⟩

/-- Two ways that begin one way in an object meet: this is what the strict rules ask. -/
theorem pre_meets {deep : Bool} : ∀ {U : Ty} {l k : List Step} {w : List Bool}, Pre U l w → Pre U k w → meets deep l k = true := by
  intro U l
  induction l generalizing U with
  | nil => intro k w _ _; cases k <;> simp [meets]
  | cons s l ih =>
    intro k w a b
    have fl := a.flat
    cases k with
    | nil => cases s <;> simp only [meets, fl, Bool.not_false, Bool.or_true]
    | cons s' k =>
      cases U with
      | pair x y =>
        rcases w with _ | ⟨_ | _, w⟩ <;> rcases s with (_ | _) | _ | _ <;> simp only [Pre] at a <;> rcases s' with (_ | _) | _ | _ <;> simp only [Pre] at b
        · simpa [meets] using ih a b
        · simpa [meets] using ih a b
      | own n t =>
        rcases w with _ | ⟨_ | _, w⟩ <;> rcases s with (_ | _) | _ | _ <;> simp only [Pre] at a <;> rcases s' with (_ | _) | _ | _ <;> simp only [Pre] at b
        simpa [meets] using ih a b
      | arr n t =>
        cases s <;> simp only [Pre] at a
        cases s' <;> simp only [Pre] at b
        obtain ⟨i, v, rfl, a⟩ := a
        obtain ⟨j, v', e, b⟩ := b
        obtain ⟨_, rfl⟩ := elem_inj e
        simpa [meets] using ih a b
      | list n t =>
        cases s <;> simp only [Pre] at a
        cases s' <;> simp only [Pre] at b
        obtain ⟨i, v, rfl, a⟩ := a
        obtain ⟨j, v', e, b⟩ := b
        obtain ⟨_, rfl⟩ := elem_inj e
        simpa [meets] using ih a b
      | _ => cases s <;> simp only [Pre] at a

/-- Whoever is not gone when a variable is used has no loan that meets it. -/
theorem touch_keeps {A : Ctx} {x : Nat} {way : List Step} {w deep : Bool} {y : Nat} {t : Ty} {rs : List Root} {ls : List Loan}
    (h : (touch true A (some x) way w deep)[y]? = some (t, .has rs ls)) {l : Loan} (m : l ∈ ls) (e : l.x = x) (k : (w || l.m) = true) : meets deep l.way way = false := by
  simp only [touch, List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨⟨t', s⟩, _, h⟩ := h
  cases s with
  | has rs' ls' =>
    simp only [Bool.true_and] at h
    split at h
    · simp at h
    · rename_i n
      simp at h; obtain ⟨_, _, rfl⟩ := h
      simp only [List.any_eq_true, not_exists, not_and] at n
      have := n l m
      cases q : meets deep l.way way
      · rfl
      · simp [e, k, q] at this
  | _ => simp at h

end KuCore
