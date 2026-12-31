import Ku.OwnProof
/-!
# The way the compilers go

`plan` is told what holds in front of a loop and behind it. The compilers find that out on one way through
the text: a turn starts with what holds in front of the loop, and behind the loop is there what every
`break` still has. What a `break` has to drop is therefore known only at the end of the loop, and is
put there afterwards. `walk` goes that way; `walk_plan`: `plan` takes what it has found.
-/
namespace Ku.Own
set_option autoImplicit false

/-- What holds where all of these lead. Nothing leads there: all is there, as nobody can ask. -/
def meet : List Abs → Abs
  | [] => fun _ => .held
  | A :: l => fun v => join (A v) (meet l v)

/-- The text with what holds at its loops, what holds behind it, and what holds at each `break` in it that
leaves the loop around it. -/
def walk : Stmt → Ctx → Abs → Option (Stmt × Option Abs × List Abs)
  | .seq a b, c, A => do
    let (a', r, xs) ← walk a c A
    match r with
    | none => some (.seq a' b, none, xs)
    | some B => do
      let (b', r', ys) ← walk b c B
      some (.seq a' b', r', xs ++ ys)
  | .choice a b, c, A => do
    let (a', r, xs) ← walk a c A
    let (b', r', ys) ← walk b c A
    match r, r' with
    | some B, some B' => some (.choice a' b', some (fun v => join (B v) (B' v)), xs ++ ys)
    | some B, none => some (.choice a' b', some B, xs ++ ys)
    | none, r' => some (.choice a' b', r', xs ++ ys)
  | .block x s, c, A =>
    if x ∈ c.live then none else do
      let (s', r, xs) ← walk s { c with inner := x :: c.inner } (A.set x .gone)
      some (.block x s', r.map (·.set x .gone), xs)
  | .loop _ _ s, c, A => do
    let (s', r, xs) ← walk s { inner := [], outer := c.live, turn := some (A, A) } A
    match r with
    | none => some (.loop A (meet xs) s', some (meet xs), [])
    | some B => do
      let _ ← convs B A c.live
      some (.loop A (meet xs) s', some (meet xs), [])
  | .brk, c, A => do
    let _ ← c.turn
    some (.brk, none, [A])
  | .lent x s, c, A =>
    if x ∈ c.live ∧ A x ≠ .gone then do
      let (s', r, xs) ← walk s c A
      match r with
      | none => some (.lent x s', none, xs)
      | some B => if B x ≠ .gone then some (.lent x s', some B, xs) else none
    else none
  | s, c, A => do
    let (_, r) ← plan s c A
    some (s, r, [])

/-- Behind a loop there is no more than at each way there. -/
def below (l : List Nat) (E : Abs) (xs : List Abs) : Prop := ∀ X ∈ xs, ∀ v ∈ l, X v = .gone → E v = .gone
def Ctx.with (c : Ctx) (E : Abs) : Ctx := { c with turn := c.turn.map fun t => (t.1, E) }

theorem conv_goes (x : Nat) {a b : Bits} (h : a = .gone → b = .gone) : ∃ k, conv x a b = some k := by
  cases a <;> cases b <;> simp_all [conv]
theorem convs_go {A B : Abs} : ∀ {l : List Nat}, (∀ v ∈ l, A v = .gone → B v = .gone) → ∃ k, convs A B l = some k
  | [], _ => ⟨_, rfl⟩
  | x :: l, h => by
    obtain ⟨k, e⟩ := conv_goes x (h x (by simp))
    obtain ⟨k', e'⟩ := convs_go (l := l) fun v m => h v (by simp [m])
    exact ⟨.seq k k', by simp [convs, e, e']⟩
theorem meet_below (l : List Nat) (xs : List Abs) : below l (meet xs) xs := by
  intro X m v _ g
  induction xs with
  | nil => cases m
  | cons A t ih =>
    simp only [List.mem_cons] at m
    rcases m with rfl | m
    · simp [meet, g, join]
    · have := ih m; simp only [meet, this]; cases A v <;> rfl
theorem below_app {l E xs ys} : below l E (xs ++ ys) ↔ below l E xs ∧ below l E ys := by
  simp only [below, List.mem_append]
  exact ⟨fun h => ⟨fun X m => h X (.inl m), fun X m => h X (.inr m)⟩, fun h X m => m.elim (h.1 X) (h.2 X)⟩
theorem gone_join {a b : Bits} (h : a = .gone) : join a b = .gone := by cases h; rfl
theorem join_gone {a b : Bits} (h : b = .gone) : join a b = .gone := by cases h; cases a <;> rfl

theorem walk_plan : ∀ {s : Stmt} {c : Ctx} {A : Abs} {s' r xs} (E : Abs),
    walk s c A = some (s', r, xs) → below c.outer E xs → ∃ k, plan s' (c.with E) A = some (k, r)
  | .seq a b, c, A, s', r, xs, E, e, h => by
    simp only [walk, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨⟨a', ra, ya⟩, ea, e⟩ := e
    cases ra with
    | none =>
      simp only [Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl, rfl⟩ := e
      obtain ⟨k, p⟩ := walk_plan E ea h
      exact ⟨k, by simp [plan, p]⟩
    | some B =>
      simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨⟨b', rb, yb⟩, eb, rfl, rfl, rfl⟩ := e
      have h := below_app.1 h
      obtain ⟨k, p⟩ := walk_plan E ea h.1
      obtain ⟨k', p'⟩ := walk_plan E eb h.2
      exact ⟨.seq k k', by simp [plan, p, p']⟩
  | .choice a b, c, A, s', r, xs, E, e, h => by
    simp only [walk, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨⟨a', ra, ya⟩, ea, ⟨b', rb, yb⟩, eb, e⟩ := e
    have hh : below c.outer E (ya ++ yb) ∧ s' = .choice a' b' := by
      cases ra <;> cases rb <;> simp only [Option.some.injEq, Prod.mk.injEq] at e <;> obtain ⟨rfl, _, rfl⟩ := e <;> exact ⟨h, rfl⟩
    obtain ⟨hh, rfl⟩ := hh
    have hh := below_app.1 hh
    obtain ⟨k, p⟩ := walk_plan E ea hh.1
    obtain ⟨k', p'⟩ := walk_plan E eb hh.2
    cases ra with
    | none =>
      simp only [Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨-, rfl, -⟩ := e
      exact ⟨.choice k k', by simp [plan, p, p']⟩
    | some B => cases rb with
      | none =>
        simp only [Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨-, rfl, -⟩ := e
        exact ⟨.choice k k', by simp [plan, p, p']⟩
      | some B' =>
        simp only [Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨-, rfl, -⟩ := e
        obtain ⟨q, g⟩ := convs_go (A := B) (B := fun v => join (B v) (B' v)) (l := (c.with E).live.reverse) fun v _ m => gone_join m
        obtain ⟨q', g'⟩ := convs_go (A := B') (B := fun v => join (B v) (B' v)) (l := (c.with E).live.reverse) fun v _ m => join_gone m
        exact ⟨.choice (.seq k q) (.seq k' q'), by simp [plan, p, p', g, g']⟩
  | .block x s, c, A, s', r, xs, E, e, h => by
    simp only [walk] at e; split at e
    · cases e
    · rename_i m
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨⟨t, rs, ys⟩, es, rfl, rfl, rfl⟩ := e
      obtain ⟨k, p⟩ := walk_plan (c := { c with inner := x :: c.inner }) E es h
      have m' : x ∉ (c.with E).live := m
      have p' : plan t { c.with E with inner := x :: (c.with E).inner } (A.set x .gone) = some (k, rs) := p
      cases rs with
      | none => exact ⟨k, by simp [plan, m', p']⟩
      | some B => exact ⟨.seq k (free B x), by simp [plan, m', p']⟩
  | .loop _ _ s, c, A, s', r, xs, E, e, h => by
    simp only [walk, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨⟨t, rs, ys⟩, es, e⟩ := e
    obtain ⟨k, p⟩ := walk_plan (meet ys) es (meet_below _ ys)
    have p' : plan t { inner := [], outer := (c.with E).live, turn := some (A, meet ys) } A = some (k, rs) := p
    obtain ⟨q, g⟩ := convs_go (A := A) (B := A) (l := (c.with E).live) fun v _ m => m
    cases rs with
    | none =>
      simp only [Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl, rfl⟩ := e
      exact ⟨.seq q (.loop k), by simp [plan, p', g]⟩
    | some B =>
      simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨j, gj, rfl, rfl, rfl⟩ := e
      have gj' : convs B A (c.with E).live = some j := gj
      exact ⟨.seq q (.loop (.seq k j)), by simp [plan, p', g, gj']⟩
  | .brk, c, A, s', r, xs, E, e, h => by
    simp only [walk, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨t, et, rfl, rfl, rfl⟩ := e
    obtain ⟨q, g⟩ := convs_go (A := A) (B := E) (l := c.outer) (h A (by simp))
    have g' : convs A E (c.with E).outer = some q := g
    exact ⟨_, by simp [plan, Ctx.with, et, g]; rfl⟩
  | .lent x s, c, A, s', r, xs, E, e, h => by
    simp only [walk] at e; split at e
    · rename_i m
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
      obtain ⟨⟨t, rs, ys⟩, es, e⟩ := e
      have m' : x ∈ (c.with E).live ∧ A x ≠ .gone := m
      cases rs with
      | none =>
        simp only [Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl, rfl⟩ := e
        obtain ⟨k, p⟩ := walk_plan E es h
        exact ⟨k, by simp [plan, m', p]⟩
      | some B =>
        simp only at e; split at e
        · rename_i n
          simp only [Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl, rfl⟩ := e
          obtain ⟨k, p⟩ := walk_plan E es h
          exact ⟨.seq k (.look x), by simp [plan, m', p, n]⟩
        · cases e
    · cases e
  | .cont, c, A, s', r, xs, E, e, h => by
    simp only [walk, plan, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨⟨k, r'⟩, ⟨⟨I, F⟩, et, j, g, rfl, rfl⟩, rfl, rfl, rfl⟩ := e
    have g' : convs A I (c.with E).outer = some j := g
    exact ⟨_, by simp [plan, Ctx.with, et, g]; rfl⟩
  | .skip, c, A, s', r, xs, E, e, h => by simp [walk, plan] at e; obtain ⟨rfl, rfl, rfl⟩ := e; exact ⟨_, rfl⟩
  | .ret, c, A, s', r, xs, E, e, h => by simp [walk, plan] at e; obtain ⟨rfl, rfl, rfl⟩ := e; exact ⟨_, rfl⟩
  | .new x, c, A, s', r, xs, E, e, h => by
    simp only [walk, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨⟨k, r'⟩, p, rfl, rfl, rfl⟩ := e; exact ⟨k, p⟩
  | .clear x, c, A, s', r, xs, E, e, h => by
    simp only [walk, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨⟨k, r'⟩, p, rfl, rfl, rfl⟩ := e; exact ⟨k, p⟩
  | .move x y, c, A, s', r, xs, E, e, h => by
    simp only [walk, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨⟨k, r'⟩, p, rfl, rfl, rfl⟩ := e; exact ⟨k, p⟩
  | .eat x, c, A, s', r, xs, E, e, h => by
    simp only [walk, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨⟨k, r'⟩, p, rfl, rfl, rfl⟩ := e; exact ⟨k, p⟩
  | .look x, c, A, s', r, xs, E, e, h => by
    simp only [walk, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨⟨k, r'⟩, p, rfl, rfl, rfl⟩ := e; exact ⟨k, p⟩
  | .fill x, c, A, s', r, xs, E, e, h => by
    simp only [walk, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨⟨k, r'⟩, p, rfl, rfl, rfl⟩ := e; exact ⟨k, p⟩
  | .swap x y, c, A, s', r, xs, E, e, h => by
    simp only [walk, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨⟨k, r'⟩, p, rfl, rfl, rfl⟩ := e; exact ⟨k, p⟩

/-- A function, as the compilers go through it. -/
def found (ps : List Nat) (s : Stmt) : Option Stmt :=
  match walk s { inner := ps, outer := [], turn := none } (fun _ => .held) with
  | some (s', _, _) => some s'
  | none => none
def once (ps : List Nat) (s : Stmt) : Option Code := do check ps (← found ps s)

/-- What is found on the one way through is what the check wants: it refuses nothing of it. -/
theorem once_goes {ps s s'} (nd : ps.Nodup) (e : found ps s = some s') : ∃ k, once ps s = some k ∧ check ps s' = some k := by
  have e' := e
  unfold found at e; split at e
  · rename_i t r xs w
    simp only [Option.some.injEq] at e; subst e
    have b : below ({ inner := ps, outer := [], turn := none } : Ctx).outer (fun _ => .held) xs := by intro _ _ v m; cases m
    obtain ⟨k, p⟩ := walk_plan (fun _ => .held) w b
    have p' : plan t { inner := ps, outer := [], turn := none } (fun _ => .held) = some (k, r) := p
    have : ∃ q, check ps t = some q := by cases r <;> simp [check, nd, plan, p']
    obtain ⟨q, c⟩ := this
    exact ⟨q, by simp [once, e', c], c⟩
  · cases e
/-- And what comes out of it drops every value that was made once, and looks at none after its end. -/
theorem once_safe {ps s k σ o τ} (e : once ps s = some k) (h : Starts ps σ) (u : Run k σ o τ) :
    o = .ret ∧ ∀ i, τ.alive i = false := by
  simp only [once, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨_, _, c⟩ := e; exact own_safe c h u
#print axioms once_goes
#print axioms once_safe
end Ku.Own
