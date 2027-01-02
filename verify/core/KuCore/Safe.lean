import KuCore.Stmts
/-! # The last theorem -/
namespace KuCore
variable {W : World} {E : Env} {G : Tys} {P : Prog} {σ : Mem} {A : Ctx}

/-- The rules take every function, each by itself. -/
def Taken (strict : Bool) (P : Prog) : Prop := ∀ (f : Nat) (F : Fn), P.fns[f]? = some F → fnOk strict P F = true

/-- What this fuel is enough for breaks nothing. -/
def ExecOk (P : Prog) (strict : Bool) (ex : Env → Stmt → M Flow) : Prop :=
  ∀ (W : World) (E : Env) (G : Tys) (σ : Mem) (A : Ctx) (F : Fn) (s : Stmt) (o : Out), W.Good P → Heap W G σ → Vars W G σ E A → W.S = F.stores →
    stmt strict P F A s = some o → Sat (ex E s) σ (Ends W E G F o)

theorem call_ok {strict : Bool} (tk : Taken strict P) {ex : Env → Stmt → M Flow} (h : ExecOk P strict ex) : CallOk P (callBy P ex) := by
  intro f F W G σ ws hf gd en
  have ok := tk f F hf
  unfold fnOk at ok
  split at ok
  · rename_i o so
    simp only [callBy, hf]
    have hp1 := alloc_heap gd en.heap en.len (fun i v t a b => (en.args i v t a b).1)
    have vs1 := vars_start en
    refine sat_bind.2 ?_
    show Sat (alloc ws) σ _
    simp only [Sat, alloc]
    refine sat_bind.2 ((h W _ _ _ _ F F.body o gd hp1 vs1 en.here.2.2 so).mono fun r σ' k => ?_)
    obtain ⟨G', ex', hp', k⟩ := k
    have hp2 := free_heap hp' (o := σ.next) (n := ws.length) gd (by rw [en.here.1]; exact Nat.le_refl _)
    have ext : Ext G G' := fun o U g => ex' _ _ (withTys_ext en.heap _ _ _ g)
    refine sat_bind.2 ?_
    show Sat (free _ _) σ' _
    simp only [Sat, free]
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.or_eq_true, beq_iff_eq] at ok
    cases r with
    | next =>
      obtain ⟨B, e, _⟩ := k
      have : F.ret = .unit := by rcases ok.2 with q | q
                                 · rw [q] at e; simp at e
                                 · exact q
      exact ⟨G', ext, hp2, by rw [this]; simp [Fits], rfl, by simp [Val.has]⟩
    | brk => obtain ⟨B, e, _⟩ := k; rw [ok.1.1] at e; simp at e
    | cont => obtain ⟨B, e, _⟩ := k; rw [ok.1.2] at e; simp at e
    | ret v => exact ⟨G', ext, hp2, k⟩
  · simp at ok

theorem Ends.mono {F : Fn} {o o' : Out} {r : Flow} {σ' : Mem} {G₁ : Tys} (x : Ext G G₁) (h : Ends W E G₁ F o r σ')
    (hn : r = .next → ∀ B, o.next = some B → ∃ C, o'.next = some C ∧ LeCtx B C)
    (hb : r = .brk → ∀ B, o.brk = some B → ∃ C, o'.brk = some C ∧ LeCtx B C)
    (hc : r = .cont → ∀ B, o.cont = some B → ∃ C, o'.cont = some C ∧ LeCtx B C) : Ends W E G F o' r σ' := by
  obtain ⟨G', ex, hp, k⟩ := h
  refine ⟨G', fun o U g => ex _ _ (x _ _ g), hp, ?_⟩
  cases r with
  | next => obtain ⟨B, e, v⟩ := k; obtain ⟨C, e', l⟩ := hn rfl B e; exact ⟨C, e', v.le l⟩
  | brk => obtain ⟨B, e, v⟩ := k; obtain ⟨C, e', l⟩ := hb rfl B e; exact ⟨C, e', v.le l⟩
  | cont => obtain ⟨B, e, v⟩ := k; obtain ⟨C, e', l⟩ := hc rfl B e; exact ⟨C, e', v.le l⟩
  | ret v => exact k

theorem join_out {a b r : Out} {n : Option Ctx} (h : a.join b n = some r) :
    r.next = n ∧ (∀ B, a.brk = some B → ∃ C, r.brk = some C ∧ LeCtx B C) ∧ (∀ B, b.brk = some B → ∃ C, r.brk = some C ∧ LeCtx B C)
      ∧ (∀ B, a.cont = some B → ∃ C, r.cont = some C ∧ LeCtx B C) ∧ (∀ B, b.cont = some B → ∃ C, r.cont = some C ∧ LeCtx B C) := by
  unfold Out.join at h
  dsimp only at h
  split at h
  · rename_i c
    simp only [Bool.and_eq_true] at c
    simp at h; subst h
    exact ⟨rfl, fun _ => covers_le c.1.1.1, fun _ => covers_le c.1.1.2, fun _ => covers_le c.1.2, fun _ => covers_le c.2⟩
  · simp at h

/-- The state that `turns` finds holds in every turn. -/
theorem turns_ok {body : Ctx → Option Out} : ∀ (n : Nat) (I J : Ctx) (o : Out), turns body n I = some (J, o) → body J = some o ∧ leO o.next J = true ∧ leO o.cont J = true := by
  intro n
  induction n with
  | zero => intro I J o h; simp [turns] at h
  | succ n ih =>
    intro I J o h
    simp only [turns, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨q, b, h⟩ := h
    split at h
    · rename_i c
      simp at h; obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true] at c; exact ⟨b, c⟩
    · split at h
      · exact ih _ _ _ h
      · simp at h

theorem turns_at {body : Ctx → Option Out} (n : Nat) {I : Ctx} {o : Out} (b : body I = some o) (h : leO o.next I = true) (k : leO o.cont I = true) :
    turns body (n + 1) I = some (I, o) := by simp [turns, b, h, k]

theorem leCtx_refl : ∀ A : Ctx, leCtx A A = true
  | [] => rfl
  | a :: A => by
    have : leSt a.2 a.2 = true := by cases a.2 <;> simp [leSt, sub]
    simp [leCtx, leCtx_refl A, this]

theorem exec_ok {strict : Bool} (tk : Taken strict P) (inp : Nat → Int) : ∀ n, ExecOk P strict (exec inp P n) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _; trivial
  | succ n ih =>
    intro W E G σ A F s o gd hp vs hS h
    have hc := call_ok tk ih
    cases s with
    | skip => simp [stmt] at h; subst h; exact ⟨G, fun _ _ => id, hp, A, rfl, vs⟩
    | brk => simp [stmt] at h; subst h; exact ⟨G, fun _ _ => id, hp, A, rfl, vs⟩
    | cont => simp [stmt] at h; subst h; exact ⟨G, fun _ _ => id, hp, A, rfl, vs⟩
    | stop => trivial
    | seq a b =>
      simp only [stmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨p, ha, h⟩ := h
      unfold exec
      refine sat_bind.2 ((ih W E G σ A F a p gd hp vs hS ha).mono fun r σ' k => ?_)
      split at h
      · rename_i e
        simp at h; subst h
        cases r with
        | next => obtain ⟨_, _, _, B, e', _⟩ := k; rw [e] at e'; simp at e'
        | _ => exact k
      · rename_i B e
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨q, hb, h⟩ := h
        obtain ⟨j0, j1, j2, j3, j4⟩ := join_out h
        cases r with
        | next =>
          obtain ⟨G', ex, hp', B', e', vs'⟩ := k
          rw [e] at e'; cases e'
          refine (ih W E G' σ' B F b q gd hp' vs' hS hb).mono fun r σ'' k => ?_
          exact k.mono ex (fun _ C e => ⟨C, by rw [j0, e], .refl C⟩) (fun _ => j2) (fun _ => j4)
        | brk => exact Ends.mono (o' := o) (fun _ _ => id) k (by simp) (fun _ => j1) (by simp)
        | cont => exact Ends.mono (o' := o) (fun _ _ => id) k (by simp) (by simp) (fun _ => j3)
        | ret v => exact Ends.mono (o' := o) (fun _ _ => id) k (by simp) (by simp) (by simp)
    | decl t b =>
      simp only [stmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨p, hb, h⟩ := h
      simp at h; subst h
      unfold exec
      have hp1 := alloc_heap gd hp (ws := [junkV t]) (ts := [t]) rfl (fun i v u a b => by cases i <;> simp at a b; subst a; subst b; exact junkV_ok t)
      have vs1 := vars_push hp vs t
      refine sat_bind.2 ?_
      show Sat (alloc _) σ _
      simp only [Sat, alloc]
      refine sat_bind.2 ((ih W _ _ _ _ F b p gd hp1 vs1 hS hb).mono fun r σ' k => ?_)
      obtain ⟨G', ex, hp', k⟩ := k
      refine sat_bind.2 ?_
      show Sat (free _ _) σ' _
      simp only [Sat, free]
      refine ⟨G', fun o U g => ex _ _ (withTys_ext hp _ _ _ g), free_heap hp' gd hp.base, ?_⟩
      cases r with
      | next => obtain ⟨B, e, v⟩ := k; exact ⟨pop B, by simp [e], vars_pop v rfl⟩
      | brk => obtain ⟨B, e, v⟩ := k; exact ⟨pop B, by simp [e], vars_pop v rfl⟩
      | cont => obtain ⟨B, e, v⟩ := k; exact ⟨pop B, by simp [e], vars_pop v rfl⟩
      | ret v => exact k
    | set p e =>
      simp only [stmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨g, he, i, pi, B, pu, h⟩ := h
      simp at h; subst h
      unfold exec
      rw [← hS] at he pu
      refine sat_bind.2 ((exp_sat hc inp gd hp vs e he).mono fun v σ' k => ?_)
      obtain ⟨G', ex, hp', vs', f, full, r⟩ := k
      have pl := addr_sat gd hp' vs' p i pi
      refine sat_bind.2 ((pl.and (isVar_sat vs' p pi (pl.mono fun _ _ _ => trivial))).mono fun a σ'' k => ?_)
      obtain ⟨⟨rfl, ty, d⟩, iv⟩ := k
      refine sat_bind.2 ((put_sat gd hp' (vs'.le (nums_le strict p.nums _)) pu ty d iv f full r).mono fun _ σ'' k => ?_)
      exact ⟨G', ex, k.1, B, rfl, k.2⟩
    | ite x a b =>
      simp only [stmt, Option.bind_eq_bind] at h
      split at h
      · simp at h
      rename_i c
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨p, ha, q, hb, h⟩ := h
      split at h
      · rename_i cv
        simp only [Bool.and_eq_true] at cv
        obtain ⟨j0, j1, j2, j3, j4⟩ := join_out h
        obtain ⟨rs, ls, ax⟩ := tyAt_has (Decidable.not_not.1 c)
        unfold exec
        refine sat_bind.2 ((num_sat hp vs ax (.inl rfl)).mono fun m σ' k => ?_)
        obtain ⟨rfl, _⟩ := k
        have vs1 := vs.le (nums_le strict [x] A)
        split
        · refine (ih W E G _ _ F a p gd hp vs1 hS ha).mono fun r σ'' k => ?_
          exact k.mono (fun _ _ => id) (fun _ B e => by rw [j0]; exact covers_le cv.1 e) (fun _ => j1) (fun _ => j3)
        · refine (ih W E G _ _ F b q gd hp vs1 hS hb).mono fun r σ'' k => ?_
          exact k.mono (fun _ _ => id) (fun _ B e => by rw [j0]; exact covers_le cv.2 e) (fun _ => j2) (fun _ => j4)
      · simp at h
    | loop b =>
      simp only [stmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨I, p⟩, tu, h⟩ := h
      split at h
      · rename_i le
        simp at h; subst h
        obtain ⟨hb, l1, l2⟩ := turns_ok _ _ _ _ tu
        have vsI := vs.le (leCtx_le le)
        -- From the head on, with what holds there, the loop is the same again.
        have again : stmt strict P F I (.loop b) = some ⟨p.brk, none, none⟩ := by
          simp only [stmt, turns_at (body := fun I => stmt strict P F I b) 63 hb l1 l2, Option.bind_eq_bind, Option.bind_some, leCtx_refl, ite_true]
        unfold exec
        refine sat_bind.2 ((ih W E G σ I F b p gd hp vsI hS hb).mono fun r σ' k => ?_)
        cases r with
        | next =>
          obtain ⟨G', ex, hp', B, e, v⟩ := k
          exact (ih W E G' σ' I F (.loop b) _ gd hp' (v.le (leO_le l1 e)) hS again).mono fun r σ'' k => k.mono ex (fun _ C e => ⟨C, e, .refl C⟩) (fun _ C e => ⟨C, e, .refl C⟩) (fun _ C e => ⟨C, e, .refl C⟩)
        | cont =>
          obtain ⟨G', ex, hp', B, e, v⟩ := k
          exact (ih W E G' σ' I F (.loop b) _ gd hp' (v.le (leO_le l2 e)) hS again).mono fun r σ'' k => k.mono ex (fun _ C e => ⟨C, e, .refl C⟩) (fun _ C e => ⟨C, e, .refl C⟩) (fun _ C e => ⟨C, e, .refl C⟩)
        | brk => obtain ⟨G', ex, hp', B, e, v⟩ := k; exact ⟨G', ex, hp', B, e, v⟩
        | ret v => exact k
      · simp at h
    | ret x =>
      simp only [stmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨g, tk', h⟩ := h
      split at h
      · rename_i c
        unfold exec
        refine sat_bind.2 ((take_sat hp vs tk').mono fun v σ' k => ?_)
        obtain ⟨rfl, _, f, full, r⟩ := k
        refine ⟨G, fun _ _ => id, hp, c.1 ▸ f, full, fun md q k => ?_⟩
        obtain ⟨z, m, at_, _⟩ := r md q k
        have := List.all_eq_true.1 c.2 z m
        unfold World.at_ at at_
        split at at_ <;> rename_i e <;> simp only [e] at this
        · simp at this
        · exact .inl ⟨_, by simpa using this, .inl at_⟩
        · exact .inl ⟨_, by simpa using this, .inr at_⟩
        · exact .inr at_
      · simp at h

/-! ## The start -/

theorem initOk_fits {G : Tys} (hG : ∀ g Q, P.globs[g]? = some Q → G g = some Q.ty) (t : Ty) (v : Val) (h : initOk P t v = true) :
    Fits G v t ∧ v.full = true ∧ ∀ m r, v.has m r → r.obj < P.globs.length := by
  fun_induction initOk P t v
  case case1 => simpa [Fits, Val.full, Val.has] using h
  case case2 => simpa [Fits, Val.full, Val.has] using h
  case case3 => simp [Fits, Val.full, Val.has]
  case case4 => simp [Fits, Val.full, Val.has]
  case case5 s t a b iha ihb =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨f, l, r⟩ := iha h.1; obtain ⟨f', l', r'⟩ := ihb h.2
    exact ⟨⟨f, f'⟩, by simp [Val.full, l, l'], fun m q k => k.elim (r m q) (r' m q)⟩
  case case6 n t a b iha ihb =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨f, l, r⟩ := iha h.1; obtain ⟨f', l', r'⟩ := ihb h.2
    exact ⟨⟨n, rfl, f, f'⟩, by simp [Val.full, l, l'], fun m q k => k.elim (r m q) (r' m q)⟩
  case case7 m t m' a =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · rename_i Q e
      refine ⟨⟨rfl, Q.ty, hG _ _ e, by simpa using h⟩, rfl, fun m q k => ?_⟩
      obtain ⟨_, rfl⟩ := k; exact (List.getElem?_eq_some_iff.1 e).1
    · simp at h
  case case8 => simp [Fits, Val.full, Val.has]
  case case9 m t m' a n =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · rename_i Q e
      split at h
      · rename_i k u e'
        simp only [decide_eq_true_eq] at h
        obtain ⟨rfl, nk, small⟩ := h
        refine ⟨⟨rfl, Q.ty, k, hG _ _ e, e', nk, small⟩, rfl, fun m q k => ?_⟩
        obtain ⟨_, rfl⟩ := k; exact (List.getElem?_eq_some_iff.1 e).1
      · simp at h
    · simp at h
  all_goals simp at h

theorem start_ok (hi : P.globs.all (fun Q => initOk P Q.ty Q.init) = true) (F : Fn) (hF : F.params = []) :
    ∃ W G, World.Good W P ∧ W.S = F.stores ∧ Heap W G P.mem ∧ Vars W G P.mem [] F.start := by
  let G : Tys := fun g => (P.globs[g]?).map (·.ty)
  let W : World := ⟨P.globs.length, P.globs.length, G, fun _ _ _ => False, fun _ _ _ => False, fun _ _ r => r.obj < P.globs.length, (· < P.globs.length), (· < P.globs.length), F.stores⟩
  have hG : ∀ g Q, P.globs[g]? = some Q → G g = some Q.ty := fun g Q e => by simp [G, e]
  have cell : ∀ o v, P.mem.cell o = some v → ∃ Q, P.globs[o]? = some Q ∧ v = Q.init ∧ Fits G v Q.ty ∧ v.full = true ∧ ∀ m r, v.has m r → r.obj < P.globs.length := by
    intro o v e
    simp only [Prog.mem, Option.map_eq_some_iff] at e
    obtain ⟨Q, e, rfl⟩ := e
    exact ⟨Q, e, rfl, initOk_fits hG _ _ (List.all_eq_true.1 hi Q (List.mem_of_getElem? e))⟩
  refine ⟨W, G, ?_, rfl, ?_, ?_⟩
  · refine ⟨rfl, Nat.le_refl _, hG, fun o h => ⟨_, hG _ _ (List.getElem?_eq_getElem (show o < P.globs.length from h))⟩, fun o h => ?_, by simp [W], fun _ => id, fun _ => id, fun _ => id,
      by simp [W], by simp [W], by simp [W], by simp [W], by simp [W], by simp [W], fun _ _ _ _ => Iff.rfl⟩
    have : P.globs.length ≤ o := h
    simp [W, G, this]
  · refine ⟨fun o v e => ?_, fun o h => ⟨_, hG _ _ (List.getElem?_eq_getElem (show o < P.globs.length from h))⟩, fun o h => ?_, fun _ _ => id, Nat.le_refl _, fun o h => ?_, fun o v _ e => ?_, fun o v m r _ e k => ?_⟩
    · obtain ⟨Q, e, _, f, _⟩ := cell o v e; exact ⟨Q.ty, hG _ _ e, f⟩
    · have : P.globs.length ≤ o := h
      simp [G, Prog.mem, this]
    · have : o < P.globs.length := h
      exact ⟨P.globs[o].init, by simp [Prog.mem, this]⟩
    · obtain ⟨_, _, _, _, l, _⟩ := cell o v e; exact l
    · obtain ⟨_, _, _, _, _, h⟩ := cell o v e; exact h m r k
  · refine ⟨by simp [Fn.start, hF], by simp, fun x t s m => by simp [Fn.start, hF] at m⟩

/-- **What the rules take never breaks memory**: whatever comes in, however long it runs. It holds with the strict rules and without. -/
theorem takenBy_safe (strict : Bool) (P : Prog) (h : P.takenBy strict = true) : P.Safe := by
  unfold Prog.takenBy at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hi, hf⟩, hm⟩ := h
  have tk : Taken strict P := fun f F e => List.all_eq_true.1 hf F (List.mem_of_getElem? e)
  intro inp n
  split at hm
  · rename_i F e
    obtain ⟨W, G, gd, hS, hp, vs⟩ := start_ok hi F (by simpa using hm)
    have ok := tk _ F e
    unfold fnOk at ok
    split at ok
    · rename_i o so
      have := exec_ok tk inp n W [] G P.mem F.start F F.body o gd hp vs hS so
      unfold Prog.run
      rw [e]
      intro b
      simp only [Sat] at this
      simp only at b
      rw [b] at this
      exact this
    · simp at ok
  · simp at hm

theorem taken_safe (P : Prog) (h : P.taken = true) : P.Safe := takenBy_safe true P h

end KuCore
