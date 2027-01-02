import KuCore.Stmts
/-! # The last theorem -/
namespace KuCore
variable {W : World} {E : Env} {G : Tys} {P : Prog} {σ : Mem} {A : Ctx}

/-- The rules take every function, each by itself. -/
def Taken (strict : Bool) (P : Prog) : Prop := ∀ (f : Nat) (F : Fn), P.fns[f]? = some F → fnOk strict P F = true

/-- What this fuel is enough for breaks nothing. -/
def ExecOk (P : Prog) (strict : Bool) (ex : Env → Stmt → M Flow) : Prop :=
  ∀ (W : World) (E : Env) (G : Tys) (σ : Mem) (A : Ctx) (F : Fn) (s : Stmt) (o : Out), W.Good P → Heap P W G σ → Vars W G σ E A → W.S = F.stores →
    stmt true P F A s = some o → Sat (ex E s) σ (Ends P W E G F o)

theorem call_ok (tk : Taken true P) {ex : Env → Stmt → M Flow} (h : ExecOk P true ex) : CallOk P (callBy P ex) := by
  intro f F W G σ ws hf gd en
  have ok := tk f F hf
  unfold fnOk at ok
  rw [Bool.and_eq_true] at ok
  obtain ⟨ns, ok⟩ := ok
  split at ok
  · rename_i o so
    simp only [callBy, hf]
    have hp1 := alloc_heap gd en.heap en.len (fun i v t a b => (en.args i v t a b).1) (fun t m => by simpa using List.all_eq_true.1 ns t m)
    have vs1 := vars_start gd en
    refine sat_bind.2 ?_
    show Sat (alloc ws) σ _
    simp only [Sat, alloc]
    refine sat_bind.2 ((h W _ _ _ _ F F.body o gd hp1 vs1 en.here.2 so).mono fun r σ' k => ?_)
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

theorem Ends.mono {F : Fn} {o o' : Out} {r : Flow} {σ' : Mem} {G₁ : Tys} (x : Ext G G₁) (h : Ends P W E G₁ F o r σ')
    (hn : r = .next → ∀ B, o.next = some B → ∃ C, o'.next = some C ∧ LeCtx B C)
    (hb : r = .brk → ∀ B, o.brk = some B → ∃ C, o'.brk = some C ∧ LeCtx B C)
    (hc : r = .cont → ∀ B, o.cont = some B → ∃ C, o'.cont = some C ∧ LeCtx B C) : Ends P W E G F o' r σ' := by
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

theorem exec_ok (tk : Taken true P) (inp : Nat → Int) : ∀ n, ExecOk P true (exec inp P n) := by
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
      split at h
      · simp at h
      rename_i nsl
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨p, hb, h⟩ := h
      simp at h; subst h
      unfold exec
      have hp1 := alloc_heap gd hp (ws := [junkV t]) (ts := [t]) rfl (fun i v u a b => by cases i <;> simp at a b; subst a; subst b; exact junkV_ok t) (fun u m => by rw [List.mem_singleton.1 m]; simpa using nsl)
      have vs1 := vars_push hp vs t (junkV t) .empty trivial (vs.calm.mono fun m r k => k.elim (fun ⟨⟨_, _, h⟩, _⟩ => by simp at h) id)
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
      | next => obtain ⟨B, e, v⟩ := k; exact ⟨pop B, by simp [e], vars_pop gd v rfl⟩
      | brk => obtain ⟨B, e, v⟩ := k; exact ⟨pop B, by simp [e], vars_pop gd v rfl⟩
      | cont => obtain ⟨B, e, v⟩ := k; exact ⟨pop B, by simp [e], vars_pop gd v rfl⟩
      | ret v => exact k
    | set p e =>
      simp only [stmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨g, he, i, pi, B, pu, h⟩ := h
      simp at h; subst h
      unfold exec
      rw [← hS] at he pu
      refine sat_bind.2 ((exp_sat hc inp gd hp vs e he).mono fun v σ' k => ?_)
      obtain ⟨G', ex, hp', vs', f, full, r, cal⟩ := k
      have pl := addr_sat gd hp' vs' p i pi
      refine sat_bind.2 ((pl.and (isVar_sat vs' p pi (pl.mono fun _ _ _ => trivial))).mono fun a σ'' k => ?_)
      obtain ⟨⟨rfl, pl⟩, iv⟩ := k
      refine sat_bind.2 ((put_here gd hp' vs' (nums_le true p.nums _) pu pl iv f full r cal).mono fun _ σ'' k => ?_)
      exact ⟨G', ex, k.1, B, rfl, k.2.1⟩
    | case p j how a b =>
      simp only [stmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨i, pi, u, vr, h⟩ := h
      split at h
      · simp at h
      rename_i fl
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨g, hg, o1, ha, o2, hb, h⟩ := h
      split at h
      · rename_i cv
        simp only [Bool.and_eq_true] at cv
        obtain ⟨j0, j1, j2, j3, j4⟩ := join_out h
        obtain ⟨t1, t2, et⟩ := alt_of_variant vr
        unfold exec
        refine sat_bind.2 ((addr_sat gd hp vs p i pi).mono fun q σ' k => ?_)
        obtain ⟨rfl, pl⟩ := k
        refine sat_bind.2 ((load_fill gd hp vs pl.1 pl.2.2.1 pl.2.1 (by simpa using fl)).mono fun v σ1 k => ?_)
        obtain ⟨rfl, fv, full, wh⟩ := k
        obtain ⟨V, e, gv⟩ := wh (by rw [et]; rfl)
        rw [et] at fv
        cases v <;> simp [Fits, Val.full] at fv full
        rename_i c d e' v
        have fv' : Fits G (.tag c d e' v) i.ty := by rw [et]; exact ⟨fv.1, fv.2.1, by simpa using fv.2.2⟩
        simp only
        split
        · rename_i x gx
          obtain ⟨G1, ex1, hp1, vs1, f1, l1, r1, c1⟩ := held_ok gd hp vs pl vr hg e gv fv' (by simpa [Val.full] using full) gx
          generalize named how (q.to (elem j)) x = y at *
          have hp2 := alloc_heap gd hp1 (ws := [y]) (ts := [g.ty]) rfl (fun i v u a b => by cases i <;> simp at a b; subst a; subst b; exact f1) (fun u m => by rw [List.mem_singleton.1 m]; exact held_slot hg)
          have vs2 := vars_push hp1 vs1 g.ty y (.has g.rs g.ls) ⟨l1, r1⟩ (c1.mono fun m r k => k.imp (·.2) id)
          refine sat_bind.2 ?_
          show Sat (alloc _) _ _
          simp only [Sat, alloc]
          refine sat_bind.2 ((ih W _ _ _ _ F a o1 gd hp2 vs2 hS ha).mono fun r σ'' k => ?_)
          obtain ⟨G', ex, hp', k⟩ := k
          refine sat_bind.2 ?_
          show Sat (free _ _) σ'' _
          simp only [Sat, free]
          have out : Ends P W E G F ⟨o1.next.map pop, o1.brk.map pop, o1.cont.map pop⟩ r { σ'' with cell := fun p => if σ1.next ≤ p ∧ p < σ1.next + 1 then none else σ''.cell p } := by
            refine ⟨G', fun o U g => ex _ _ (withTys_ext hp1 _ _ _ (ex1 _ _ g)), free_heap hp' gd hp1.base, ?_⟩
            cases r with
            | next => obtain ⟨B, e, v⟩ := k; exact ⟨pop B, by simp [e], vars_pop gd v rfl⟩
            | brk => obtain ⟨B, e, v⟩ := k; exact ⟨pop B, by simp [e], vars_pop gd v rfl⟩
            | cont => obtain ⟨B, e, v⟩ := k; exact ⟨pop B, by simp [e], vars_pop gd v rfl⟩
            | ret v => exact k
          exact out.mono (o' := o) (fun _ _ => id) (fun _ B e => by rw [j0]; exact covers_le cv.1 e) (fun _ => j1) (fun _ => j3)
        · refine (ih W E G _ _ F b o2 gd hp (vs.le (place_le ..)) hS hb).mono fun r σ'' k => ?_
          exact k.mono (fun _ _ => id) (fun _ B e => by rw [j0]; exact covers_le cv.2 e) (fun _ => j2) (fun _ => j4)
      · simp at h
    | look p j how a b =>
      simp only [stmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨i, pi, h⟩ := h
      split at h
      case h_2 => simp at h
      rename_i n q
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨N, hn, u, hu, h⟩ := h
      split at h
      · simp at h
      rename_i fl
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false, Bool.not_eq_true] at fl
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨g, hg, o1, ha, o2, hb, h⟩ := h
      split at h
      · rename_i cv
        simp only [Bool.and_eq_true] at cv
        obtain ⟨j0, j1, j2, j3, j4⟩ := join_out h
        unfold exec
        refine sat_bind.2 ((addr_sat gd hp vs p i pi).mono fun q' σ' k => ?_)
        obtain ⟨rfl, pl⟩ := k
        refine sat_bind.2 ((load_fill gd hp vs pl.1 pl.2.2.1 pl.2.1 fl.1).mono fun v σ1 k => ?_)
        obtain ⟨rfl, fv, full, _⟩ := k
        rw [q] at fv
        cases v with
        | node w => ?_
        | _ => simp [Fits, Val.full] at fv full
        simp only [Fits] at fv
        obtain ⟨i', t, gw⟩ := fv
        obtain ⟨lt, u', hu', rfl⟩ := slot_ok gd hp gw hn
        obtain ⟨V, eV, fV⟩ := hp.stat _ _ lt gw
        obtain ⟨_, gw', fw⟩ := hp.fits _ _ eV
        rw [gw] at gw'; cases gw'
        cases V <;> simp [Fits] at fw
        rename_i k c
        obtain ⟨rfl, fc⟩ := fw
        cases c <;> simp [Fits] at fc
        rename_i d x
        have ld : load ⟨w, []⟩ σ1 = .ok (.pair (.kind n i') (.pair d x)) σ1 := by simp [load, eV, Val.get, fV]
        refine sat_bind.2 ?_
        show Sat (load _) _ _
        simp only [Sat, ld]
        by_cases ij : i' = j
        · subst ij
          rw [hu] at hu'; cases hu'
          simp only [ite_true]
          obtain ⟨G1, ex1, hp1, vs1, f1, l1, r1, c1⟩ := seen_ok gd hp vs gw eV (place_le true A p.nums i.x i.way false true) hg
          have nsl := seen_slot fl.2 hg
          generalize named how ⟨w, [true, true]⟩ x = y at *
          have hp2 := alloc_heap gd hp1 (ws := [y]) (ts := [g.ty]) rfl (fun i v u a b => by cases i <;> simp at a b; subst a; subst b; exact f1) (fun u m => by rw [List.mem_singleton.1 m]; exact nsl)
          have vs2 := vars_push hp1 vs1 g.ty y (.has g.rs g.ls) ⟨l1, r1⟩ (c1.mono fun m r k => k.imp (·.2) id)
          refine sat_bind.2 ?_
          show Sat (alloc _) _ _
          simp only [Sat, alloc]
          refine sat_bind.2 ((ih W _ _ _ _ F a o1 gd hp2 vs2 hS ha).mono fun r σ'' k => ?_)
          obtain ⟨G', ex, hp', k⟩ := k
          refine sat_bind.2 ?_
          show Sat (free _ _) σ'' _
          simp only [Sat, free]
          have out : Ends P W E G F ⟨o1.next.map pop, o1.brk.map pop, o1.cont.map pop⟩ r { σ'' with cell := fun p => if σ1.next ≤ p ∧ p < σ1.next + 1 then none else σ''.cell p } := by
            refine ⟨G', fun o U g => ex _ _ (withTys_ext hp1 _ _ _ (ex1 _ _ g)), free_heap hp' gd hp1.base, ?_⟩
            cases r with
            | next => obtain ⟨B, e, v⟩ := k; exact ⟨pop B, by simp [e], vars_pop gd v rfl⟩
            | brk => obtain ⟨B, e, v⟩ := k; exact ⟨pop B, by simp [e], vars_pop gd v rfl⟩
            | cont => obtain ⟨B, e, v⟩ := k; exact ⟨pop B, by simp [e], vars_pop gd v rfl⟩
            | ret v => exact k
          exact out.mono (o' := o) (fun _ _ => id) (fun _ B e => by rw [j0]; exact covers_le cv.1 e) (fun _ => j1) (fun _ => j3)
        · simp only [ij, ite_false]
          refine (ih W E G _ _ F b o2 gd hp (vs.le (place_le ..)) hS hb).mono fun r σ'' k => ?_
          exact k.mono (fun _ _ => id) (fun _ B e => by rw [j0]; exact covers_le cv.2 e) (fun _ => j2) (fun _ => j4)
      · simp at h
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
        have vs1 := vs.le (nums_le true [x] A)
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
        have again : stmt true P F I (.loop b) = some ⟨p.brk, none, none⟩ := by
          simp only [stmt, turns_at (body := fun I => stmt true P F I b) 63 hb l1 l2, Option.bind_eq_bind, Option.bind_some, leCtx_refl, ite_true]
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
        obtain ⟨rfl, _, f, full, r, _⟩ := k
        refine ⟨G, fun _ _ => id, hp, c.1 ▸ f, full, fun md q k => ?_⟩
        obtain ⟨z, m, at_, _⟩ := (r md q k).1.1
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
    Fits G v t ∧ v.full = true ∧ ∀ m r, v.has m r → r.obj < P.globs.length ∧ SolidA G r := by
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
  case case7 n t m u c =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨⟨rfl, rfl⟩, rfl, fun _ _ k => k.elim⟩
  case case8 n t a b iha ihb =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨f, l, r⟩ := iha h.1; obtain ⟨f', l', r'⟩ := ihb h.2
    exact ⟨⟨n, rfl, f, f'⟩, by simp [Val.full, l, l'], fun m q k => k.elim (r m q) (r' m q)⟩
  case case9 a b a' b' c v ih =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    obtain ⟨f, l, r⟩ := ih h
    exact ⟨⟨rfl, rfl, f⟩, l, r⟩
  case case10 m t m' a =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · rename_i Q e
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      refine ⟨⟨rfl, Q.ty, hG _ _ e, h.1⟩, rfl, fun m q k => ?_⟩
      obtain ⟨_, rfl⟩ := k; exact ⟨(List.getElem?_eq_some_iff.1 e).1, Q.ty, _, hG _ _ e, h⟩
    · simp at h
  case case11 => simp [Fits, Val.full, Val.has]
  case case12 m t m' a n =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · rename_i Q e
      simp only [Bool.and_eq_true] at h
      obtain ⟨so, h⟩ := h
      split at h
      · rename_i k u e'
        simp only [decide_eq_true_eq] at h
        obtain ⟨rfl, nk, small⟩ := h
        refine ⟨⟨rfl, Q.ty, _, k, hG _ _ e, e', rfl, nk, small⟩, rfl, fun m q z => ?_⟩
        obtain ⟨_, j, l, rfl⟩ := z
        have sb := sub_elem u j k (by omega)
        exact ⟨(List.getElem?_eq_some_iff.1 e).1, Q.ty, _, hG _ _ e, by simp only [Addr.to, sub_append, e', Option.bind_some]; exact sb,
          solid_append so e' (still_solid (still_elem u j k (by omega))) sb⟩
      · simp at h
    · simp at h
  all_goals simp at h

theorem start_ok (hi : P.globs.all (fun Q => initOk P Q.ty Q.init) = true) (ns : ∀ Q, Q ∈ P.globs → Q.ty.isSlot = false) (F : Fn) (hF : F.params = []) (fog : Nat → Addr → Nat → Int) (slots : List (Nat × Nat)) (pick : Nat → Nat × Nat → Nat) :
    ∃ W G, World.Good W P ∧ W.S = F.stores ∧ Heap P W G (P.mem fog slots pick) ∧ Vars W G (P.mem fog slots pick) [] F.start := by
  -- What a place for a node will be. Of a kind that there is not, nothing can be made there.
  let kind : Nat × Nat → Ty := fun k => match P.content k.1 k.2 with
    | some t => .slot k.1 k.2 t
    | none => .unit
  let N := P.globs.length + slots.length
  let G : Tys := fun g => (P.globs[g]?).map (·.ty)
  let G₀ : Tys := fun g => if g < P.globs.length then G g else (slots[g - P.globs.length]?).map kind
  let W : World := ⟨N, N, G₀, fun _ _ _ => False, fun _ _ _ => False, fun _ _ r => r.obj < N ∧ SolidA G₀ r, (· < P.globs.length), (· < P.globs.length), F.stores, fun _ => False⟩
  have hG : ∀ g Q, P.globs[g]? = some Q → G g = some Q.ty := fun g Q e => by simp [G, e]
  have inG : ∀ {g U}, G g = some U → g < P.globs.length := fun {g U} e => by
    refine Nat.lt_of_not_le fun l => ?_
    simp [G, l] at e
  have ext : Ext G G₀ := fun g U e => by simp only [G₀, inG e, ite_true]; exact e
  have cell : ∀ o v, (P.mem fog slots pick).cell o = some v → ∃ Q, P.globs[o]? = some Q ∧ v = Q.init ∧ Fits G v Q.ty ∧ v.full = true ∧ ∀ m r, v.has m r → r.obj < P.globs.length ∧ SolidA G r := by
    intro o v e
    simp only [Prog.mem, Option.map_eq_some_iff] at e
    obtain ⟨Q, e, rfl⟩ := e
    exact ⟨Q, e, rfl, initOk_fits hG _ _ (List.all_eq_true.1 hi Q (List.mem_of_getElem? e))⟩
  have sl : ∀ o n j t, G₀ o = some (.slot n j t) → o < N ∧ P.content n j = some t := by
    intro o n j t e
    by_cases l : o < P.globs.length
    · simp only [G₀, l, ite_true, G, Option.map_eq_some_iff] at e
      obtain ⟨Q, e, k⟩ := e
      have := ns Q (List.mem_of_getElem? e)
      rw [k] at this; simp [Ty.isSlot] at this
    · simp only [G₀, l, ite_false, Option.map_eq_some_iff] at e
      obtain ⟨⟨n', j'⟩, e, k⟩ := e
      have lt := (List.getElem?_eq_some_iff.1 e).1
      refine ⟨by simp only [N]; omega, ?_⟩
      simp only [kind] at k
      split at k
      · rename_i c; cases k; exact c
      · simp at k
  refine ⟨W, G, ?_, rfl, ?_, ?_⟩
  · constructor
    · exact Nat.le_add_right _ _
    · exact Nat.le_refl _
    · exact fun g Q e => ext _ _ (hG g Q e)
    · intro o l
      have l : o < P.globs.length + slots.length := l
      by_cases k : o < P.globs.length
      · exact ⟨_, ext _ _ (hG _ _ (List.getElem?_eq_getElem k))⟩
      · exact ⟨kind (slots[o - P.globs.length]'(by omega)), by simp [W, G₀, k, List.getElem?_eq_getElem (show o - P.globs.length < slots.length by omega)]⟩
    · intro o l
      have l : P.globs.length + slots.length ≤ o := l
      simp only [W, G₀, show ¬ o < P.globs.length by omega, ite_false, Option.map_eq_none_iff]
      exact List.getElem?_eq_none_iff.2 (by omega)
    · simp [W]
    · exact fun _ => id
    · exact fun o l => Nat.lt_of_lt_of_le (show o < P.globs.length from l) (Nat.le_add_right _ _)
    · exact sl
    all_goals first
      | (simp [W]; done)
      | exact fun _ _ _ _ => Iff.rfl
  · constructor
    · intro o v e; obtain ⟨Q, e, _, f, _⟩ := cell o v e; exact ⟨Q.ty, hG _ _ e, f⟩
    · exact fun o l k => absurd (show o < N from l) (Nat.not_lt.2 k)
    · intro o l
      have l : P.globs.length + slots.length ≤ o := l
      have : P.globs.length ≤ o := by omega
      simp [G, Prog.mem, this]
    · intro o U e l
      have : N ≤ o := l
      have l : P.globs.length + slots.length ≤ o := l
      simp only [W, G₀, show ¬ o < P.globs.length by omega, ite_false, Option.map_eq_some_iff] at e
      obtain ⟨_, e, _⟩ := e
      have := (List.getElem?_eq_some_iff.1 e).1; omega
    · exact fun o U _ g => ext _ _ g
    · intro o U _ g
      have l := inG g
      have e : (P.mem fog slots pick).cell o = some P.globs[o].init := by simp [Prog.mem, l]
      obtain ⟨_, _, _, _, f, _⟩ := cell o _ e
      exact ⟨_, e, f⟩
    · exact hG
    · exact fun o n j t g => (sl o n j t (ext _ _ g)).1
    · intro o n j t e c
      simp only [Prog.mem] at e
      split at e
      · simp at e
      · rename_i l
        simp only [W, G₀, l, ite_false, e, Option.map_some, kind, c]
    · exact Nat.le_refl _
    · intro o h
      have : o < P.globs.length := h
      exact ⟨P.globs[o].init, by simp [Prog.mem, this]⟩
    · intro o v _ e; obtain ⟨_, _, _, _, l, _⟩ := cell o v e; exact l
    · intro o v m r _ e k
      obtain ⟨_, _, _, _, _, h⟩ := cell o v e
      exact ⟨Nat.lt_of_lt_of_le (h m r k).1 (Nat.le_add_right _ _), (h m r k).2.mono ext⟩
    · exact fun _ _ h => h.elim
  · refine ⟨by simp [Fn.start, hF], by simp, fun x t s m => by simp [Fn.start, hF] at m, ?_⟩
    rintro b m r ⟨x, _, _, _, _, _, a, _⟩; simp [Fn.start, hF] at a

/-- **What the rules take never breaks memory**: whatever comes in, whatever numbers lie in the room of an enum, wherever there is room for
nodes and whichever of them is used again, however long it runs. -/
theorem taken_safe (P : Prog) (h : P.taken = true) : P.Safe := by
  unfold Prog.taken Prog.takenBy at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hi, hf⟩, hm⟩ := h
  have tk : Taken true P := fun f F e => List.all_eq_true.1 hf F (List.mem_of_getElem? e)
  intro inp fog slots pick n
  split at hm
  · rename_i F e
    obtain ⟨W, G, gd, hS, hp, vs⟩ := start_ok hi (fun Q m => by
      have := List.all_eq_true.1 hi Q m
      revert this; cases Q.ty <;> cases Q.init <;> simp [Ty.isSlot, initOk]) F (by simpa using hm) fog slots pick
    have ok := tk _ F e
    unfold fnOk at ok
    rw [Bool.and_eq_true] at ok
    replace ok := ok.2
    split at ok
    · rename_i o so
      have := exec_ok tk inp n W [] G (P.mem fog slots pick) F.start F F.body o gd hp vs hS so
      unfold Prog.run
      rw [e]
      intro b
      simp only [Sat] at this
      simp only at b
      rw [b] at this
      exact this
    · simp at ok
  · simp at hm

end KuCore
