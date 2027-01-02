import KuCore.Stmts
/-! # The last theorem -/
namespace KuCore
set_option linter.unusedSectionVars false
variable [Sigs]
variable {W : World} {E : Env} {G : Tys} {P : Prog} {σ : Mem} {A : Ctx}

/-- The rules take every function, each by itself. -/
def Taken (strict : Bool) (P : Prog) : Prop := ∀ (f : Nat) (F : Fn), P.fns[f]? = some F → fnOk strict P F = true

/-- What this fuel is enough for breaks nothing. -/
def ExecOk (P : Prog) (strict : Bool) (ex : Env → Stmt → M Flow) : Prop :=
  ∀ (W : World) (E : Env) (G : Tys) (σ : Mem) (A : Ctx) (F : Fn) (s : Stmt) (o : Out), W.Good P → Heap P W G σ → Vars W G σ E A → W.S = F.stores →
    stmt true P F A s = some o → Sat (ex E s) σ (Ends P W E G F o)

/-! ## Nobody has to clean up what ends -/

theorem free_sat {o n : Nat} (h : ∀ i, i < n → ∀ v, σ.cell (o + i) = some v → v.owns = false) :
    free o n σ = .ok () { σ with cell := fun p => if o ≤ p ∧ p < o + n then none else σ.cell p } := by
  have : (List.range n).any (fun i => (σ.cell (o + i)).any Val.owns) = false := by
    rw [List.any_eq_false]
    intro i m
    cases e : σ.cell (o + i) with
    | none => simp
    | some v => simp [h i (List.mem_range.1 m) v e]
  simp [free, this]

theorem done_owns (hp : Heap P W G σ) (vs : Vars W G σ E A) {x o : Nat} {p : Ty × St} {v : Val} (a : A[x]? = some p) (d : done p = true) (e : E[x]? = some o) (c : σ.cell o = some v) : v.owns = false := by
  obtain ⟨t, s⟩ := p
  obtain ⟨o', v', e', _, g, c', _⟩ := vs.var x t s a
  rw [e] at e'; cases e'; rw [c] at c'; cases c'
  obtain ⟨U, g', f⟩ := hp.fits _ _ c
  rw [g] at g'; cases g'
  cases z : t.owns
  · exact f.owns z
  · simp only [done, z, Bool.not_true, Bool.false_or, beq_iff_eq] at d
    subst d; exact vs.done x t o v a z e c

theorem all_owns (hp : Heap P W G σ) (vs : Vars W G σ E A) (d : A.all done = true) (x o : Nat) (v : Val) (e : E[x]? = some o) (c : σ.cell o = some v) : v.owns = false := by
  have l : x < A.length := by have := (List.getElem?_eq_some_iff.1 e).1; have := vs.len; omega
  exact done_owns hp vs (List.getElem?_eq_getElem l) (List.all_eq_true.1 d _ (List.getElem_mem l)) e c

theorem ends_owns (hp : Heap P W G σ) {o : Nat} (vs : Vars W G σ (E ++ [o]) A) (d : ends A = true) {v : Val} (c : σ.cell o = some v) : v.owns = false := by
  have len := vs.len
  simp at len
  have l : E.length < A.length := by omega
  refine done_owns hp vs (x := E.length) (List.getElem?_eq_getElem l) (List.all_eq_true.1 d _ ?_) (by simp) c
  rw [← len, Nat.add_sub_cancel, List.drop_eq_getElem_cons l]; exact List.mem_cons_self

/-- The last variable ends. -/
theorem leave_sat (gd : W.Good P) {F : Fn} {o : Nat} (b : W.base ≤ o) {p q : Out} (h : p.pop = some q) {r : Flow} (k : Ends P W (E ++ [o]) G F p r σ) :
    Sat (free o 1) σ fun _ σ' => Ends P W E G F q r σ' := by
  unfold Out.pop at h
  split at h
  case isFalse => simp at h
  rename_i c
  simp only [Bool.and_eq_true] at c
  simp at h; subst h
  obtain ⟨G', ex, hp, k⟩ := k
  have fin : ∀ {m : Option Ctx}, m.all ends = true → (∃ B, m = some B ∧ Vars W G' σ (E ++ [o]) B) →
      free o 1 σ = .ok () { σ with cell := fun p => if o ≤ p ∧ p < o + 1 then none else σ.cell p } ∧ ∃ B, m.map pop = some B ∧ Vars W G' { σ with cell := fun p => if o ≤ p ∧ p < o + 1 then none else σ.cell p } E B := by
    rintro m e ⟨B, rfl, v⟩
    refine ⟨free_sat fun i l w c => ?_, pop B, rfl, vars_pop gd v rfl⟩
    have : i = 0 := by omega
    subst this; exact ends_owns hp v e c
  have hp' := free_heap hp (o := o) (n := 1) gd b
  cases r with
  | next => obtain ⟨f, v⟩ := fin c.1.1 k; simp only [Sat, f]; exact ⟨G', ex, hp', v⟩
  | brk => obtain ⟨f, v⟩ := fin c.1.2 k; simp only [Sat, f]; exact ⟨G', ex, hp', v⟩
  | cont => obtain ⟨f, v⟩ := fin c.2 k; simp only [Sat, f]; exact ⟨G', ex, hp', v⟩
  | ret v =>
    have f := free_sat (σ := σ) (o := o) (n := 1) fun i l w c => by
      have : i = 0 := by omega
      subst this; exact k.2 E.length o w (by simp) c
    simp only [Sat, f]
    refine ⟨G', ex, hp', k.1, fun x q u e c => ?_⟩
    dsimp only at c
    split at c
    · simp at c
    · exact k.2 x q u (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]; exact e) c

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
    have fr : (∀ (x q : Nat) (u : Val), (List.range' σ.next ws.length)[x]? = some q → σ'.cell q = some u → u.owns = false) → free σ.next ws.length σ' = _ := fun h =>
      free_sat fun i l v c => h i (σ.next + i) v (by rw [List.getElem?_range' l]; simp) c
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.or_eq_true, beq_iff_eq] at ok
    cases r with
    | next =>
      obtain ⟨B, e, v⟩ := k
      simp only [Sat, fr (all_owns hp' v (by simpa [e] using ok.1.2))]
      have : F.ret = .unit := by rcases ok.2 with q | q
                                 · rw [q] at e; simp at e
                                 · exact q
      exact ⟨G', ext, hp2, by rw [this]; simp [Fits], rfl, by simp [Val.has]⟩
    | brk => obtain ⟨B, e, _⟩ := k; rw [ok.1.1.1] at e; simp at e
    | cont => obtain ⟨B, e, _⟩ := k; rw [ok.1.1.2] at e; simp at e
    | ret v => simp only [Sat, fr k.2]; exact ⟨G', ext, hp2, k.1⟩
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
    have d : (a.2 != .empty || done a) = true := by
      unfold done; cases h : a.2 <;> simp [h]
    simp [leCtx, leCtx_refl A, this, -Bool.or_eq_true, d]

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
      unfold exec
      have hp1 := alloc_heap gd hp (ws := [junkV t]) (ts := [t]) rfl (fun i v u a b => by cases i <;> simp at a b; subst a; subst b; exact junkV_ok t) (fun u m => by rw [List.mem_singleton.1 m]; simpa using nsl)
      have vs1 := vars_push hp vs t (junkV t) .empty trivial (vs.calm.mono fun m r k => k.elim (fun ⟨⟨_, _, h⟩, _⟩ => by simp at h) id) (fun _ => junkV_owns t)
      refine sat_bind.2 ?_
      show Sat (alloc _) σ _
      simp only [Sat, alloc]
      refine sat_bind.2 ((ih W _ _ _ _ F b p gd hp1 vs1 hS hb).mono fun r σ' k => ?_)
      refine sat_bind.2 ((leave_sat gd hp.base h k).mono fun _ σ'' k => ?_)
      exact k.mono (withTys_ext hp _) (fun _ B e => ⟨B, e, .refl B⟩) (fun _ B e => ⟨B, e, .refl B⟩) (fun _ B e => ⟨B, e, .refl B⟩)
    | set p e =>
      simp only [stmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨g, he, i, pi, h⟩ := h
      split at h
      · simp at h
      rename_i nv
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨B, pu, h⟩ := h
      simp at h; subst h
      unfold exec
      rw [← hS] at he pu
      refine sat_bind.2 ((exp_sat hc inp gd hp vs e he).mono fun v σ' k => ?_)
      obtain ⟨G', ex, hp', vs', f, full, r, cal⟩ := k
      have pl := addr_sat gd hp' vs' p i pi
      refine sat_bind.2 ((pl.and (isVar_sat vs' p pi (pl.mono fun _ _ _ => trivial))).mono fun a σ'' k => ?_)
      obtain ⟨⟨rfl, pl⟩, iv⟩ := k
      have te : g.ty = i.ty := by
        by_cases z : g.ty = i.ty
        · exact z
        · simp [put, z] at pu
      have vac : i.ty.owns = true → ∃ x, p = .var x ∧ ∃ t, g.A[x]? = some (t, .empty) := fun z => by
        simp only [z, Bool.true_and, Bool.not_eq_true', Bool.not_eq_false] at nv
        cases p with
        | var x =>
          refine ⟨x, rfl, ?_⟩
          simp only [vacant] at nv
          cases a : g.A[x]? with
          | none => simp [a] at nv
          | some q => obtain ⟨t, s⟩ := q; simp [a] at nv; exact ⟨t, by rw [nv]⟩
        | _ => simp [vacant] at nv
      refine sat_bind.2 ((store_of (put_here gd hp' vs' (nums_le true p.nums _) pu pl iv f full r cal ?_) ?_).mono fun _ σ'' k => ?_)
      · cases z : i.ty.owns
        · exact .inl (f.owns (te ▸ z))
        · obtain ⟨x, e, _⟩ := vac z; exact .inr (.inr ⟨x, e⟩)
      · intro V y eV gy
        obtain ⟨U, gU, fU⟩ := hp'.fits _ _ eV
        obtain ⟨U', gU', s⟩ := pl.1
        rw [gU] at gU'; cases gU'
        cases z : i.ty.owns
        · exact (fU.part s gy).owns z
        · obtain ⟨x, e, t, a⟩ := vac z
          obtain ⟨ex, wy⟩ := iv x e
          obtain ⟨o', v', e', _, g', _, _⟩ := vs'.var x t _ a
          rw [ex] at e'; cases e'; rw [gU] at g'; cases g'
          rw [wy] at s gy
          simp [Ty.sub] at s; simp [Val.get] at gy; subst gy
          exact vs'.done x _ _ _ a (by rw [s]; exact z) ex eV
      · exact ⟨G', ex, k.1, B, rfl, k.2.1⟩
    | case p j how a b =>
      simp only [stmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨i, pi, u, vr, h⟩ := h
      split at h
      · simp at h
      rename_i fl
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨g, hg, o1, ha, o1', po, o2, hb, h⟩ := h
      split at h
      · rename_i cv
        simp only [Bool.and_eq_true] at cv
        obtain ⟨j0, j1, j2, j3, j4⟩ := join_out h
        obtain ⟨t1, t2, et⟩ := alt_of_variant vr
        unfold exec
        refine sat_bind.2 ((addr_sat gd hp vs p i pi).mono fun q σ' k => ?_)
        obtain ⟨rfl, pl⟩ := k
        refine sat_bind.2 ((peek_fill gd hp vs pl.1 pl.2.2.1 pl.2.1 (by simpa using fl)).mono fun v σ1 k => ?_)
        obtain ⟨rfl, fv, full, wh⟩ := k
        obtain ⟨V, e, gv⟩ := wh (by rw [et]; rfl)
        rw [et] at fv
        cases v <;> simp [Fits, Val.full] at fv full
        rename_i c d e' v
        have fv' : Fits G (.tag c d e' v) i.ty := by rw [et]; exact ⟨fv.1, fv.2.1, by simpa using fv.2.2⟩
        simp only
        split
        · rename_i x gx
          refine sat_bind.2 ((held_ok gd hp vs pl vr hg e gv fv' (by simpa [Val.full] using full) gx).mono fun _ σ1 k => ?_)
          obtain ⟨G1, ex1, hp1, vs1, f1, l1, r1, c1⟩ := k
          generalize named how (q.to (elem j)) x = y at *
          have hp2 := alloc_heap gd hp1 (ws := [y]) (ts := [g.ty]) rfl (fun i v u a b => by cases i <;> simp at a b; subst a; subst b; exact f1) (fun u m => by rw [List.mem_singleton.1 m]; exact held_slot hg)
          have vs2 := vars_push hp1 vs1 g.ty y (.has g.rs g.ls) ⟨l1, r1⟩ (c1.mono fun m r k => k.imp (·.2) id) (by simp)
          refine sat_bind.2 ?_
          show Sat (alloc _) _ _
          simp only [Sat, alloc]
          refine sat_bind.2 ((ih W _ _ _ _ F a o1 gd hp2 vs2 hS ha).mono fun r σ'' k => ?_)
          refine sat_bind.2 ((leave_sat gd hp1.base po k).mono fun _ σ3 out => ?_)
          exact out.mono (o' := o) (fun _ _ g => withTys_ext hp1 _ _ _ (ex1 _ _ g)) (fun _ B e => by rw [j0]; exact covers_le cv.1 e) (fun _ => j1) (fun _ => j3)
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
      obtain ⟨g, hg, o1, ha, o1', po, o2, hb, h⟩ := h
      split at h
      · rename_i cv
        simp only [Bool.and_eq_true] at cv
        obtain ⟨j0, j1, j2, j3, j4⟩ := join_out h
        unfold exec
        refine sat_bind.2 ((addr_sat gd hp vs p i pi).mono fun q' σ' k => ?_)
        obtain ⟨rfl, pl⟩ := k
        refine sat_bind.2 ((load_fill gd hp vs (by rw [q]; rfl) pl.1 pl.2.2.1 pl.2.1 fl.1).mono fun v σ1 k => ?_)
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
        have ld : peek ⟨w, []⟩ σ1 = .ok (.pair (.kind n i') (.pair d x)) σ1 := by simp [peek, eV, Val.get, fV]
        refine sat_bind.2 ?_
        show Sat (peek _) _ _
        simp only [Sat, ld]
        by_cases ij : i' = j
        · subst ij
          rw [hu] at hu'; cases hu'
          simp only [ite_true]
          obtain ⟨G1, ex1, hp1, vs1, f1, l1, r1, c1⟩ := seen_ok gd hp vs gw eV (place_le true A p.nums i.x i.way false true) hg
          have nsl := seen_slot fl.2 hg
          have no : (how.isNone && x.owns) = false := by
            cases how with
            | some _ => rfl
            | none =>
              simp only [seen, Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
              obtain ⟨_, _, hg⟩ := hg
              split at hg
              · exact fc.2.owns (copy_owns ‹_›)
              · simp at hg
          simp only [no, Bool.false_eq_true, ite_false]
          generalize named how ⟨w, [true, true]⟩ x = y at *
          have hp2 := alloc_heap gd hp1 (ws := [y]) (ts := [g.ty]) rfl (fun i v u a b => by cases i <;> simp at a b; subst a; subst b; exact f1) (fun u m => by rw [List.mem_singleton.1 m]; exact nsl)
          have vs2 := vars_push hp1 vs1 g.ty y (.has g.rs g.ls) ⟨l1, r1⟩ (c1.mono fun m r k => k.imp (·.2) id) (by simp)
          refine sat_bind.2 ?_
          show Sat (alloc _) _ _
          simp only [Sat, alloc]
          refine sat_bind.2 ((ih W _ _ _ _ F a o1 gd hp2 vs2 hS ha).mono fun r σ'' k => ?_)
          refine sat_bind.2 ((leave_sat gd hp1.base po k).mono fun _ σ3 out => ?_)
          exact out.mono (o' := o) (fun _ _ g => withTys_ext hp1 _ _ _ (ex1 _ _ g)) (fun _ B e => by rw [j0]; exact covers_le cv.1 e) (fun _ => j1) (fun _ => j3)
        · simp only [ij, ite_false]
          refine (ih W E G _ _ F b o2 gd hp (vs.le (place_le ..)) hS hb).mono fun r σ'' k => ?_
          exact k.mono (fun _ _ => id) (fun _ B e => by rw [j0]; exact covers_le cv.2 e) (fun _ => j2) (fun _ => j4)
      · simp at h
    | split x b =>
      simp only [stmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨pt, q⟩, ax, h⟩ := h
      simp only at h
      split at h
      case h_2 => simp at h
      rename_i s t
      split at h
      · simp at h
      rename_i nsl
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at nsl
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨⟨B, u, w⟩, hv, p, hb, p1, po1, po⟩ := h
      unfold exec
      refine sat_bind.2 ((halve_sat gd hp vs ax hv).mono fun v σ1 k => ?_)
      obtain ⟨hp1, vs1, y, z, rfl, fy, fz, oy, oz, nu, nw, cal⟩ := k
      simp only
      have hp2 := alloc_heap gd hp1 (ws := [y]) (ts := [s]) rfl (fun i v u a b => by cases i <;> simp at a b; subst a; subst b; exact fy) (fun u m => by rw [List.mem_singleton.1 m]; exact nsl.1)
      have vs2 := vars_push hp1 vs1 s y u oy (cal.mono fun m r k => k.imp id .inr) (fun h => absurd h nu)
      refine sat_bind.2 ?_
      show Sat (alloc _) _ _
      simp only [Sat, alloc]
      have ex1 := withTys_ext hp1 [s]
      have same : ∀ o, o < σ1.next → (if σ1.next ≤ o then [y][o - σ1.next]? else σ1.cell o) = σ1.cell o := fun o l => by simp [Nat.not_le.2 l]
      have up : ∀ (x o : Nat), E[x]? = some o → (E ++ [σ1.next])[x]? = some o := fun x o e => by
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]; exact e
      generalize hσ : ({ σ1 with cell := fun o => if σ1.next ≤ o then [y][o - σ1.next]? else σ1.cell o, next := σ1.next + [y].length } : Mem) = σ2 at *
      have same : ∀ o, o < σ1.next → σ2.cell o = σ1.cell o := by subst hσ; exact same
      have oz2 : W.stOk (E ++ [σ1.next]) (withTys G σ1.next [s]) σ2 z w := by
        cases w with
        | has rs ls => exact ⟨oz.1, fun m q k => by
            obtain ⟨n1, n2, n3⟩ := oz.2 m q k
            exact ⟨n1.mono up ex1 fun _ => id, n2.same hp1 ex1 same, n3.mono up ex1 fun _ h _ => h⟩⟩
        | _ => exact oz
      have cal2 : Calm (withTys G σ1.next [s]) fun m r => ((∃ rs ls, w = .has rs ls) ∧ z.has m r) ∨ Held σ2 (E ++ [σ1.next]) (B ++ [(s, u)]) m r := by
        have back2 : ∀ m r, Held σ2 (E ++ [σ1.next]) (B ++ [(s, u)]) m r → ((∃ rs ls, u = .has rs ls) ∧ y.has m r) ∨ Held σ1 E B m r := by
          rintro m q ⟨x', t', rs, ls, o, w', a, e, c, k⟩
          have l := (List.getElem?_eq_some_iff.1 e).1
          simp at l
          by_cases lt : x' < E.length
          · rw [List.getElem?_append_left lt] at e
            rw [List.getElem?_append_left (by have := vs1.len; omega)] at a
            obtain ⟨o', v', e', _, _, c', _⟩ := vs1.var x' t' _ a
            rw [e] at e'; cases e'
            have lo : o < σ1.next := Nat.lt_of_not_le fun l => by rw [(hp1.none o l).2] at c'; simp at c'
            rw [same o lo] at c
            exact .inr ⟨x', t', rs, ls, o, w', a, e, c, k⟩
          · have : x' = E.length := by omega
            subst this; simp at e; subst e; subst hσ; simp at c; subst c
            rw [vs1.len] at a; simp at a
            exact .inl ⟨⟨rs, ls, a.2⟩, k⟩
        have ty : ∀ m b, ((∃ rs ls, u = .has rs ls) ∧ y.has m b) ∨ ((∃ rs ls, w = .has rs ls) ∧ z.has m b) ∨ Held σ1 E B m b → ∃ t, Typed G b t := by
          rintro m b (⟨⟨rs, ls, rfl⟩, h⟩ | ⟨⟨rs, ls, rfl⟩, h⟩ | h)
          · obtain ⟨_, U, t, _, g, s, _⟩ := (oy.2 _ _ h).2.1; exact ⟨t, U, g, s⟩
          · obtain ⟨_, U, t, _, g, s, _⟩ := (oz.2 _ _ h).2.1; exact ⟨t, U, g, s⟩
          · obtain ⟨_, U, t, _, g, s, _⟩ := (h.near vs1).1; exact ⟨t, U, g, s⟩
        intro b m q hb hq hu
        have hb : ((∃ rs ls, u = .has rs ls) ∧ y.has true b) ∨ ((∃ rs ls, w = .has rs ls) ∧ z.has true b) ∨ Held σ1 E B true b := hb.elim (fun k => .inr (.inl k)) fun k => (back2 _ _ k).imp id .inr
        have hq : ((∃ rs ls, u = .has rs ls) ∧ y.has m q) ∨ ((∃ rs ls, w = .has rs ls) ∧ z.has m q) ∨ Held σ1 E B m q := hq.elim (fun k => .inr (.inl k)) fun k => (back2 _ _ k).imp id .inr
        obtain ⟨_, ty⟩ := ty _ _ hb
        exact cal b m q hb hq (hu.back ex1 ty)
      have fz := fz.mono ex1
      have hp3 := alloc_heap gd hp2 (ws := [z]) (ts := [t]) rfl (fun i v u a b => by cases i <;> simp at a b; subst a; subst b; exact fz) (fun u m => by rw [List.mem_singleton.1 m]; exact nsl.2)
      have vs3 := vars_push hp2 vs2 t z w oz2 cal2 (fun h => absurd h nw)
      refine sat_bind.2 ?_
      show Sat (alloc _) _ _
      simp only [Sat, alloc]
      refine sat_bind.2 ((ih W _ _ _ _ F b p gd hp3 vs3 hS hb).mono fun r σ'' k => ?_)
      refine sat_bind.2 ((leave_sat gd hp2.base po1 k).mono fun _ σ3 k => ?_)
      have k : Ends P W (E ++ [σ1.next]) (withTys G σ1.next [s]) F p1 r σ3 := k.mono (withTys_ext hp2 _) (fun _ B e => ⟨B, e, .refl B⟩) (fun _ B e => ⟨B, e, .refl B⟩) (fun _ B e => ⟨B, e, .refl B⟩)
      refine sat_bind.2 ((leave_sat gd hp1.base po k).mono fun _ σ4 k => ?_)
      exact k.mono ex1 (fun _ B e => ⟨B, e, .refl B⟩) (fun _ B e => ⟨B, e, .refl B⟩) (fun _ B e => ⟨B, e, .refl B⟩)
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
        refine sat_bind.2 ((take_sat gd hp vs tk').mono fun v σ' k => ?_)
        obtain ⟨hp, vs, f, full, r, _⟩ := k
        refine ⟨G, fun _ _ => id, hp, ⟨c.1 ▸ f, full, fun md q k => ?_⟩, all_owns hp vs c.2.2⟩
        obtain ⟨z, m, at_, _⟩ := (r md q k).1.1
        have := List.all_eq_true.1 c.2.1 z m
        unfold World.at_ at at_
        split at at_ <;> rename_i e <;> simp only [e] at this
        · simp at this
        · exact .inl ⟨_, by simpa using this, .inl at_⟩
        · exact .inl ⟨_, by simpa using this, .inr at_⟩
        · exact .inr at_
      · simp at h

/-! ## The start -/

theorem initOk_fits {G : Tys} (hs : ∀ f t n, Sigs.ok f t n ↔ P.fits f t n = true) (hG : ∀ g Q, P.globs[g]? = some Q → G g = some Q.ty) (t : Ty) (v : Val) (h : initOk P t v = true) :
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
  case case12 k n f t v ih =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨_, c⟩, ct⟩, no⟩, pl⟩, h⟩ := h
    obtain ⟨f, l, r⟩ := ih h
    exact ⟨⟨⟨(hs _ _ _).2 c, ct⟩, no, fun _ => pl, f⟩, l, r⟩
  case case13 m t m' a n =>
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

theorem start_ok (hs : ∀ f t n, Sigs.ok f t n ↔ P.fits f t n = true) (hi : P.globs.all (fun Q => initOk P Q.ty Q.init) = true) (ns : ∀ Q, Q ∈ P.globs → Q.ty.isSlot = false) (F : Fn) (hF : F.params = []) (fog : Nat → Addr → Nat → Int) (slots : List (Nat × Nat)) (pick : Nat → Nat × Nat → Nat) :
    ∃ W G, World.Good W P ∧ W.S = F.stores ∧ Heap P W G (P.mem fog slots pick) ∧ Vars W G (P.mem fog slots pick) [] F.start := by
  -- What a place for a node will be. Of a kind that there is not, nothing can be made there.
  let kind : Nat × Nat → Ty := fun k => match P.content k.1 k.2 with
    | some t => .slot k.1 k.2 t
    | none => .unit
  let N := P.globs.length + slots.length
  let G : Tys := fun g => (P.globs[g]?).map (·.ty)
  let G₀ : Tys := fun g => if g < P.globs.length then G g else (slots[g - P.globs.length]?).map kind
  let W : World := ⟨N, N, G₀, fun _ _ _ => False, fun _ _ _ => False, fun _ _ r => r.obj < N ∧ SolidA G₀ r, (· < P.globs.length), fun _ => False, (· < P.globs.length), F.stores, fun _ => False⟩
  have hG : ∀ g Q, P.globs[g]? = some Q → G g = some Q.ty := fun g Q e => by simp [G, e]
  have inG : ∀ {g U}, G g = some U → g < P.globs.length := fun {g U} e => by
    refine Nat.lt_of_not_le fun l => ?_
    simp [G, l] at e
  have ext : Ext G G₀ := fun g U e => by simp only [G₀, inG e, ite_true]; exact e
  have cell : ∀ o v, (P.mem fog slots pick).cell o = some v → ∃ Q, P.globs[o]? = some Q ∧ v = Q.init ∧ Fits G v Q.ty ∧ v.full = true ∧ ∀ m r, v.has m r → r.obj < P.globs.length ∧ SolidA G r := by
    intro o v e
    simp only [Prog.mem, Option.map_eq_some_iff] at e
    obtain ⟨Q, e, rfl⟩ := e
    exact ⟨Q, e, rfl, initOk_fits hs hG _ _ (List.all_eq_true.1 hi Q (List.mem_of_getElem? e))⟩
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
    · exact fun _ _ _ => (hs _ _ _).1
    · exact fun _ _ _ => (hs _ _ _).2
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
    · exact fun o v h => h.elim
    · intro o v m r _ e k
      obtain ⟨_, _, _, _, _, h⟩ := cell o v e
      exact ⟨Nat.lt_of_lt_of_le (h m r k).1 (Nat.le_add_right _ _), (h m r k).2.mono ext⟩
    · exact fun _ _ h => h.elim
  · refine ⟨by simp [Fn.start, hF], by simp, fun x t s m => by simp [Fn.start, hF] at m, fun x t o v m => by simp [Fn.start, hF] at m, ?_⟩
    rintro b m r ⟨x, _, _, _, _, _, a, _⟩; simp [Fn.start, hF] at a

omit [Sigs] in
/-- **What the rules take never breaks memory**: whatever comes in, whatever numbers lie in the room of an enum, wherever there is room for
nodes and whichever of them is used again, however long it runs. -/
theorem taken_safe (P : Prog) (h : P.taken = true) : P.Safe := by
  letI : Sigs := ⟨fun f t n => P.fits f t n = true⟩
  unfold Prog.taken Prog.takenBy at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hi, hf⟩, hm⟩ := h
  have tk : Taken true P := fun f F e => List.all_eq_true.1 hf F (List.mem_of_getElem? e)
  intro inp fog slots pick n
  split at hm
  · rename_i F e
    obtain ⟨W, G, gd, hS, hp, vs⟩ := start_ok (fun _ _ _ => Iff.rfl) hi (fun Q m => by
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
