import KuCore.Exps
/-! # Statements, functions, programs: the rules are enough -/
namespace KuCore
variable {W : World} {E : Env} {G : Tys} {P : Prog} {σ : Mem} {A : Ctx}

/-- How a statement ends, and that what is known there is right. -/
def Ends (W : World) (E : Env) (G : Tys) (F : Fn) (o : Out) : Flow → Mem → Prop := fun r σ' =>
  ∃ G', Ext G G' ∧ Heap W G' σ' ∧ match r with
    | .next => ∃ B, o.next = some B ∧ Vars W G' σ' E B
    | .brk => ∃ B, o.brk = some B ∧ Vars W G' σ' E B
    | .cont => ∃ B, o.cont = some B ∧ Vars W G' σ' E B
    | .ret v => Fits G' v F.ret ∧ v.full = true ∧ ∀ m r, v.has m r → (∃ p, p ∈ F.src ∧ (W.D p m r ∨ W.B p m r)) ∨ r.obj < W.ng

/-! ## Contexts -/

theorem leCtx_le : ∀ {A B : Ctx}, leCtx A B = true → LeCtx A B := by
  intro A
  induction A with
  | nil => intro B h; cases B <;> simp [leCtx] at h; exact .refl _
  | cons a A ih =>
    intro B h
    cases B with
    | nil => simp [leCtx] at h
    | cons b B =>
      simp only [leCtx, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨t, s⟩, r⟩ := h
      have k := ih r
      refine ⟨by simp [k.1], fun x u q m => ?_⟩
      cases x with
      | zero =>
        simp at m; subst m
        refine ⟨a.2, by simp only [List.getElem?_cons_zero, Option.some.injEq]; exact Prod.ext t rfl, ?_⟩
        obtain ⟨at', as⟩ := a
        simp only at s ⊢
        cases as <;> cases q <;> simp_all [leSt, LeSt, sub]
      | succ x => simpa using k.2 x u q (by simpa using m)

theorem covers_le {a b : Option Ctx} (h : covers a b = true) {A : Ctx} (e : a = some A) : ∃ B, b = some B ∧ LeCtx A B := by
  subst e
  cases b with
  | none => simp [covers] at h
  | some B => exact ⟨B, rfl, leCtx_le (by simpa [covers] using h)⟩

theorem leO_le {a : Option Ctx} {B : Ctx} (h : leO a B = true) {A : Ctx} (e : a = some A) : LeCtx A B := by
  subst e; exact leCtx_le (by simpa [leO] using h)

theorem World.stOk.pop {o : Nat} {v : Val} {s : St} (h : W.stOk (E ++ [o]) G v s) : W.stOk E G v (popSt E.length s) := by
  cases s with
  | has rs ls =>
    have e : popSt E.length (.has rs ls) = if rs.any (·.at_ == .loc E.length) then .gone else .has rs (ls.filter (·.x != E.length)) := rfl
    rw [e]
    by_cases n : rs.any (·.at_ == .loc E.length) = true
    · rw [ite_eq_left n]; exact h.1
    · rw [ite_eq_right n]
      refine ⟨h.1, fun md r k => ?_⟩
      obtain ⟨q, m, b, f⟩ := h.2 md r k
      refine ⟨q, m, ?_, f⟩
      have ne : q.at_ ≠ .loc E.length := by
        intro e
        exact n (List.any_eq_true.2 ⟨q, m, by simp [e]⟩)
      unfold World.at_ at *
      split at b
      · rename_i x at'
        have lt := (List.getElem?_eq_some_iff.1 b).1
        simp at lt
        have : x ≠ E.length := fun e => ne (by rw [at', e])
        rwa [List.getElem?_append_left (by omega)] at b
      · exact b
      · exact b
      · exact b
  | _ => exact h

/-- The last variable is over, and its object is gone. -/
theorem vars_pop {o : Nat} {B : Ctx} (vs : Vars W G σ (E ++ [o]) B) {σ' : Mem} (e : σ'.cell = fun p => if o ≤ p ∧ p < o + 1 then none else σ.cell p) :
    Vars W G σ' E (pop B) := by
  have len := vs.len
  simp at len
  refine ⟨by simp [pop, ← len], fun x y p a b => vs.inj x y p ?_ ?_, fun x t s m => ?_⟩
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 a).1]; exact a
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 b).1]; exact b
  · simp only [pop, ← len, Nat.add_sub_cancel, List.getElem?_map, Option.map_eq_some_iff] at m
    obtain ⟨⟨t', s'⟩, m, q⟩ := m
    simp at q; obtain ⟨rfl, rfl⟩ := q
    rw [List.getElem?_take] at m
    split at m
    · rename_i lt
      obtain ⟨p, v, ep, b, g, c, k⟩ := vs.var x t' s' m
      rw [List.getElem?_append_left lt] at ep
      have ne : p ≠ o := fun q => by
        have := vs.inj x E.length o (by rw [List.getElem?_append_left lt, ep, q]) (by simp)
        omega
      refine ⟨p, v, ep, b, g, ?_, k.pop⟩
      rw [e]; dsimp only; rw [ite_eq_right (by omega)]; exact c
    · simp at m

/-! ## Objects that come and go -/

def withTys (G : Tys) (o : Nat) (ts : List Ty) : Tys := fun p => if o ≤ p then ts[p - o]? else G p

theorem withTys_ext (hp : Heap W G σ) (ts : List Ty) : Ext G (withTys G σ.next ts) := by
  intro o U h
  have : o < σ.next := Nat.lt_of_not_le fun l => by rw [(hp.none o l).1] at h; simp at h
  simp [withTys, Nat.not_le.2 this, h]

theorem alloc_heap (gd : W.Good P) (hp : Heap W G σ) {ws : List Val} {ts : List Ty} (len : ws.length = ts.length) (f : ∀ (i : Nat) (v : Val) (t : Ty), ws[i]? = some v → ts[i]? = some t → Fits G v t) :
    Heap W (withTys G σ.next ts) { σ with cell := fun o => if σ.next ≤ o then ws[o - σ.next]? else σ.cell o, next := σ.next + ws.length } := by
  have ex := withTys_ext hp ts
  constructor
  · intro o v h
    dsimp only at h
    split at h
    · rename_i l
      have lt := (List.getElem?_eq_some_iff.1 h).1
      have : ts[o - σ.next]? = some ts[o - σ.next] := List.getElem?_eq_getElem _
      exact ⟨ts[o - σ.next], by simp [withTys, l, this], (f _ _ _ h this).mono ex⟩
    · obtain ⟨U, g, k⟩ := hp.fits o v h
      exact ⟨U, ex _ _ g, k.mono ex⟩
  · intro o h
    dsimp only at h
    by_cases l : σ.next ≤ o
    · exact ⟨ts[o - σ.next]'(by omega), by simp [withTys, l, List.getElem?_eq_getElem (show o - σ.next < ts.length by omega)]⟩
    · obtain ⟨U, g⟩ := hp.typed o (by omega); exact ⟨U, ex _ _ g⟩
  · intro o h
    dsimp only at h
    have l : σ.next ≤ o := by omega
    simp only [withTys, l, ite_true]
    exact ⟨List.getElem?_eq_none_iff.2 (by omega), List.getElem?_eq_none_iff.2 (by omega)⟩
  · exact fun o U h => ex _ _ (hp.ext o U h)
  · exact Nat.le_trans hp.base (Nat.le_add_right _ _)
  · intro o h
    obtain ⟨v, e⟩ := hp.live o h
    have : ¬ σ.next ≤ o := fun l => by rw [(hp.none o l).2] at e; simp at e
    exact ⟨v, by simp [this, e]⟩
  · intro o v h e
    dsimp only at e
    split at e
    · rename_i l
      obtain ⟨v, e⟩ := hp.live o (gd.keep o h)
      rw [(hp.none o l).2] at e; simp at e
    · exact hp.keep o v h e
  · intro o v m r h e k
    have : ¬ σ.next ≤ o := by have := hp.base; omega
    simp only [this, ite_false] at e
    exact hp.ok o v m r h e k

theorem free_heap (hp : Heap W G σ) {o n : Nat} (gd : W.Good P) (new : W.base ≤ o) :
    Heap W G { σ with cell := fun p => if o ≤ p ∧ p < o + n then none else σ.cell p } := by
  constructor
  · intro p v h
    dsimp only at h
    split at h
    · simp at h
    · exact hp.fits p v h
  · exact hp.typed
  · intro p h
    refine ⟨(hp.none p h).1, ?_⟩
    dsimp only; split
    · rfl
    · exact (hp.none p h).2
  · exact hp.ext
  · exact hp.base
  · intro p h
    have := gd.live p h
    obtain ⟨v, e⟩ := hp.live p h
    exact ⟨v, by dsimp only; rw [ite_eq_right (by omega)]; exact e⟩
  · intro p v h e
    dsimp only at e
    split at e
    · simp at e
    · exact hp.keep p v h e
  · intro p v m r h e k
    dsimp only at e
    split at e
    · simp at e
    · exact hp.ok p v m r h e k

theorem vars_old (hp : Heap W G σ) (vs : Vars W G σ E A) {σ' : Mem} {G' : Tys} (ex : Ext G G') (e : ∀ o, o < σ.next → σ'.cell o = σ.cell o) :
    Vars W G' σ' E A := by
  refine ⟨vs.len, vs.inj, fun x t s m => ?_⟩
  obtain ⟨o, v, a, b, c, d, k⟩ := vs.var x t s m
  have lt : o < σ.next := Nat.lt_of_not_le fun l => by rw [(hp.none o l).2] at d; simp at d
  refine ⟨o, v, a, b, ex _ _ c, by rw [e o lt, d], ?_⟩
  cases s with
  | has rs ls => exact ⟨k.1, fun m r q => (k.2 m r q).mono (fun _ _ => id) ex fun _ => id⟩
  | _ => exact k

/-- A new variable without a value. -/
theorem vars_push (hp : Heap W G σ) (vs : Vars W G σ E A) (t : Ty) :
    Vars W (withTys G σ.next [t]) { σ with cell := fun o => if σ.next ≤ o then [junkV t][o - σ.next]? else σ.cell o, next := σ.next + [junkV t].length } (E ++ [σ.next]) (A ++ [(t, .empty)]) := by
  have vs1 := vars_old hp vs (σ' := { σ with cell := fun o => if σ.next ≤ o then [junkV t][o - σ.next]? else σ.cell o, next := σ.next + [junkV t].length })
    (withTys_ext hp [t]) (fun o l => by simp [Nat.not_le.2 l])
  have lt : ∀ {x o : Nat}, E[x]? = some o → o < σ.next := by
    intro x o e
    have l : x < A.length := by have := (List.getElem?_eq_some_iff.1 e).1; have := vs.len; omega
    obtain ⟨o', v, e', _, _, c, _⟩ := vs.var x A[x].1 A[x].2 (by simp [l])
    rw [e] at e'; cases e'
    exact Nat.lt_of_not_le fun l => by rw [(hp.none o l).2] at c; simp at c
  have at' : ∀ {x o : Nat}, (E ++ [σ.next])[x]? = some o → (x < E.length ∧ E[x]? = some o) ∨ (x = E.length ∧ o = σ.next) := by
    intro x o e
    have l := (List.getElem?_eq_some_iff.1 e).1
    simp at l
    by_cases k : x < E.length
    · rw [List.getElem?_append_left k] at e; exact .inl ⟨k, e⟩
    · have : x = E.length := by omega
      subst this; simp at e; exact .inr ⟨rfl, e.symm⟩
  refine ⟨by simp [vs.len], fun x y o a b => ?_, fun x u s m => ?_⟩
  · rcases at' a with ⟨_, a⟩ | ⟨a, a'⟩ <;> rcases at' b with ⟨_, b⟩ | ⟨b, b'⟩
    · exact vs.inj x y o a b
    · have := lt a; omega
    · have := lt b; omega
    · omega
  · have l := (List.getElem?_eq_some_iff.1 m).1
    simp at l
    by_cases k : x < A.length
    · rw [List.getElem?_append_left k] at m
      obtain ⟨o, v, a, b, c, d, q⟩ := vs1.var x u s m
      refine ⟨o, v, by rw [List.getElem?_append_left (by have := vs.len; omega)]; exact a, b, c, d, ?_⟩
      cases s with
      | has rs ls =>
        refine ⟨q.1, fun md r z => (q.2 md r z).mono (fun y p e => ?_) (fun _ _ => id) fun _ => id⟩
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]; exact e
      | _ => exact q
    · have : x = A.length := by omega
      subst this; simp at m; obtain ⟨rfl, rfl⟩ := m
      exact ⟨σ.next, junkV t, by rw [← vs.len]; simp, hp.base, by simp [withTys], by simp, trivial⟩

/-- What a function starts with. -/
theorem vars_start {F : Fn} {ws : List Val} (en : Entry W G σ F ws) :
    Vars W (withTys G σ.next F.params) { σ with cell := fun o => if σ.next ≤ o then ws[o - σ.next]? else σ.cell o, next := σ.next + ws.length } (List.range' σ.next ws.length) F.start := by
  have at' : ∀ {x o : Nat}, (List.range' σ.next ws.length)[x]? = some o → x < ws.length ∧ o = σ.next + x := by
    intro x o e
    have l := (List.getElem?_eq_some_iff.1 e).1
    simp at l
    rw [List.getElem?_range' l] at e; simp at e; exact ⟨l, e.symm⟩
  refine ⟨by simp [Fn.start, en.len], fun x y o a b => by have := at' a; have := at' b; omega, fun x t s m => ?_⟩
  simp only [Fn.start, List.getElem?_mapIdx, Option.map_eq_some_iff] at m
  obtain ⟨t', m, e⟩ := m
  simp at e; obtain ⟨rfl, rfl⟩ := e
  have l : x < ws.length := by have := (List.getElem?_eq_some_iff.1 m).1; have := en.len; omega
  have ex := withTys_ext en.heap F.params
  obtain ⟨f, full, r⟩ := en.args x ws[x] t' (by simp [l]) m
  refine ⟨σ.next + x, ws[x], by rw [List.getElem?_range' l]; simp, by rw [en.here.1]; omega, by simp [withTys, m], by simp [l], full, fun md q k => ?_⟩
  exact dens_ofVal (f.mono ex) k ⟨_, List.mem_singleton.2 rfl, r md q k, by simp⟩

end KuCore
