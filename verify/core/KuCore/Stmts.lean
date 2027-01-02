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
    | .ret v => Fits G' v F.ret ∧ v.full = true ∧ ∀ m r, v.has m r → (∃ p, p ∈ F.src ∧ (W.D p m r ∨ W.B p m r)) ∨ (r.obj < W.ng ∧ SolidA W.G₀ r)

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
        cases as <;> cases q <;> simp_all [leSt, LeSt, sub] <;> exact fun q m _ => s.2 q m
      | succ x => simpa using k.2 x u q (by simpa using m)

theorem covers_le {a b : Option Ctx} (h : covers a b = true) {A : Ctx} (e : a = some A) : ∃ B, b = some B ∧ LeCtx A B := by
  subst e
  cases b with
  | none => simp [covers] at h
  | some B => exact ⟨B, rfl, leCtx_le (by simpa [covers] using h)⟩

theorem leO_le {a : Option Ctx} {B : Ctx} (h : leO a B = true) {A : Ctx} (e : a = some A) : LeCtx A B := by
  subst e; exact leCtx_le (by simpa [leO] using h)

/-- What there was is there still. -/
theorem Live.same {G' : Tys} {σ' : Mem} (hp : Heap W G σ) (ex : Ext G G') (e : ∀ o, o < σ.next → σ'.cell o = σ.cell o) {r : Addr} (h : Live G σ r) : Live G' σ' r := by
  obtain ⟨v, U, t, c, g, s⟩ := h
  have lt : r.obj < σ.next := Nat.lt_of_not_le fun l => by rw [(hp.none _ l).2] at c; simp at c
  exact ⟨v, U, t, by rw [e _ lt, c], ex _ _ g, s⟩

/-- The last variable is over, and its object is gone. -/
theorem vars_pop (gd : W.Good P) {o : Nat} {B : Ctx} (vs : Vars W G σ (E ++ [o]) B) {σ' : Mem} (e : σ'.cell = fun p => if o ≤ p ∧ p < o + 1 then none else σ.cell p) :
    Vars W G σ' E (pop B) := by
  have len := vs.len
  simp at len
  have bo : W.base ≤ o := own_new vs (x := E.length) (by simp)
  have get : ∀ {x : Nat} {t : Ty} {s : St}, (pop B)[x]? = some (t, s) → ∃ s', B[x]? = some (t, s') ∧ s = popSt E.length s' ∧ x < E.length := by
    intro x t s m
    simp only [pop, ← len, Nat.add_sub_cancel, List.getElem?_map, Option.map_eq_some_iff] at m
    obtain ⟨⟨t', s'⟩, m, q⟩ := m
    simp at q; obtain ⟨rfl, rfl⟩ := q
    rw [List.getElem?_take] at m
    split at m
    · exact ⟨s', m, rfl, ‹_›⟩
    · simp at m
  have other : ∀ {x p : Nat}, x < E.length → E[x]? = some p → p ≠ o := fun {x p} lt ep q => by
    have := vs.inj x E.length o (by rw [List.getElem?_append_left lt, ep, q]) (by simp)
    omega
  have has : ∀ {s' : St} {rs : List Root} {ls : List Loan}, .has rs ls = popSt E.length s' → ∃ ks, s' = .has rs ks ∧ ls = ks.filter (·.x != E.length) ∧ ∀ q, q ∈ rs → q.at_ ≠ .loc E.length := by
    intro s' rs ls h
    cases s' with
    | has qs ks =>
      simp only [popSt] at h
      split at h
      · simp at h
      · rename_i n
        simp at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨ks, rfl, rfl, fun q m e => n (List.any_eq_true.2 ⟨q, m, by simp [e]⟩)⟩
    | _ => simp [popSt] at h
  refine ⟨by simp [pop, ← len], fun x y p a b => vs.inj x y p ?_ ?_, fun x t s m => ?_, ?_⟩
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 a).1]; exact a
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 b).1]; exact b
  · obtain ⟨s', m, es, lt⟩ := get m
    obtain ⟨p, v, ep, b, g, c, k⟩ := vs.var x t s' m
    rw [List.getElem?_append_left lt] at ep
    have ne := other lt ep
    refine ⟨p, v, ep, b, g, by rw [e]; dsimp only; rw [ite_eq_right (by omega)]; exact c, ?_⟩
    cases s with
    | empty => trivial
    | gone =>
      cases s' with
      | empty => simp [popSt] at es
      | gone => exact k
      | has => exact k.1
    | has rs ls =>
      obtain ⟨ks, rfl, rfl, no⟩ := has es
      refine ⟨k.1, fun md r h => ?_⟩
      obtain ⟨⟨q, m, b', f⟩, lv, cv⟩ := k.2 md r h
      have at' : W.at_ E q.at_ md r := by
        unfold World.at_ at *
        split at b'
        · rename_i x at'
          have lt := (List.getElem?_eq_some_iff.1 b').1
          simp at lt
          have : x ≠ E.length := fun e => no q m (by rw [at', e])
          rwa [List.getElem?_append_left (by omega)] at b'
        all_goals exact b'
      have ro : r.obj ≠ o := by
        unfold World.at_ at at'
        split at at'
        · exact other (List.getElem?_eq_some_iff.1 at').1 at'
        · have := Good.obj gd (.inl at'); omega
        · have := Good.obj gd (.inr at'); omega
        · have := at'.1; have := gd.ngb; omega
      refine ⟨⟨q, m, at', f⟩, ?_, fun o' => ?_⟩
      · obtain ⟨w, U, u, c, g⟩ := lv
        exact ⟨w, U, u, by rw [e]; dsimp only; rw [ite_eq_right (by omega)]; exact c, g⟩
      · obtain ⟨l, U, mem, el, k⟩ := cv o'
        have lt := (List.getElem?_eq_some_iff.1 el).1
        simp at lt
        have ne : l.x ≠ E.length := fun h => by rw [h] at el; simp at el; exact ro el.symm
        exact ⟨l, U, List.mem_filter.2 ⟨mem, by simpa using ne⟩, by rwa [List.getElem?_append_left (by omega)] at el, k⟩
  · refine vs.calm.mono ?_
    rintro m r ⟨x, t, rs, ls, p, v, a, ep, c, k⟩
    obtain ⟨s', a, es, lt⟩ := get a
    obtain ⟨ks, rfl, _, _⟩ := has es
    have ne := other lt ep
    rw [e] at c; dsimp only at c; rw [ite_eq_right (by omega)] at c
    exact ⟨x, t, rs, ks, p, v, a, by rw [List.getElem?_append_left lt]; exact ep, c, k⟩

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
  · exact fun r k => (hp.valid r k).same hp ex fun o l => by simp [Nat.not_le.2 l]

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
  · intro r k
    have := gd.oldK r k
    obtain ⟨v, U, t, c, g⟩ := hp.valid r k
    exact ⟨v, U, t, by dsimp only; rw [ite_eq_right (by omega)]; exact c, g⟩

/-- There are more objects now. -/
theorem vars_old (hp : Heap W G σ) (vs : Vars W G σ E A) {σ' : Mem} {G' : Tys} (ex : Ext G G') (e : ∀ o, o < σ.next → σ'.cell o = σ.cell o) :
    Vars W G' σ' E A := by
  have lt : ∀ {o : Nat} {v : Val}, σ.cell o = some v → o < σ.next := fun d => Nat.lt_of_not_le fun l => by rw [(hp.none _ l).2] at d; simp at d
  refine ⟨vs.len, vs.inj, fun x t s m => ?_, ?_⟩
  · obtain ⟨o, v, a, b, c, d, k⟩ := vs.var x t s m
    refine ⟨o, v, a, b, ex _ _ c, by rw [e o (lt d), d], ?_⟩
    cases s with
    | has rs ls => exact ⟨k.1, fun m r q => ⟨(k.2 m r q).1.mono (fun _ _ => id) ex fun _ => id, (k.2 m r q).2.1.same hp ex e, (k.2 m r q).2.2.mono (fun _ _ => id) ex fun _ h _ => h⟩⟩
    | _ => exact k
  · have back : ∀ m r, Held σ' E A m r → Held σ E A m r := by
      rintro m r ⟨x, t, rs, ls, o, v, a, b, c, k⟩
      obtain ⟨o', v', b', _, _, c', _⟩ := vs.var x t _ a
      rw [b] at b'; cases b'
      rw [e o (lt c'), c'] at c; cases c
      exact ⟨x, t, rs, ls, o, v, a, b, c', k⟩
    intro b m r hb hr hu
    obtain ⟨_, U, t, _, g, s, _⟩ := ((back _ _ hb).near vs).1
    exact vs.calm b m r (back _ _ hb) (back _ _ hr) (hu.back ex ⟨U, g, s⟩)

/-- A new variable with this value, of which that is known. -/
theorem vars_push (hp : Heap W G σ) (vs : Vars W G σ E A) (t : Ty) (v : Val) (s : St) (ok : W.stOk E G σ v s) (cal : Calm G fun m r => ((∃ rs ls, s = .has rs ls) ∧ v.has m r) ∨ Held σ E A m r) :
    Vars W (withTys G σ.next [t]) { σ with cell := fun o => if σ.next ≤ o then [v][o - σ.next]? else σ.cell o, next := σ.next + [v].length } (E ++ [σ.next]) (A ++ [(t, s)]) := by
  have ex := withTys_ext hp [t]
  have same : ∀ o, o < σ.next → (if σ.next ≤ o then [v][o - σ.next]? else σ.cell o) = σ.cell o := fun o l => by simp [Nat.not_le.2 l]
  have vs1 := vars_old hp vs (σ' := { σ with cell := fun o => if σ.next ≤ o then [v][o - σ.next]? else σ.cell o, next := σ.next + [v].length }) ex same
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
  have up : ∀ (x o : Nat), E[x]? = some o → (E ++ [σ.next])[x]? = some o := fun x o e => by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]; exact e
  refine ⟨by simp [vs.len], fun x y o a b => ?_, fun x u s' m => ?_, ?_⟩
  · rcases at' a with ⟨_, a⟩ | ⟨a, a'⟩ <;> rcases at' b with ⟨_, b⟩ | ⟨b, b'⟩
    · exact vs.inj x y o a b
    · have := lt a; omega
    · have := lt b; omega
    · omega
  · have l := (List.getElem?_eq_some_iff.1 m).1
    simp at l
    by_cases k : x < A.length
    · rw [List.getElem?_append_left k] at m
      obtain ⟨o, v, a, b, c, d, q⟩ := vs1.var x u s' m
      refine ⟨o, v, up _ _ a, b, c, d, ?_⟩
      cases s' with
      | has rs ls =>
        exact ⟨q.1, fun m r z => ⟨(q.2 m r z).1.mono up (fun _ _ => id) fun _ => id, (q.2 m r z).2.1, (q.2 m r z).2.2.mono up (fun _ _ => id) fun _ h _ => h⟩⟩
      | _ => exact q
    · have : x = A.length := by omega
      subst this; simp at m; obtain ⟨rfl, rfl⟩ := m
      refine ⟨σ.next, v, by rw [← vs.len]; simp, hp.base, by simp [withTys], by simp, ?_⟩
      cases s with
      | has rs ls =>
        exact ⟨ok.1, fun m r z => ⟨(ok.2 m r z).1.mono up ex fun _ => id, (ok.2 m r z).2.1.same hp ex same, (ok.2 m r z).2.2.mono up ex fun _ h _ => h⟩⟩
      | _ => exact ok
  · have back : ∀ m r, Held { σ with cell := fun o => if σ.next ≤ o then [v][o - σ.next]? else σ.cell o, next := σ.next + [v].length } (E ++ [σ.next]) (A ++ [(t, s)]) m r →
        ((∃ rs ls, s = .has rs ls) ∧ v.has m r) ∨ Held σ E A m r := by
      rintro m r ⟨x, u, rs, ls, o, w, a, b, c, k⟩
      dsimp only at c
      rcases at' b with ⟨l, b⟩ | ⟨rfl, rfl⟩
      · rw [List.getElem?_append_left (by have := vs.len; omega)] at a
        rw [same o (lt b)] at c
        exact .inr ⟨x, u, rs, ls, o, w, a, b, c, k⟩
      · rw [vs.len] at a; simp at a; simp at c; subst c
        exact .inl ⟨⟨rs, ls, a.2⟩, k⟩
    intro b m r hb hr hu
    have ty : ∃ t, Typed G b t := by
      rcases back _ _ hb with ⟨⟨rs, ls, rfl⟩, h⟩ | h
      · obtain ⟨_, U, t, _, g, s, _⟩ := (ok.2 _ _ h).2.1; exact ⟨t, U, g, s⟩
      · obtain ⟨_, U, t, _, g, s, _⟩ := (h.near vs).1; exact ⟨t, U, g, s⟩
    obtain ⟨_, ty⟩ := ty
    exact cal b m r (back _ _ hb) (back _ _ hr) (hu.back ex ty)

/-- What a function starts with. -/
theorem vars_start (gd : W.Good P) {F : Fn} {ws : List Val} (en : Entry W G σ F ws) :
    Vars W (withTys G σ.next F.params) { σ with cell := fun o => if σ.next ≤ o then ws[o - σ.next]? else σ.cell o, next := σ.next + ws.length } (List.range' σ.next ws.length) F.start := by
  have at' : ∀ {x o : Nat}, (List.range' σ.next ws.length)[x]? = some o → x < ws.length ∧ o = σ.next + x := by
    intro x o e
    have l := (List.getElem?_eq_some_iff.1 e).1
    simp at l
    rw [List.getElem?_range' l] at e; simp at e; exact ⟨l, e.symm⟩
  have ex := withTys_ext en.heap F.params
  have get : ∀ {x : Nat} {t : Ty} {s : St}, F.start[x]? = some (t, s) → F.params[x]? = some t ∧ s = .has (ofVal t [⟨.par x, true⟩]) [] ∧ ∃ l : x < ws.length, True := by
    intro x t s m
    simp only [Fn.start, List.getElem?_mapIdx, Option.map_eq_some_iff] at m
    obtain ⟨t', m, e⟩ := m
    simp at e; obtain ⟨rfl, rfl⟩ := e
    exact ⟨m, rfl, by have := (List.getElem?_eq_some_iff.1 m).1; have := en.len; omega, trivial⟩
  refine ⟨by simp [Fn.start, en.len], fun x y o a b => by have := at' a; have := at' b; omega, fun x t s m => ?_, ?_⟩
  · obtain ⟨m1, rfl, l, _⟩ := get m
    clear m
    have m := m1
    obtain ⟨f, full, r⟩ := en.args x ws[x] t (by simp [l]) m
    refine ⟨σ.next + x, ws[x], by rw [List.getElem?_range' l]; simp, by rw [en.here.1]; omega, by simp [withTys, m], by simp [l], full, fun md q k => ⟨?_, ?_, ?_⟩⟩
    · exact dens_ofVal (f.mono ex) k ⟨_, List.mem_singleton.2 rfl, r md q k, by simp⟩
    · exact (en.heap.valid q (gd.known _ _ _ (.inl (r md q k)))).same en.heap ex fun o l => by simp [Nat.not_le.2 l]
    · exact .old (Good.obj gd (.inl (r md q k)))
  · have back : ∀ m r, Held { σ with cell := fun o => if σ.next ≤ o then ws[o - σ.next]? else σ.cell o, next := σ.next + ws.length } (List.range' σ.next ws.length) F.start m r → ∃ p, W.D p m r := by
      rintro m r ⟨x, t, rs, ls, o, v, a, b, c, k⟩
      obtain ⟨a, _, l, _⟩ := get a
      obtain ⟨_, rfl⟩ := at' b
      simp [l] at c; subst c
      exact ⟨x, (en.args x ws[x] t (by simp [l]) a).2.2 m r k⟩
    intro b m r hb hr hu
    obtain ⟨p, hb⟩ := back _ _ hb
    obtain ⟨q, hr⟩ := back _ _ hr
    obtain ⟨_, U, t, _, g, s, _⟩ := en.heap.valid b (gd.known _ _ _ (.inl hb))
    exact gd.apart p b r (.inl hb) (gd.known _ _ _ (.inl hr)) ((hu.back ex ⟨U, g, s⟩).old gd en.heap (Good.obj gd (.inl hb)))

/-! ## Names for what is in an enum -/

theorem variant_sub : ∀ {t u : Ty} {j : Nat}, t.variant j = some u → t.sub (elem j) = some u := by
  intro t u j h
  fun_induction Ty.variant t j
  · simpa [elem, Ty.sub] using h
  · rename_i ih; simpa [elem, List.replicate_succ, Ty.sub] using ih h
  · simp at h

theorem variant_nums {t u : Ty} {j : Nat} (h : t.variant j = some u) (l : t.loose = true) : u.nums = true := by
  fun_induction Ty.variant t j <;> simp_all [Ty.loose]

theorem get_append {v x y : Val} {w w' : List Bool} (h : v.get w = some x) (k : x.get w' = some y) : v.get (w ++ w') = some y := by
  fun_induction Val.get v w <;> simp_all [Val.get]

theorem alt_of_variant {t u : Ty} {j : Nat} (h : t.variant j = some u) : ∃ a b, t = .alt a b := by
  cases t with
  | alt a b => exact ⟨a, b, rfl⟩
  | _ => cases j <;> simp [Ty.variant] at h

/-- The variant is there: then the name is what the rules say. -/
theorem held_ok (gd : W.Good P) (hp : Heap W G σ) (vs : Vars W G σ E A) {i : PI} {a : Addr} (pl : PlaceOk W E G σ A i a) {u : Ty} {j : Nat} (vr : i.ty.variant j = some u) {how : Option Bool} {xs : List Nat}
    {g : Given} (h : held true A i u how (nums true A xs) (touch true (nums true A xs) i.x i.way false true) = some g) {V v x : Val} (e : σ.cell a.obj = some V) (gv : V.get a.way = some v)
    (fv : Fits G v i.ty) (full : v.full = true) (gx : v.get (elem j) = some x) : GivenOk W E G g (named how (a.to (elem j)) x) σ := by
  have sb := variant_sub vr
  have ty := pl.1
  have fx := fv.part sb gx
  unfold held at h
  cases how with
  | some m =>
    change (if m && !i.w || !(i.ty.loose || i.own) then none else _) = _ at h
    split at h
    · simp at h
    rename_i c
    simp at h; subst h
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', not_or, not_and, Bool.not_eq_false, Bool.or_eq_false_iff] at c
    have mw : m = true → i.w = true := c.1
    have lo : i.ty.loose = true ∨ i.own = true := by
      cases h1 : i.ty.loose
      · exact .inr (c.2 h1)
      · exact .inl rfl
    have so : i.ty.loose = true → i.ty.solid (elem j) = true := fun l => by
      obtain ⟨s, t, e⟩ := alt_of_variant vr
      have : ∃ d w, elem j = d :: w := by cases j <;> simp [elem, List.replicate_succ]
      obtain ⟨d, w, e'⟩ := this
      rw [e] at l sb vr
      rw [e, e']
      rw [e'] at sb
      simp only [Ty.solid, l, sb, Option.any_some, variant_nums vr l, Bool.and_self]
    have new : i.own = true → W.base ≤ a.obj := fun o => by
      rcases pl.2.2.2 with ⟨x, U, _, e, _⟩ | ⟨n, _⟩
      · exact own_new vs e
      · simp only [PI.own, Bool.and_eq_true, Bool.not_eq_true'] at o
        rcases n with n | n
        · rw [o.2] at n; simp at n
        · simp [n] at o
    have f : Fits G (.ref m (a.to (elem j))) (.ref m u) := ⟨rfl, ty.to sb⟩
    refine .here hp (vs.le (place_le ..)) f rfl (fun k r q => near_ofVal f q ?_)
      (lend_calm gd hp vs (nums_le ..) pl mw (lo.symm.imp id fun l => (Part.refl ty).step ty (so l) sb))
    obtain ⟨rfl, rfl⟩ := q
    refine ⟨dens_ofPlace (ty.to sb) (dens_to gd hp ty sb (lo.symm.imp new so) (dens_as gd mw pl.2.1)), ?_, lend_cover vs pl mw _⟩
    obtain ⟨_, U, t, _, g, s, _⟩ := pl.2.2.1
    obtain ⟨U', g', s'⟩ := ty.to sb
    exact ⟨V, U', u, e, g', s', .inl ⟨x, get_append gv gx⟩⟩
  | none =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨rs, vo, h⟩ := h
    have cw : u.copy = true ∨ i.w = true := by
      split at h
      · exact .inl ‹_›
      · split at h
        · split at h
          · rename_i c; simp only [Bool.and_eq_true] at c; exact .inr c.1
          · simp at h
        · simp at h
    have r : ∀ m q, x.has m q → W.near E G σ rs (if u.plain then [] else loansAt A i.rs) m q ∧ W.or (Held σ E A) m q := by
      intro m q k
      have np : u.plain = false := by
        cases z : u.plain
        · rfl
        · exact absurd k (fx.plain z)
      have np' : i.ty.plain = false := by
        cases z : i.ty.plain
        · rfl
        · rw [sub_plain sb z] at np; simp at np
      simp only [valueOf, np, Bool.false_eq_true, ite_false, Option.map_eq_some_iff] at vo
      obtain ⟨cs, c, rfl⟩ := vo
      obtain ⟨U, g, s⟩ := ty
      obtain ⟨n1, n2⟩ := (conts_sat gd hp vs ⟨U, _, g, s, np'⟩ pl.2.1 c e).2 m q (get_has gv (get_has gx k))
      have e : (i.w && m) = m := by
        rcases cw with c | c
        · simp [fx.copied c k]
        · simp [c]
      rw [e] at n1 n2
      exact ⟨by rw [ite_eq_right (by simp [np])]; exact near_ofVal fx k n1, n2⟩
    have fin : ∀ {B : Ctx}, LeCtx A B → GivenOk W E G ⟨u, rs, if u.plain then [] else loansAt A i.rs, B⟩ x σ := fun le =>
      .here hp (vs.le le) fx (get_full gx full) (fun m q k => (r m q k).1) ((held_calm gd hp vs).mono fun m q k => k.elim (fun k => (r m q k).2) fun k => .inl ⟨m, id, k.le le⟩)
    split at h
    · simp at h; subst h; exact fin (place_le ..)
    · split at h
      · split at h
        · simp at h; subst h
          exact fin (((nums_le ..).trans (touch_le ..)).trans (setSt_le _ _ _ fun _ _ _ => by trivial))
        · simp at h
      · simp at h

end KuCore
