import KuCore.Exps
/-! # Statements, functions, programs: the rules are enough -/
namespace KuCore
set_option linter.unusedSectionVars false
variable [Sigs]
variable {W : World} {E : Env} {G : Tys} {P : Prog} {σ : Mem} {A : Ctx}

/-- How a statement ends, and that what is known there is right. -/
def Ends (P : Prog) (W : World) (E : Env) (G : Tys) (F : Fn) (o : Out) : Flow → Mem → Prop := fun r σ' =>
  ∃ G', Ext G G' ∧ Heap P W G' σ' ∧ match r with
    | .next => ∃ B, o.next = some B ∧ Vars W G' σ' E B
    | .brk => ∃ B, o.brk = some B ∧ Vars W G' σ' E B
    | .cont => ∃ B, o.cont = some B ∧ Vars W G' σ' E B
    | .ret v => (Fits G' v F.ret ∧ v.full = true ∧ ∀ m r, v.has m r → (∃ p, p ∈ F.src ∧ (W.D p m r ∨ W.B p m r)) ∨ (r.obj < W.ng ∧ SolidA W.G₀ r)) ∧
      -- Nobody is left who has to clean up something here.
      ∀ (x q : Nat) (u : Val), E[x]? = some q → σ'.cell q = some u → u.owns = false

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
      obtain ⟨⟨⟨t, s⟩, d⟩, r⟩ := h
      have k := ih r
      refine ⟨by simp [k.1], fun x u q m => ?_⟩
      cases x with
      | zero =>
        simp at m; subst m
        refine ⟨a.2, by simp only [List.getElem?_cons_zero, Option.some.injEq]; exact Prod.ext t rfl, ?_, fun z e => by subst e; rw [← show a.1 = u from t] at z; simpa [done, z] using d⟩
        clear d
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
theorem Live.same {G' : Tys} {σ' : Mem} (hp : Heap P W G σ) (ex : Ext G G') (e : ∀ o, o < σ.next → σ'.cell o = σ.cell o) {r : Addr} (h : Live G σ r) : Live G' σ' r := by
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
  refine ⟨by simp [pop, ← len], fun x y p a b => vs.inj x y p ?_ ?_, fun x t s m => ?_, fun x t p v m z ep c => ?_, ?_⟩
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
  · obtain ⟨s', m, es, lt⟩ := get m
    have ne := other lt ep
    have : s' = .empty := by
      cases s' with
      | empty => rfl
      | gone => simp [popSt] at es
      | has => simp only [popSt] at es; split at es <;> simp at es
    subst this
    rw [e] at c; dsimp only at c; rw [ite_eq_right (by omega)] at c
    exact vs.done x t p v m z (by rw [List.getElem?_append_left lt]; exact ep) c
  · refine vs.calm.mono ?_
    rintro m r ⟨x, t, rs, ls, p, v, a, ep, c, k⟩
    obtain ⟨s', a, es, lt⟩ := get a
    obtain ⟨ks, rfl, _, _⟩ := has es
    have ne := other lt ep
    rw [e] at c; dsimp only at c; rw [ite_eq_right (by omega)] at c
    exact ⟨x, t, rs, ks, p, v, a, by rw [List.getElem?_append_left lt]; exact ep, c, k⟩

/-! ## Objects that come and go -/

def withTys (G : Tys) (o : Nat) (ts : List Ty) : Tys := fun p => if o ≤ p then ts[p - o]? else G p

theorem withTys_ext (hp : Heap P W G σ) (ts : List Ty) : Ext G (withTys G σ.next ts) := by
  intro o U h
  have : o < σ.next := Nat.lt_of_not_le fun l => by rw [(hp.none o l).1] at h; simp at h
  simp [withTys, Nat.not_le.2 this, h]

theorem alloc_heap (gd : W.Good P) (hp : Heap P W G σ) {ws : List Val} {ts : List Ty} (len : ws.length = ts.length) (f : ∀ (i : Nat) (v : Val) (t : Ty), ws[i]? = some v → ts[i]? = some t → Fits G v t) (ns : ∀ t, t ∈ ts → t.isSlot = false) :
    Heap P W (withTys G σ.next ts) { σ with cell := fun o => if σ.next ≤ o then ws[o - σ.next]? else σ.cell o, next := σ.next + ws.length } := by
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
    · exact fun _ => ⟨ts[o - σ.next]'(by omega), by simp [withTys, l, List.getElem?_eq_getElem (show o - σ.next < ts.length by omega)]⟩
    · intro k; obtain ⟨U, g⟩ := hp.typed o (by omega) k; exact ⟨U, ex _ _ g⟩
  · intro o h
    dsimp only at h
    have l : σ.next ≤ o := by omega
    simp only [withTys, l, ite_true]
    exact ⟨List.getElem?_eq_none_iff.2 (by omega), List.getElem?_eq_none_iff.2 (by omega)⟩
  · exact fun o U h l => ex _ _ (hp.ext o U h l)
  · intro o U l h
    have := hp.base
    simp only [withTys, show ¬ σ.next ≤ o by omega, ite_false] at h
    exact hp.old _ _ l h
  · intro o U l h
    have := hp.base; have := gd.ngb
    have no : ¬ σ.next ≤ o := by omega
    simp only [withTys, no, ite_false] at h
    obtain ⟨v, e, f⟩ := hp.stat _ _ l h
    exact ⟨v, by simp [no, e], f⟩
  · exact fun g Q h => ex _ _ (hp.glob g Q h)
  · intro o n j t h
    simp only [withTys] at h
    split at h
    · have := ns _ (List.mem_of_getElem? h); simp [Ty.isSlot] at this
    · exact hp.slots _ _ _ _ h
  · exact hp.table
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
  · intro o v h e
    have : ¬ σ.next ≤ o := by have := hp.base; have := (gd.bare o h).2; omega
    simp only [this, ite_false] at e
    exact hp.bare o v h e
  · intro o v m r h e k
    have : ¬ σ.next ≤ o := by have := hp.base; omega
    simp only [this, ite_false] at e
    exact hp.ok o v m r h e k
  · intro r U k h
    have lt : r.obj < σ.next := Nat.lt_of_lt_of_le (gd.oldK r k) hp.base
    simp only [withTys, show ¬ σ.next ≤ r.obj by omega, ite_false] at h
    exact (hp.valid r U k h).same hp ex fun o l => by simp [Nat.not_le.2 l]

theorem free_heap (hp : Heap P W G σ) {o n : Nat} (gd : W.Good P) (new : W.base ≤ o) :
    Heap P W G { σ with cell := fun p => if o ≤ p ∧ p < o + n then none else σ.cell p } := by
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
  · exact hp.old
  · intro p U l h
    have := gd.ngb
    obtain ⟨v, e, f⟩ := hp.stat _ _ l h
    exact ⟨v, by dsimp only; rw [ite_eq_right (by omega)]; exact e, f⟩
  · exact hp.glob
  · exact hp.slots
  · exact hp.table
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
  · intro p v h e
    dsimp only at e
    split at e
    · simp at e
    · exact hp.bare p v h e
  · intro p v m r h e k
    dsimp only at e
    split at e
    · simp at e
    · exact hp.ok p v m r h e k
  · intro r U k h
    have := gd.oldK r k
    obtain ⟨v, U, t, c, g⟩ := hp.valid r U k h
    exact ⟨v, U, t, by dsimp only; rw [ite_eq_right (by omega)]; exact c, g⟩

/-- There are more objects now. -/
theorem vars_old (hp : Heap P W G σ) (vs : Vars W G σ E A) {σ' : Mem} {G' : Tys} (ex : Ext G G') (e : ∀ o, o < σ.next → σ'.cell o = σ.cell o) :
    Vars W G' σ' E A := by
  have lt : ∀ {o : Nat} {v : Val}, σ.cell o = some v → o < σ.next := fun d => Nat.lt_of_not_le fun l => by rw [(hp.none _ l).2] at d; simp at d
  refine ⟨vs.len, vs.inj, fun x t s m => ?_, fun x t o v m z a k => ?_, ?_⟩
  rotate_left
  · obtain ⟨o', v', a', b, c, d, _⟩ := vs.var x t _ m
    rw [a] at a'; cases a'
    rw [e o (lt d)] at k
    exact vs.done x t o v m z a k
  rotate_right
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
theorem vars_push (hp : Heap P W G σ) (vs : Vars W G σ E A) (t : Ty) (v : Val) (s : St) (ok : W.stOk E G σ v s) (cal : Calm G fun m r => ((∃ rs ls, s = .has rs ls) ∧ v.has m r) ∨ Held σ E A m r)
    (dn : s = .empty → v.owns = false) :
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
  refine ⟨by simp [vs.len], fun x y o a b => ?_, fun x u s' m => ?_, fun x u o w m z a c => ?_, ?_⟩
  rotate_left 2
  · rcases at' a with ⟨l, a⟩ | ⟨rfl, rfl⟩
    · rw [List.getElem?_append_left (by have := vs.len; omega)] at m
      exact vs1.done x u o w m z a c
    · rw [vs.len] at m; simp at m; simp at c; subst c; exact dn m.2
  rotate_right 2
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
theorem vars_start (gd : W.Good P) {F : Fn} {ws : List Val} (en : Entry P W G σ F ws) :
    Vars W (withTys G σ.next F.params) { σ with cell := fun o => if σ.next ≤ o then ws[o - σ.next]? else σ.cell o, next := σ.next + ws.length } (List.range' σ.next ws.length) F.start := by
  have at' : ∀ {x o : Nat}, (List.range' σ.next ws.length)[x]? = some o → x < ws.length ∧ o = σ.next + x := by
    intro x o e
    have l := (List.getElem?_eq_some_iff.1 e).1
    simp at l
    rw [List.getElem?_range' l] at e; simp at e; exact ⟨l, e.symm⟩
  have ex := withTys_ext en.heap F.params
  have get : ∀ {x : Nat} {t : Ty} {s : St}, F.start[x]? = some (t, s) → F.params[x]? = some t ∧ s = .has (ofVal t [⟨.par x, true, true⟩]) [] ∧ ∃ l : x < ws.length, True := by
    intro x t s m
    simp only [Fn.start, List.getElem?_mapIdx, Option.map_eq_some_iff] at m
    obtain ⟨t', m, e⟩ := m
    simp at e; obtain ⟨rfl, rfl⟩ := e
    exact ⟨m, rfl, by have := (List.getElem?_eq_some_iff.1 m).1; have := en.len; omega, trivial⟩
  refine ⟨by simp [Fn.start, en.len], fun x y o a b => by have := at' a; have := at' b; omega, fun x t s m => ?_, fun x t o v m _ _ _ => by have := (get m).2.1; simp at this, ?_⟩
  · obtain ⟨m1, rfl, l, _⟩ := get m
    clear m
    have m := m1
    obtain ⟨f, full, r⟩ := en.args x ws[x] t (by simp [l]) m
    refine ⟨σ.next + x, ws[x], by rw [List.getElem?_range' l]; simp, by rw [en.here.1]; omega, by simp [withTys, m], by simp [l], full, fun md q k => ⟨?_, ?_, ?_⟩⟩
    · exact dens_ofVal (f.mono ex) k ⟨_, List.mem_singleton.2 rfl, r md q k, by simp⟩
    · obtain ⟨U, _, gq, _⟩ := f.typed k
      exact (en.heap.valid q U (gd.known _ _ _ (.inl (r md q k))) gq).same en.heap ex fun o l => by simp [Nat.not_le.2 l]
    · exact .old (Good.obj gd (.inl (r md q k)))
  · have back : ∀ m r, Held { σ with cell := fun o => if σ.next ≤ o then ws[o - σ.next]? else σ.cell o, next := σ.next + ws.length } (List.range' σ.next ws.length) F.start m r → ∃ p U, W.D p m r ∧ G r.obj = some U := by
      rintro m r ⟨x, t, rs, ls, o, v, a, b, c, k⟩
      obtain ⟨a, _, l, _⟩ := get a
      obtain ⟨_, rfl⟩ := at' b
      simp [l] at c; subst c
      have ar := en.args x ws[x] t (by simp [l]) a
      obtain ⟨U, _, gq, _⟩ := ar.1.typed k
      exact ⟨x, U, ar.2.2 m r k, gq⟩
    intro b m r hb hr hu
    obtain ⟨p, Ub, hb, gb⟩ := back _ _ hb
    obtain ⟨q, _, hr, _⟩ := back _ _ hr
    obtain ⟨_, U, t, _, g, s, _⟩ := en.heap.valid b Ub (gd.known _ _ _ (.inl hb)) gb
    exact gd.apart p b r (.inl hb) (gd.known _ _ _ (.inl hr)) ((hu.back ex ⟨U, g, s⟩).old gd en.heap.toOld (Good.obj gd (.inl hb)))

/-! ## Names for what is in an enum -/

theorem variant_sub : ∀ {t u : Ty} {j : Nat}, t.variant j = some u → t.sub (elem j) = some u := by
  intro t u j h
  fun_induction Ty.variant t j
  · simpa [elem, Ty.sub] using h
  · rename_i ih; simpa [elem, List.replicate_succ, Ty.sub] using ih h
  · simp at h

theorem variant_nums {t u : Ty} {j : Nat} (h : t.variant j = some u) (l : t.loose = true) : u.nums = true := by
  fun_induction Ty.variant t j <;> simp_all [Ty.loose]

theorem alt_of_variant {t u : Ty} {j : Nat} (h : t.variant j = some u) : ∃ a b, t = .alt a b := by
  cases t with
  | alt a b => exact ⟨a, b, rfl⟩
  | _ => cases j <;> simp [Ty.variant] at h

theorem variant_owns : ∀ {t u : Ty} {j : Nat} {v x : Val}, t.variant j = some u → Fits G v t → v.get (elem j) = some x → v.owns = x.owns := by
  intro t u j
  fun_induction Ty.variant t j
  · intro v x _ f g
    cases v <;> simp [Fits] at f
    · simp [elem, Val.get] at g; rw [← g.2]; rfl
    · simp [elem, Val.get] at g
  · rename_i ih
    intro v x h f g
    cases v <;> simp only [Fits] at f
    · rename_i a b c v
      simp [elem, List.replicate_succ, Val.get] at g
      rw [g.1] at f
      exact ih (v := v) h (by simpa using f.2.2) (by simpa [elem] using g.2)
    · simp [elem, List.replicate_succ, Val.get] at g
  · intro v x h; simp at h

/-- The variant is there: then the name is what the rules say. -/
theorem held_ok (gd : W.Good P) (hp : Heap P W G σ) (vs : Vars W G σ E A) {i : PI} {a : Addr} (pl : PlaceOk W E G σ A i a) {u : Ty} {j : Nat} (vr : i.ty.variant j = some u) {how : Option Bool} {xs : List Nat}
    {g : Given} (h : held true A i u how (nums true A xs) (touch true (nums true A xs) i.x i.way false true) = some g) {V v x : Val} (e : σ.cell a.obj = some V) (gv : V.get a.way = some v)
    (fv : Fits G v i.ty) (full : v.full = true) (gx : v.get (elem j) = some x) :
    Sat (out how a v x) σ fun _ σ' => GivenOk P W E G g (named how (a.to (elem j)) x) σ' := by
  have sb := variant_sub vr
  have ty := pl.1
  have fx := fv.part sb gx
  unfold held at h
  cases how with
  | some m =>
    show GivenOk P W E G g _ σ
    change (if m && !i.w || !(i.ty.loose && !i.shut || i.own) then none else _) = _ at h
    split at h
    · simp at h
    rename_i c
    simp at h; subst h
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', not_or, not_and, Bool.not_eq_false, Bool.or_eq_false_iff] at c
    have mw : m = true → i.w = true := c.1
    have lo : i.own = true ∨ i.ty.loose = true ∧ i.shut = false := by
      cases h1 : i.ty.loose
      · exact .inl (c.2 (by simp [h1]))
      · cases h2 : i.shut
        · exact .inr ⟨rfl, rfl⟩
        · exact .inl (c.2 (by simp [h2]))
    have so : i.ty.loose = true → i.ty.solid (elem j) = true := fun l => by
      obtain ⟨s, t, e⟩ := alt_of_variant vr
      have : ∃ d w, elem j = d :: w := by cases j <;> simp [elem, List.replicate_succ]
      obtain ⟨d, w, e'⟩ := this
      rw [e] at l sb vr
      rw [e, e']
      rw [e'] at sb
      simp only [Ty.solid, l, sb, Option.any_some, variant_nums vr l, Bool.and_self]
    have f : Fits G (.ref m (a.to (elem j))) (.ref m u) := ⟨rfl, ty.to sb⟩
    obtain ⟨fr, d⟩ := part_from gd hp vs pl sb (lo.imp id fun l => ⟨l.2, so l.1⟩)
    refine .here hp (vs.le (place_le ..)) f rfl (fun k r q => near_ofVal f q ?_)
      ((lend_calm gd hp vs (nums_le ..) (N := (· = a.to (elem j))) (fun r n => by subst n; exact fr) (fun b r n n' => by subst n; subst n'; exact not_hurt_self) mw).mono fun k r => Or.imp id id)
    obtain ⟨rfl, rfl⟩ := q
    refine ⟨dens_ofPlace (ty.to sb) (dens_as gd mw d), ?_, lend_cover vs fr mw⟩
    obtain ⟨_, U, t, _, g, s, _⟩ := pl.2.2.1
    obtain ⟨U', g', s'⟩ := ty.to sb
    exact ⟨V, U', u, e, g', s', .inl ⟨x, by simp only [Addr.to, get_append, gv, Option.bind_some]; exact gx⟩⟩
  | none =>
    dsimp only at h
    split at h
    · simp at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨rs, vo, h⟩ := h
    generalize hl : (if u.plain = true then [] else loansAt A i.rs) = ls at h
    have cw : u.copy = true ∨ i.w = true := by
      split at h
      · rename_i c; simp only [Bool.and_eq_true] at c; exact .inl c.1
      · split at h
        · split at h
          · rename_i c; simp only [Bool.and_eq_true] at c; exact .inr c.1.1.1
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
    rw [hl] at r
    have here : ∀ {B : Ctx}, x.owns = false → LeCtx A B → Sat (out none a v x) σ fun _ σ' => GivenOk P W E G ⟨u, rs, ls, B⟩ x σ' := fun no le => by
      simp only [out, wipe, no, Option.isNone_none, Bool.false_eq_true, ite_false, ite_true]
      exact .here hp (vs.le le) fx (get_full gx full) (fun m q k => (r m q k).1) ((held_calm gd hp vs).mono fun m q k => k.elim (fun k => (r m q k).2) fun k => .inl ⟨m, id, k.le le⟩)
    split at h
    · rename_i c
      simp only [Bool.and_eq_true] at c
      simp at h; subst h; exact here (fx.owns (copy_owns c.1)) (place_le ..)
    · split at h
      · rename_i y iy
        split at h
        · rename_i c
          simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at c
          obtain ⟨⟨⟨iw, _⟩, c⟩, nl⟩ := c
          simp only [Option.some.injEq] at h; subst h
          by_cases wy : i.way = []
          · -- all of the variable
            obtain ⟨y', U, iy', ey, g, wa, _⟩ := pl.2.2.2.1.resolve_right fun k => by rcases k.1 with n | n <;> simp [wy, iy] at n
            rw [iy] at iy'; cases iy'
            have aw : a.way = [] := by simpa [wy, Way] using wa
            have lt : y < A.length := by have := (List.getElem?_eq_some_iff.1 ey).1; have := vs.len; omega
            have ay : A[y]? = some (A[y].1, A[y].2) := by simp [lt]
            have eV : σ.cell a.obj = some v := by rw [aw] at gv; simp [Val.get] at gv; rw [e, gv]
            obtain ⟨o, way⟩ := a
            simp only at aw ey eV; subst aw
            simp only [out, Option.isNone_none, ite_true]
            rw [iy, wy]
            refine (wipe_sat gd hp vs (nums_le true xs A) ay ey eV (variant_owns vr fv gx).symm).mono fun _ σ' k => ?_
            obtain ⟨hp', vs', live, back⟩ := k
            refine .here hp' vs' fx (get_full gx full) (fun m q k => ?_) ((held_calm gd hp vs).mono fun m q k => k.elim (fun k => (r m q k).2) fun k => .inl ⟨m, id, back m q k⟩)
            obtain ⟨⟨n1, n2, n3⟩, _⟩ := r m q k
            exact ⟨n1, live q n2 (not_lost vs ay ey nl n3), n3⟩
          · obtain ⟨c1, c2⟩ := c.resolve_left (by simpa using wy)
            refine here (fx.owns c2) (((nums_le ..).trans (touch_le ..)).trans (setSt_le _ _ _ fun t s m => ⟨by trivial, fun z => ?_⟩))
            have := owned_has m
            have same : ∀ (ys : List Nat) (B : Ctx), owned (nums true B ys) y = owned B y := by
              intro ys
              induction ys with
              | nil => intro B; rfl
              | cons z ys ih => intro B; simp only [nums, List.foldl_cons]; exact (ih _).trans (touch_owned ..)
            rw [touch_owned, same, c1, z] at this; simp at this
        · simp at h
      · simp at h

/-- No variable has the type of the place of a node. -/
theorem held_slot {i : PI} {u : Ty} {how : Option Bool} {N B : Ctx} {g : Given} (h : held true A i u how N B = some g) : g.ty.isSlot = false := by
  unfold held at h
  cases how with
  | some m => dsimp only at h; split at h <;> simp at h; subst h; rfl
  | none =>
    dsimp only at h
    split at h
    · simp at h
    rename_i n
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h
    generalize (if u.plain = true then [] else loansAt A i.rs) = ls at h
    split at h
    · simp at h; subst h; simpa using n
    · split at h
      · split at h
        · simp at h; subst h; simpa using n
        · simp at h
      · simp at h

theorem seen_slot {u : Ty} {how : Option Bool} {B : Ctx} {g : Given} (n : u.isSlot = false) (h : seen A u how B = some g) : g.ty.isSlot = false := by
  unfold seen at h
  cases how with
  | some m => simp at h; subst h; rfl
  | none =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h
    split at h
    · simp at h; subst h; exact n
    · simp at h

/-- The fields of a node that only this variant has: a name for them can be made whatever they hold. -/
theorem seen_ok (gd : W.Good P) (hp : Heap P W G σ) (vs : Vars W G σ E A) {n j q : Nat} {c u : Ty} {k d x : Val} (g : G q = some (.slot n j (.pair c u))) (e : σ.cell q = some (.pair k (.pair d x)))
    {how : Option Bool} {B : Ctx} (le : LeCtx A B) {g' : Given} (h : seen A u how B = some g') : GivenOk P W E G g' (named how ⟨q, [true, true]⟩ x) σ := by
  have lt := hp.slots _ _ _ _ g
  have g0 := hp.old _ _ (Nat.lt_of_lt_of_le lt gd.ngb) g
  have full := hp.whole (.inr lt) e
  obtain ⟨U, gu, f⟩ := hp.fits _ _ e
  rw [g] at gu; cases gu
  have f : Fits G (.pair d x) (.pair c u) := f.2
  have fx : Fits G x u := f.2
  have lx : x.full = true := by simp only [Val.full, Bool.and_eq_true] at full; exact full.2.2
  have so : SolidA W.G₀ ⟨q, [true, true]⟩ := ⟨_, u, g0, by simp [Ty.sub], by simp [Ty.solid]⟩
  have ty : Typed G ⟨q, [true, true]⟩ u := ⟨_, g, by simp [Ty.sub]⟩
  have pl : PlaceOk W E G σ A (statPI u true) ⟨q, [true, true]⟩ := stat_place gd hp lt so ty
  unfold seen at h
  cases how with
  | some m =>
    simp at h; subst h
    have f : Fits G (.ref m ⟨q, [true, true]⟩) (.ref m u) := ⟨rfl, ty⟩
    refine .here hp (vs.le le) f rfl (fun k r z => near_ofVal f z ?_) ((held_calm gd hp vs).mono fun k r z => z.elim (fun z => .inr (.inr ?_)) fun z => .inl ⟨k, id, z.le le⟩)
    · obtain ⟨rfl, rfl⟩ := z
      refine ⟨dens_ofPlace ty ?_, pl.2.2.1, .old (Nat.lt_of_lt_of_le lt gd.ngb)⟩
      exact ⟨_, List.mem_singleton.2 rfl, ⟨lt, so⟩, by simp⟩
    · obtain ⟨rfl, rfl⟩ := z; exact ⟨lt, so⟩
  | none =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨rs, vo, h⟩ := h
    split at h
    · simp at h; subst h
      have r : ∀ m r, x.has m r → W.near E G σ rs [] m r ∧ W.or (Held σ E A) m r := by
        intro m r z
        have np : u.plain = false := by
          cases y : u.plain
          · rfl
          · exact absurd z (fx.plain y)
        simp only [valueOf, show (statPI u true).ty = u from rfl, np, Bool.false_eq_true, ite_false, Option.map_eq_some_iff] at vo
        obtain ⟨cs, c', rfl⟩ := vo
        obtain ⟨U, g1, s1⟩ := ty
        obtain ⟨n1, n2⟩ := (conts_sat gd hp vs ⟨U, _, g1, s1, np⟩ pl.2.1 c' e).2 m r (by simp only [Val.has]; exact .inr (.inr z))
        have e : ((statPI u true).w && m) = m := by simp [statPI]
        rw [e] at n1 n2
        have o : r.obj < W.base := by
          have l := Nat.lt_of_lt_of_le lt gd.ngb
          exact Nat.lt_of_lt_of_le ((gd.globs _ _ _ lt).1 (hp.ok _ _ m r l ‹_› (by simp only [Val.has]; exact .inr (.inr z)))).1 gd.ngb
        exact ⟨near_ofVal fx z ⟨n1.1, n1.2.1, .old o⟩, n2⟩
      exact .here hp (vs.le le) fx lx (fun m q k => (r m q k).1) ((held_calm gd hp vs).mono fun m q k => k.elim (fun k => (r m q k).2) fun k => .inl ⟨m, id, k.le le⟩)
    · simp at h

end KuCore
