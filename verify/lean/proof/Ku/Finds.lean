import Ku.Fits
/-! # The judge finds a place where the machine finds it -/
namespace Ku.Cover
set_option autoImplicit true
open Ku.Base Ku.Judge
theorem mem_un [BEq α] [LawfulBEq α] {a b : List α} : x ∈ un a b ↔ x ∈ a ∨ x ∈ b := by
  unfold un
  induction b generalizing a with
  | nil => simp
  | cons y b ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases h : y ∈ a
    · simp only [List.contains_iff_mem, h, ite_true]; grind
    · simp only [List.contains_iff_mem, h, ite_false, List.mem_append, List.mem_singleton]; grind
theorem mem_uns [BEq α] [LawfulBEq α] {l : List (List α)} {a : List α} : x ∈ l.foldl un a ↔ x ∈ a ∨ ∃ k ∈ l, x ∈ k := by
  induction l generalizing a with
  | nil => simp
  | cons y l ih => simp only [List.foldl_cons, ih, mem_un, List.mem_cons]; grind
theorem loans_un {vs : List VF} {a : List Loan} : x ∈ vs.foldl (fun l v => un l v.loans) a ↔ x ∈ a ∨ ∃ v ∈ vs, x ∈ v.loans := by
  induction vs generalizing a with
  | nil => simp
  | cons y l ih => simp only [List.foldl_cons, ih, mem_un, List.mem_cons]; grind
/-! ## One step further on both sides -/
/-- The same, where it may be that a slice leads. -/
def Fit (D : Defs) (b : Bool) (t : Ty) (x : S) (y : Sel) : Prop :=
  if b then x = .elem ∧ (∃ i, y = .idx i) ∧ ∃ n u, t = .arr n u ∨ t = .list n u else Stp D t x y
theorem along_step (h : Along D b t w s) (ht : tyAt D t s = some v) (hx : Fit D b v x y) (hu : tySel D v y = some u) : Along D false t (S.join w [x]) (s ++ [y]) := by
  induction s generalizing t w with
  | nil =>
    simp only [tyAt, Option.some.injEq] at ht; subst ht
    simp only [Along] at h
    have fin : ∀ x', Stp D t x' y → Along D false t [x'] [y] := by
      intro x' hx'
      refine ⟨hx', u, hu, ?_⟩
      cases u <;> simp [Along, endOf]
    subst h
    cases b with
    | false =>
      have : endOf D false t = [] := by cases t <;> simp [endOf]
      rw [this]; simp only [S.join, List.nil_append]; exact fin _ hx
    | true =>
      obtain ⟨rfl, ⟨i, rfl⟩, n, w, rfl | rfl⟩ := hx
      · exact fin _ rfl
      · by_cases hn : D.numbers Defs.deep w = true
        · have : endOf D true (.list n w) = [] := by simp [endOf, hn]
          rw [this]; simp only [S.join, List.nil_append]; exact fin _ (by simp [Stp, cellOf, hn])
        · have : endOf D true (.list n w) = [.run] := by simp [endOf, hn]
          rw [this]; simp only [S.join, List.nil_append]; exact fin _ (by simp [Stp, cellOf, hn])
  | cons z s ih =>
    cases w with
    | nil => simp [Along] at h
    | cons a w =>
      obtain ⟨h1, k, h2, h3⟩ := h
      simp only [tyAt, h2, Option.bind] at ht
      have hj : S.join (a :: w) [x] = a :: S.join w [x] := by
        cases a <;> try rfl
        cases z <;> cases t <;> simp [Stp, cellOf] at h1
        split at h1 <;> simp at h1
      rw [hj, List.cons_append]; exact ⟨h1, k, h2, ih h3 ht⟩
/-! ## What is known of all of it -/
/-- What the types say, and what is so from the beginning of a function on. -/
structure Typ (c : Cx) (g : Call) (ρ : Env) (st : St) : Prop where
  D : g.S.D = c.D
  typed : Typed g.S g.T st
  vars : ∀ x o, ρ.lookup x = some o → (g.T o).ty = c.f.types.getD x .void ∧ (g.T o).node = false
  /-- global variables always have a value -/
  full : ∀ n, n < g.globs → ∃ b, st.objs[n]? = some b ∧ b.live = true ∧ b.val ≠ .none
  /-- the first one is there for what leads nowhere -/
  first : ∃ b, st.objs[0]? = some b ∧ b.live = true
  globTy : ∀ n, n < g.globs → (g.T n).ty = (c.D.globals.getD (n - 1) default).ty
  text : ∀ o, (g.T o).text = true → (g.T o).node = false
  globs : ∀ n, n < g.globs → (g.T n).node = false
  /-- behind what is of a type that leads to no node there is none -/
  outs : ∀ x d v, Lies g ρ st (.out x d) v → toNode c.D 20 (c.f.types.getD x .void) = false → ∀ r ∈ refs v, ¬ OfNode st r
/-- The tables are right: what a global variable, or a node, leads to. -/
structure Tab (c : Cx) (g : Call) (ρ : Env) (st : St) : Prop where
  globs : ∀ n v, Lies g ρ st (.glob n) v → ∀ r ∈ refs v, ∃ l ∈ (c.t.globs.getD n {}).loans, Tells g ρ st l r
  nodes : ∀ v, Lies g ρ st .node v → ∀ r ∈ refs v, ∃ l ∈ c.t.nodes.loans, Tells g ρ st l r
  only : ∀ n l, l ∈ (c.t.globs.getD n {}).loans → l.loc = .node ∨ l.loc = .text ∨ (∃ n, l.loc = .glob n)
theorem refs_junk (z : Shp) : refs z.junk = [] := by
  induction z with
  | num => rfl
  | nil => rfl
  | cons a r h1 h2 =>
    simp only [Shp.junk]
    cases e : r.junk <;> simp only [refs, refsL, h1, List.append_nil, List.nil_append]
    rw [e] at h2; simpa [refs] using h2
theorem refsL_mem {l : List Val} : r ∈ refsL l ↔ ∃ v ∈ l, r ∈ refs v := by
  induction l with
  | nil => simp [refsL]
  | cons v l ih => simp [refsL, ih]
theorem get_refs {v : Val} (h : v.get w = .ok x) (hr : r ∈ refs x) : r ∈ refs v := by
  induction w generalizing v with
  | nil => simp only [Val.get, Got.ok.injEq] at h; rw [h]; exact hr
  | cons s w ih =>
    simp only [Val.get] at h
    cases h1 : v.sel s with
    | bad => rw [h1] at h; simp [Got.bind] at h
    | stop => rw [h1] at h; simp [Got.bind] at h
    | ok y =>
      rw [h1] at h
      have h2 := ih h
      have one : ∀ {l : List Val} {n : Nat} {w : Why}, nth l n w = .ok y → r ∈ refsL l := fun h3 => refsL_mem.mpr ⟨y, List.mem_of_getElem? (nth_ok h3), h2⟩
      cases v <;> cases s <;> simp only [Val.sel] at h1 <;> try simp at h1
      all_goals first
        | (simp only [refs]; exact one h1)
        | (split at h1
           · simp only [refs]; exact one h1
           · split at h1
             · simp only [Got.ok.injEq] at h1; subst h1; rw [refs_junk] at h2; simp at h2
             · simp at h1)
/-! ## Where the references lead that lie there -/
theorem by_mine {k : Bool → J β} (h : ∀ b, Tri c P (k b) Z) : Tri c P (mine l >>= k) Z :=
  by_look (by cases l <;> exact ⟨_, fun _ => rfl⟩) h
theorem by_ofClo {k : Bool → J β} (h : ∀ b, Tri c P (k b) Z) : Tri c P (ofClo l >>= k) Z :=
  by_look (by cases l <;> exact ⟨_, fun _ => rfl⟩) h
/-- Nothing but what is told changes. -/
theorem tri_touch (F : Fact → Prop) : Tri c (fun w => F w.f) (touch l) (fun _ w => F w.f) :=
  by_mine fun _ => by_ofClo fun _ => tri_ite (fun _ => tri_tell fun _ h => h) fun _ => tri_pure fun _ h => h
/-- What lies there leads to nothing that went with a mark or an arena. -/
def Clean (c : Cx) (f : Fact) (l : Loc) : Prop :=
  (∀ x, l ≠ .var x) → l ≠ .text → l ≠ .raw → l ∉ f.stale ∧ (f.old = true → match l with
    | .glob n => (∀ a ∈ (c.t.globs.getD n {}).loans, a.loc ≠ .node) ∨ n ∈ f.fresh
    | .out x _ => l ∈ f.renew ∨ toNode c.D 20 (c.f.types.getD x .void) = false
    | _ => True)
theorem tri_stales : Tri c (fun w => w.f = f) (stales l) (fun _ w => w.f = f ∧ Clean c f l) := by
  unfold stales
  refine by_read (by_get fun k => tri_ite (fun h => ?_) fun h => by_get fun k' => ?_)
  · cases l <;> first | exact tri_err | exact tri_pure fun w h => ⟨h.2, fun h1 h2 h3 => by simp at h1 h2 h3⟩
  · have base : ∀ w : W, (w = k' ∧ w = k ∧ w.f = f) → l ∉ f.stale := by
      rintro w ⟨rfl, rfl, e⟩ he; apply h; rw [e]; simp [Cx.among, he]
    refine tri_ite (fun ho => by_read ?_) fun ho => tri_pure fun w hw => ⟨hw.2.2, fun _ _ _ => ⟨base w hw, fun e => absurd (by rw [← hw.1, hw.2.2]; exact e) ho⟩⟩
    cases l with
    | glob g =>
      refine by_get fun k2 => tri_ite (fun _ => tri_err) fun h1 => tri_pure fun w hw => ⟨hw.2.2.2, fun _ _ _ => ⟨base w hw.2, fun _ => ?_⟩⟩
      obtain ⟨rfl, rfl, rfl, e⟩ := hw
      rw [e] at h1
      simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq, Bool.not_eq_true', not_and, List.contains_eq_mem, decide_eq_false_iff_not, Classical.not_not] at h1
      by_cases h2 : ∃ a ∈ (c.t.globs.getD g {}).loans, a.loc = .node
      · exact .inr (h1 h2)
      · exact .inl fun a ha e => h2 ⟨a, ha, e⟩
    | out y d =>
      refine by_get fun k2 => tri_ite (fun _ => tri_err) fun h1 => tri_pure fun w hw => ⟨hw.2.2.2, fun _ _ _ => ⟨base w hw.2, fun _ => ?_⟩⟩
      obtain ⟨rfl, rfl, rfl, e⟩ := hw
      rw [e] at h1
      simp only [Bool.and_eq_true, Bool.not_eq_true', not_and, List.contains_eq_mem, decide_eq_false_iff_not, Bool.not_eq_true] at h1
      by_cases h2 : Loc.out y d ∈ f.renew
      · exact .inl h2
      · exact .inr (h1 h2)
    | _ => exact tri_pure fun w hw => ⟨hw.2.2, fun _ _ _ => ⟨base w hw, fun _ => trivial⟩⟩
theorem tri_looks : Tri c (fun w => w.f = f) (looks l) (fun _ w => w.f = f ∧ Clean c f l) := by
  unfold looks
  refine tri_bind tri_stales fun _ => ?_
  cases l with
  | glob g => exact by_get fun k => tri_ite (fun _ => tri_tell fun w h => h.2) fun _ => tri_pure fun w h => h.2
  | _ => exact tri_pure fun _ h => h
theorem by_behind {k : List Nat → J β} (h : Tri c P (k (((c.t.gets.getD c.me []).lookup (FUNS x)).getD [])) Z) : Tri c P (behind x >>= k) Z := ⟨h.mono, h.spec⟩
theorem text_refs {s : World} (h : Fits s false T v (.arr 0 .u8)) : refs v = [] := by
  cases h with
  | arr h =>
    simp only [refs]
    cases e : refsL _ with
    | nil => rfl
    | cons r l =>
      obtain ⟨v, hv, hr⟩ := refsL_mem.mp (e ▸ List.mem_cons_self ..)
      cases h v hv <;> simp_all [refs]
  | _ => rfl
theorem tells_far {l : Loan} (h : Tells g ρ st l r) : Tells g ρ st { l with far := b } r := h
/-- **All that lies there is told, and is there.** -/
theorem tri_inLoc (ht : Typ c g ρ st) (hb : Tab c g ρ st) (hc : Cov g ρ st f) (hi : Is g ρ st l o) (ho : st.objs[o]? = some b) (hl : b.live = true)
    (hn : b.arena.isSome = true → ∀ k ∈ refs b.val, There st k) :
    Tri c (fun w => w.f = f) (inLoc l) fun r w => w.f = f ∧ ∀ k ∈ refs b.val, There st k ∧ ∃ a ∈ r.1, Tells g ρ st a k := by
  have hlies : Lies g ρ st l b.val := ⟨o, b, hi, ho, hl, rfl⟩
  unfold inLoc
  refine by_seq (tri_touch (· = f)) fun _ => tri_bind tri_looks fun _ => ?_
  cases l with
  | var x =>
    refine tri_bind tri_usable fun _ => by_vf fun v => tri_pure fun w hw => ?_
    obtain ⟨rfl, ⟨e, _⟩, hu⟩ := hw
    rw [e] at hu ⊢
    have := hc.vars x o b hi ho
    exact ⟨rfl, fun k hk => ⟨this.good (.inl hu) k hk, this.loans k hk⟩⟩
  | glob n =>
    refine by_read (tri_pure fun w hw => ⟨hw.1, fun k hk => ?_⟩)
    obtain ⟨a, ha, ht1⟩ := hb.globs n _ hlies k hk
    refine ⟨?_, _, List.mem_map_of_mem ha, tells_far ht1⟩
    have h1 := hw.2 (by simp) (by simp) (by simp)
    refine hc.stale (.glob n) _ (.inl (by simp [nameOf])) (by simp) hlies h1.1 k hk fun hold hnode => ?_
    rcases h1.2 hold with h2 | h2
    · exfalso
      obtain ⟨b', hb1, hb2⟩ := hnode
      have hN : (g.T k.o).node = true := (ht.typed.node _ _ hb1).mpr hb2
      rcases hb.only n a ha with e | e | ⟨m, e⟩
      · exact h2 a ha e
      · have := ht1.1; rw [e] at this; rw [ht.text _ this] at hN; simp at hN
      · have := ht1.1; rw [e] at this; obtain ⟨e1, e2⟩ := this; rw [e1, ht.globs _ e2] at hN; simp at hN
    · exact .inl ⟨n, rfl, h2⟩
  | out x d =>
    refine by_get fun k0 => tri_bind (Q := fun _ w => k0.f = f ∧ w.f = f ∧ Clean c f (.out x d)) ?_ fun _ => ?_
    · refine (tri_forM (Z := fun _ => True) fun a _ => ?_).weak (fun w hw => ⟨by rw [← hw.1]; exact hw.2.1, hw.2⟩) fun _ _ h => h.1
      split
      · exact tri_err
      · exact tri_pure fun _ h => ⟨h, trivial⟩
    · refine by_behind (tri_pure fun w hw => ⟨hw.2.1, fun k hk => ?_⟩)
      have h1 := hw.2.2 (by simp) (by simp) (by simp)
      refine ⟨hc.stale (.out x d) _ (.inr ⟨x, d, rfl⟩) (by simp) hlies h1.1 k hk fun hold hnode => ?_, ?_⟩
      · rcases h1.2 hold with h2 | h2
        · exact .inr h2
        · exact absurd hnode (ht.outs x d _ hlies h2 k hk)
      · rcases hc.outs x d _ hlies k hk with h2 | ⟨u, hu, a, ha, h2⟩
        · exact ⟨_, loans_un.mpr (.inl (List.mem_singleton.mpr rfl)), h2⟩
        · refine ⟨a, loans_un.mpr (.inr ⟨u, ?_, ha⟩), h2⟩
          rw [hw.1]; exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hu, by simp⟩, rfl⟩
  | node =>
    refine by_read (tri_pure fun w hw => ⟨hw.1, fun k hk => ?_⟩)
    obtain ⟨a, ha, ht1⟩ := hb.nodes _ hlies k hk
    obtain ⟨b', hb1, hb2⟩ := hi
    rw [ho] at hb1; cases hb1
    exact ⟨hn hb2 k hk, _, List.mem_map_of_mem ha, tells_far ht1⟩
  | text =>
    refine tri_pure fun w hw => ⟨hw.1, fun k hk => ?_⟩
    have : refs b.val = [] := by
      rcases ht.typed.fits o b ho with e | e
      · rw [e]; rfl
      · rw [ht.typed.text o b ho hi] at e; exact text_refs e
    rw [this] at hk; simp at hk
  | raw => exact hi.elim
theorem tri_inLoc_f : Tri c (fun w => w.f = f) (inLoc l) fun _ w => w.f = f := by
  unfold inLoc
  refine by_seq (tri_touch (· = f)) fun _ => by_seq (tri_looks.post fun _ _ h => h.1) fun _ => ?_
  cases l with
  | var x => exact by_seq (tri_usable.post fun _ _ h => h.1) fun _ => by_vf fun v => tri_pure fun w hw => hw.2
  | glob n => exact by_read (tri_pure fun w hw => hw)
  | out x d =>
    refine by_get fun k0 => by_seq (((tri_forM (Z := fun _ => True) fun a _ => ?_).pre fun _ h => h).post fun _ _ h => h.1) fun _ => by_behind (tri_pure fun w hw => hw.2)
    split
    · exact tri_err
    · exact tri_pure fun _ h => ⟨h, trivial⟩
  | node => exact by_read (tri_pure fun w hw => hw)
  | text => exact tri_pure fun w hw => hw
  | raw => exact tri_pure fun w hw => hw
/-! ## The same place -/
/-- The judge knows this place, which has this type. -/
structure Found' (g : Call) (ρ : Env) (st : St) (a : Base.At) (r : Found) (t : Ty) (bare : Bool) : Prop where
  here : Here g.S g.T st a t bare
  ty : r.ty = t
  bare_ : r.bare = bare
  loan : ∃ l ∈ r.at_, Is g ρ st l.loc a.o ∧ (One l.loc → Along g.S.D bare (g.T a.o).ty l.way a.way)
  good : ∀ b, st.objs[a.o]? = some b → b.arena.isSome = true → ∀ k ∈ refs b.val, There st k
def okIdx (c : Cx) : Idx → Prop | .var x _ => (c.f.types.getD x .void).int = true | .last => False | _ => True
theorem int_fits {s : World} (h : Fits s false T v t) (hi : t.int = true) : v = .junk ∨ ∃ n, v = .int n := by
  cases h with
  | none e => simp at e
  | int => exact .inr ⟨_, rfl⟩
  | junk => exact .inl rfl
  | code h => rcases h with h | h <;> subst h <;> simp [Ty.int] at hi
  | _ => simp [Ty.int] at hi
theorem tri_idx (ht : Typ c g ρ st) (hc : Cov g ρ st f) (h : okIdx c i) : Tri c (fun w => w.f = f) (idx i) fun _ w => w.f = f ∧ IdxOk st ρ i := by
  unfold idx
  cases i with
  | var x s =>
    refine tri_bind tri_usable fun _ => tri_ite (fun _ => tri_err) fun hs => tri_pure fun w hw => ⟨hw.1, by simpa using hs, ?_⟩
    obtain ⟨rfl, hu⟩ := hw
    obtain ⟨o, b, h1, h2, h3⟩ := hc.there x hu
    refine ⟨b.val, by simp [St.var, Env.obj, h1, St.read, St.obj, h2, h3, bind, Got.bind, Val.get], ?_⟩
    have hv := (hc.vars x o b h1 h2).full hu
    rcases ht.typed.fits o b h2 with e | e
    · exact absurd e hv
    · rw [(ht.vars x o h1).1] at e
      have h' : (c.f.types.getD x .void).int = true := h
      exact int_fits e h'
  | lit n s =>
    cases s with
    | true => exact tri_err
    | false => exact tri_pure fun w hw => ⟨hw, rfl⟩
  | last => exact h.elim
  | any => exact tri_pure fun w hw => ⟨hw, trivial⟩
  | near => exact tri_pure fun w hw => ⟨hw, trivial⟩
/-- Further into it. -/
theorem found_on (h : Found' g ρ st a r t b) (hs : Same st st') (hw : a'.o = a.o ∧ a'.way = a.way ++ [y]) (hh : Here g.S g.T st' a' u false)
    (hv : tyAt g.S.D (g.T a.o).ty a.way = some v) (hx : Fit g.S.D b v x y) (hu : tySel g.S.D v y = some u) : Found' g ρ st' a' (r.on x u) u false := by
  obtain ⟨l, h1, h2, h3⟩ := h.loan
  refine ⟨hh, rfl, rfl, ⟨_, List.mem_map_of_mem h1, ?_, fun ho => ?_⟩, ?_⟩
  · rw [hs.is, hw.1]; exact h2
  · rw [hw.1, hw.2]; exact along_step (h3 ho) hv hx hu
  · rw [hw.1, hs.objs]; intro b hb hn k hk; exact hs.there.mpr (h.good b hb hn k hk)
theorem here_ty {s : World} {T : Objs} (h : Here s T st a t false) : tyAt s.D (T a.o).ty a.way = some t := by
  obtain ⟨v, _, _, h1⟩ := h
  cases e : a.s <;> rw [e] at h1
  · exact h1.1
  · exact h1.elim
theorem here_bare {s : World} {T : Objs} (h : Here s T st a t true) : ∃ v n, tyAt s.D (T a.o).ty a.way = some v ∧ (v = .arr n t ∨ v = .list n t) := by
  obtain ⟨v, _, _, h1⟩ := h
  cases e : a.s <;> rw [e] at h1
  · exact h1.elim
  · obtain ⟨n, h2, _⟩ := h1
    rcases h2 with h2 | h2
    · exact ⟨_, n, h2.1, .inl rfl⟩
    · exact ⟨_, n, h2.1, .inr rfl⟩
/-- The judge knows this place, or a slice led nowhere. -/
def FoundZ (g : Call) (ρ : Env) (st : St) (a : Base.At) (r : Found) (t : Ty) (b : Bool) : Prop := Found' g ρ st a r t b ∨ b = true ∧ Zero a
/-- Both have gone on, or the program stopped. -/
def Both (g : Call) (ρ : Env) (st : St) (a : Base.At) (s : Step) (r : Found) (u : Ty) (b : Bool) : Prop :=
  ∀ rest, Goes st ρ false a (s :: rest) rest fun a' st' => FoundZ g ρ st' a' r u b
theorem idx_f : Tri c (fun w => w.f = f) (idx i) fun _ w => w.f = f := by
  unfold idx
  cases i with
  | var x s => exact by_seq (tri_usable.post fun _ _ h => h.1) fun _ => tri_ite (fun _ => tri_err) fun _ => tri_pure fun _ h => h
  | lit n s => cases s <;> first | exact tri_err | exact tri_pure fun _ h => h
  | _ => exact tri_pure fun _ h => h
theorem step_f {names : Bool} : Tri c (fun w => w.f = f) (stepOn p names k r s) fun _ w => w.f = f := by
  unfold stepOn
  refine by_read ?_
  cases s with
  | part n => exact tri_pure fun _ h => h
  | elem i => cases i <;> first | exact tri_pure fun _ h => h | exact by_seq idx_f fun _ => tri_pure fun _ h => h
  | in_ i n raw => exact by_get fun k => tri_ite (fun _ => tri_bind (Q := fun _ _ => False) tri_err fun _ => tri_pure fun w hw => hw.elim) fun _ => tri_pure fun _ h => h.2
  | to =>
    dsimp only
    split
    · exact tri_bind (Q := fun _ _ => False) tri_err fun _ => tri_pure fun w hw => hw.elim
    · exact tri_bind (tri_mapM (Z := fun _ _ => True) fun l _ => by_seq tri_inLoc_f fun m => tri_pure fun w hw => ⟨hw, trivial⟩) fun ms => tri_pure fun w hw => hw.1
theorem step_f' {names : Bool} {Z : Found → Prop} (h : ∀ r', Z r') : Tri c (fun w => w.f = f) (stepOn p names k r s) fun r' w => w.f = f ∧ Z r' :=
  step_f.post fun r' _ hw => ⟨hw, h r'⟩
theorem Goes.mono (h : Goes st ρ m a l r Q) (hq : ∀ a' st', Same st st' → Q a' st' → Q' a' st') : Goes st ρ m a l r Q' := by
  rcases h with h | ⟨a', st', h1, h2, h3⟩
  · exact .inl h
  · exact .inr ⟨a', st', h1, h2, hq _ _ h1 h3⟩
theorem step_on {names : Bool} (ht : Typ c g ρ st) (hb : Tab c g ρ st) (hc : Cov g ρ st f) (h : Found' g ρ st a r t b) (hs : stepTy g.S.D (t, b) s = some (u, b'))
    (hi : ∀ i, s = .elem i → okIdx c i) (hk : ∀ i n, s = .in_ i n none → names = true → ∃ l, st.read a = .ok (.alt i l)) :
    Tri c (fun w => w.f = f) (stepOn p names k r s) fun r' w => w.f = f ∧ Both g ρ st a s r' u b' := by
  unfold stepOn
  refine by_read ?_
  cases s with
  | part n =>
    cases b with
    | true => simp [stepTy] at hs
    | false =>
      refine tri_pure fun w hw => ⟨hw, fun rest => ?_⟩
      have hs1 := hs
      simp only [stepTy, Option.map_eq_some_iff, Prod.mk.injEq] at hs1
      obtain ⟨u', hu, rfl, rfl⟩ := hs1
      have e : Ty.part_ c.D n r.ty = u' := by
        rw [h.ty, ← ht.D]
        cases t <;> simp only [tySel] at hu <;> try simp at hu
        · simp [Ty.part_, hu]
        · split at hu
          · rename_i e; split at hu
            · cases hu; simp [Ty.part_, e]
            · simp at hu
          · simp at hu
      rw [e]
      exact (goes_part h.here hs).mono fun a' st' h1 h2 => .inl <| found_on h h1 (by rw [h2.1]; exact ⟨rfl, rfl⟩) h2.2 (here_ty h.here) (by simp [Fit, Stp]) hu
  | elem i =>
    have hn : i ≠ .near := by rintro rfl; cases b <;> simp [stepTy] at hs
    have fin : Tri c (fun w => w.f = f) (idx i >>= fun _ => pure (r.on (Ty.elem_ c.D r.bare r.ty).1 (Ty.elem_ c.D r.bare r.ty).2)) fun r' w => w.f = f ∧ Both g ρ st a (.elem i) r' u b' := by
      refine tri_bind (tri_idx ht hc (hi i rfl)) fun _ => tri_pure fun w hw => ⟨hw.1, fun rest => ?_⟩
      refine (goes_elem h.here hs hw.2 hn).mono fun a' st' h1 h2 => ?_
      obtain ⟨⟨k, rfl⟩, h3⟩ := h2
      rw [h.ty, h.bare_, ← ht.D]
      cases b with
      | true =>
        have : u = t ∧ b' = false := by cases i <;> simp_all [stepTy]
        obtain ⟨rfl, rfl⟩ := this
        obtain ⟨v, n, hv, hv'⟩ := here_bare h.here
        exact .inl <| found_on h h1 ⟨rfl, rfl⟩ h3 hv ⟨rfl, ⟨k, rfl⟩, n, u, hv'⟩ (by rcases hv' with rfl | rfl <;> rfl)
      | false =>
        have : b' = false ∧ ∃ n, t = .arr n u ∨ t = .list n u := by cases t <;> cases i <;> simp_all [stepTy]
        obtain ⟨rfl, n, rfl | rfl⟩ := this
        · exact .inl <| found_on h h1 ⟨rfl, rfl⟩ h3 (here_ty h.here) (by simp [Fit, Stp, Ty.elem_]) rfl
        · exact .inl <| found_on h h1 ⟨rfl, rfl⟩ h3 (here_ty h.here) (by simp [Fit, Stp, Ty.elem_, cellOf]) rfl
    cases i <;> first | exact absurd rfl hn | exact fin
  | in_ i n raw =>
    cases b with
    | true => simp [stepTy] at hs
    | false =>
      have hs1 := hs
      simp only [stepTy, Option.map_eq_some_iff, Prod.mk.injEq] at hs1
      obtain ⟨u', hu, rfl, rfl⟩ := hs1
      obtain ⟨j, args, rfl⟩ : ∃ j args, t = .enum j args := by cases t <;> simp [tySel] at hu; exact ⟨_, _, rfl⟩
      have e : Ty.of_ c.D i n r.ty = u' := by
        rw [h.ty, ← ht.D]
        simp only [tySel] at hu
        split at hu
        · rename_i e1; split at hu
          · injection hu with hu; subst hu
            simp only [Option.bind_eq_some_iff] at e1
            obtain ⟨l, h1, h2⟩ := e1
            simp [Ty.of_, h1, h2]
          · simp at hu
        · simp at hu
      have fin : ∀ w : W, w.f = f → (raw = none → names = true) → w.f = f ∧ Both g ρ st a (.in_ i n raw) (r.on (.in_ (match r.ty with | .enum i _ => i | _ => 0) i n) (Ty.of_ c.D i n r.ty)) u' false := by
        refine fun w hw hr => ⟨hw, fun rest => ?_⟩
        refine (goes_in h.here hs fun e => hk i n (by rw [e]) (hr e)).mono fun a' st' h1 h2 => ?_
        rw [e, h.ty]
        exact .inl <| found_on h h1 (by rw [h2.1]; exact ⟨rfl, rfl⟩) h2.2 (here_ty h.here) (by simp [Fit, Stp]) hu
      refine by_get fun k => tri_ite (fun _ => tri_bind (Q := fun _ _ => False) tri_err fun _ => tri_pure fun w hw => hw.elim) fun hn => tri_pure fun w hw => fin w hw.2 fun hr => ?_
      · subst hr; revert hn; cases names <;> simp
  | to =>
    cases b with
    | true => simp [stepTy] at hs
    | false =>
      obtain ⟨v, hv, hz⟩ := goes_to ht.typed h.here hs
      obtain ⟨b0, h1, h2, h3⟩ := read_get hv
      have hz : (∀ r' : Found, Both g ρ st a .to r' u b') ∨ ∃ rf, refs v = [rf] ∧ _ := hz.imp (fun ⟨since, h4, h5⟩ r' rest => .inr ⟨_, st, Same.rfl_, h4 _ _ _, .inr ⟨h5, rfl, rfl, rfl⟩⟩) id
      rcases hz with hz | ⟨rf, href, hgo⟩
      · have q := step_f' (c := c) (f := f) (p := p) (names := names) (k := k) (r := r) (s := .to) hz
        exact ⟨q.mono, q.spec⟩
      have hmem : rf ∈ refs b0.val := get_refs h3 (by rw [href]; simp)
      have hd : deref r.ty = some (u, b') := by rw [h.ty]; revert hs; cases t <;> simp [stepTy, deref, tySel]
      rw [hd]
      dsimp only
      refine tri_bind (tri_mapM (Z := fun l m => Is g ρ st l.loc a.o → There st rf ∧ ∃ m' ∈ m, Tells g ρ st m' rf) fun l _ => ?_) fun ms => ?_
      · by_cases hl : Is g ρ st l.loc a.o
        · exact tri_bind (tri_inLoc ht hb hc hl h1 h2 (h.good b0 h1)) fun m => tri_pure fun w hw => ⟨hw.1, fun _ => hw.2 rf hmem⟩
        · exact by_seq tri_inLoc_f fun m => tri_pure fun w hw => ⟨hw, fun e => absurd e hl⟩
      · refine tri_pure fun w hw => ⟨hw.1, fun rest => ?_⟩
        obtain ⟨l0, hl0, hi0, _⟩ := h.loan
        obtain ⟨m, hm, h4⟩ := hw.2 l0 hl0
        obtain ⟨hth, m', hm', htl⟩ := h4 hi0
        obtain ⟨since, hat, hh, hsl, hkind⟩ := hgo (hth rf .here)
        refine .inr ⟨_, st, Same.rfl_, hat _ _ _, .inl ⟨hh, rfl, rfl, ?_, ?_⟩⟩
        · have hu : ∀ {L : List Loan} {q : Loan}, q ∈ L → Is g ρ st q.loc rf.o → (One q.loc → Along g.S.D b' (g.T rf.o).ty q.way rf.way) → ∃ l ∈ L, Is g ρ st l.loc rf.o ∧ (One l.loc → Along g.S.D b' (g.T rf.o).ty l.way rf.way) := fun a b c => ⟨_, a, b, c⟩
          have hfold : m' ∈ ms.foldl un [] := mem_uns.mpr (.inr ⟨m, hm, hm'⟩)
          rw [h.ty]
          rcases hkind with ⟨hnode, hway, t', rfl⟩ | ⟨hnot, htext⟩
          · have hisn : Is g ρ st .node rf.o := by
              obtain ⟨x, hx, _⟩ := hth rf .here
              obtain ⟨c1, hc1, _⟩ := read_get hx
              exact ⟨c1, hc1, (ht.typed.node _ _ hc1).mp hnode⟩
            have hq : ∀ q : Bool, loan .node true ∈ (if q = true then [loan .raw true, loan .node true] else [loan .node true]) := by intro q; cases q <;> simp
            exact hu (q := loan .node true) (hq _) hisn (fun e => e.elim)
          · have hf : Ty.isRef t = false := by cases t <;> first | rfl | exact absurd rfl (hnot _)
            have hloc : ∀ far, (({ m' with far := far } : Loan).loc != .text || Ty.isU8 u && !Ty.mut_ t) = true := by
              intro far
              by_cases e : m'.loc = .text
              · have := htl.1; rw [e] at this
                obtain ⟨rfl, h7⟩ := htext this
                rw [h7, e]; rfl
              · simp [e]
            rw [hf]
            have hal : One m'.loc → Along g.S.D b' (g.T rf.o).ty m'.way rf.way := by rw [← hsl]; exact htl.2
            simp only [Bool.false_eq_true, if_false]
            generalize cares c p k t = own
            cases own with
            | true => exact hu (List.mem_filter.mpr ⟨hfold, hloc m'.far⟩) htl.1 hal
            | false => exact hu (List.mem_filter.mpr ⟨List.mem_map_of_mem hfold, hloc true⟩) htl.1 hal
        · intro b1 hb1 hn1 k hk k' hk'
          have : ∀ k1, Reach st k k1 → Reach st rf k1 := by
            intro k1 h5
            induction h5 with
            | here => exact .on .here hb1 hn1 hk
            | on _ h6 h7 h8 ih => exact .on ih h6 h7 h8
          exact hth k' (this k' hk')
theorem Same.typ (h : Same st st') (ht : Typ c g ρ st) : Typ c g ρ st' := by
  have hl : ∀ l v, Lies g ρ st' l v ↔ Lies g ρ st l v := by intro l v; simp only [Lies, h.is, h.objs]
  exact ⟨ht.D, h.typed ht.typed, ht.vars, by simp only [h.objs]; exact ht.full, by simp only [h.objs]; exact ht.first, ht.globTy, ht.text, ht.globs, by simp only [hl, OfNode, h.objs]; exact ht.outs⟩
theorem Same.tab (h : Same st st') (ht : Tab c g ρ st) : Tab c g ρ st' := by
  have hl : ∀ l v, Lies g ρ st' l v ↔ Lies g ρ st l v := by intro l v; simp only [Lies, h.is, h.objs]
  exact ⟨by simp only [hl, Tells, h.is]; exact ht.globs, by simp only [hl, Tells, h.is]; exact ht.nodes, ht.only⟩
/-- What the types say of the rest of the way. -/
def wayTy (D : Defs) : Ty × Bool → List Step → Option (Ty × Bool)
  | q, [] => some q
  | q, s :: l => (stepTy D q s).bind (wayTy D · l)
/-- There is no element where nothing is. -/
theorem step_zero {names : Bool} (ht : Typ c g ρ st) (hc : Cov g ρ st f) (h : Zero a) (hs : stepTy g.S.D (t, true) s = some (u, b')) (hi : ∀ i, s = .elem i → okIdx c i) :
    Tri c (fun w => w.f = f) (stepOn p names k r s) fun r' w => w.f = f ∧ Both g ρ st a s r' u b' := by
  obtain ⟨i, rfl⟩ : ∃ i, s = .elem i := by cases s <;> first | exact ⟨_, rfl⟩ | simp [stepTy] at hs
  obtain ⟨b0, h1, h2⟩ := ht.first
  obtain ⟨o, w, s, since⟩ := a
  obtain ⟨rfl, rfl, rfl⟩ := h
  have hr : st.read ⟨0, [], some (0, 0), since⟩ = .ok b0.val := by simp [St.read, St.obj, h1, h2, bind, Got.bind, Val.get]
  have fin : ∀ r', IdxOk st ρ i → Both g ρ st ⟨0, [], some (0, 0), since⟩ (.elem i) r' u b' := by
    intro r' hi' rest; left
    cases i with
    | near => simp [stepTy] at hs
    | last => simp [stepTy] at hs
    | any => simp [St.at_, hr, bind, Got.bind]
    | lit n s => cases hi'; simp [St.at_, hr, bind, Got.bind]; intro h3; omega
    | var x s =>
      obtain ⟨rfl, v, hv, hn⟩ := hi'
      rcases hn with rfl | ⟨m, rfl⟩ <;> simp [St.at_, hr, hv, St.num, bind, Got.bind] <;> intro h3 h4 <;> omega
  have hn : i ≠ .near := by rintro rfl; simp [stepTy] at hs
  unfold stepOn
  refine by_read ?_
  have : ∀ q : Found, Tri c (fun w => w.f = f) (idx i >>= fun _ => pure q) fun r' w => w.f = f ∧ Both g ρ st ⟨0, [], some (0, 0), since⟩ (.elem i) r' u b' :=
    fun q => tri_bind (tri_idx ht hc (hi i rfl)) fun _ => tri_pure fun w hw => ⟨hw.1, fin q hw.2⟩
  cases i <;> first | exact absurd rfl hn | exact this _
theorem step_onZ (ht : Typ c g ρ st) (hb : Tab c g ρ st) (hc : Cov g ρ st f) (h : FoundZ g ρ st a r t b) (hs : stepTy g.S.D (t, b) s = some (u, b'))
    (hi : ∀ i, s = .elem i → okIdx c i) (hk : ∀ i n, s = .in_ i n none → False → ∃ l, st.read a = .ok (.alt i l)) :
    Tri c (fun w => w.f = f) (stepOn p false k r s) fun r' w => w.f = f ∧ Both g ρ st a s r' u b' := by
  rcases h with h | ⟨rfl, h⟩
  · exact step_on ht hb hc h hs hi (by simp)
  · exact step_zero ht hc h hs hi
theorem steps_f {names : Bool} : Tri c (fun w => w.f = f) (stepsOn p names k r l) fun _ w => w.f = f := by
  induction l generalizing k r with
  | nil => exact tri_pure fun _ h => h
  | cons s l ih => exact by_seq step_f fun _ => ih
theorem steps_on (hb : Tab c g ρ st) (ht : Typ c g ρ st) (hc : Cov g ρ st f) (h : FoundZ g ρ st a r t b) (hs : wayTy g.S.D (t, b) l = some (u, b'))
    (hi : ∀ i, .elem i ∈ l → okIdx c i) :
    Tri c (fun w => w.f = f) (stepsOn p false k r l) fun r' w => w.f = f ∧ (st.at_ ρ false a l = .stop ∨ ∃ a' st', Same st st' ∧ st.at_ ρ false a l = .ok (a', st') ∧ FoundZ g ρ st' a' r' u b') := by
  induction l generalizing k r t b a st with
  | nil =>
    simp only [wayTy, Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
    exact tri_pure fun w hw => ⟨hw, .inr ⟨a, st, Same.rfl_, rfl, h⟩⟩
  | cons s l ih =>
    simp only [wayTy, Option.bind_eq_some_iff] at hs
    obtain ⟨⟨t1, b1⟩, h1, h2⟩ := hs
    refine tri_bind (step_onZ ht hb hc h h1 (fun i e => hi i (by rw [e]; exact List.mem_cons_self ..)) (by simp)) fun r1 => tri_pull steps_f fun hg => ?_
    rcases hg l with e | ⟨a1, st1, hst, e, h3⟩
    · exact steps_f.post fun _ w hw => ⟨hw, .inl e⟩
    · refine (ih (hst.tab hb) (hst.typ ht) (hst.cov hc) h3 h2 fun i e => hi i (List.mem_cons_of_mem _ e)).post fun r2 w hw => ⟨hw.1, ?_⟩
      rw [e]
      rcases hw.2 with e2 | ⟨a2, st2, h4, h5, h6⟩
      · exact .inl e2
      · exact .inr ⟨a2, st2, hst.trans h4, h5, h6⟩
/-- The place is there: its root is one of the variables, or a global one. -/
def Rooted (g : Call) (ρ : Env) : Root → Prop | .var x => ∃ o, ρ.lookup x = some o | .glob n => n < g.globs
/-- **The judge finds a place where the machine finds it**, and there is something of its type; or the program stops. -/
def Finds (g : Call) (ρ : Env) (st : St) (p : Place) (r : Found) (t : Ty) (b : Bool) : Prop :=
  st.place ρ p = .stop ∨ ∃ a st', Same st st' ∧ st.place ρ p = .ok (a, st') ∧ FoundZ g ρ st' a r t b
theorem begun_f : Tri c (fun w => w.f = f) (begun p) fun _ w => w.f = f := by
  unfold begun; split
  · exact tri_ite (fun _ => tri_pure fun _ h => h) fun _ => tri_usable.post fun _ _ h => h.1
  · exact tri_pure fun _ h => h
theorem forM_touch {l : List Loan} : Tri c (fun w => w.f = f) (l.forM fun a => touch a.loc) fun _ w => w.f = f :=
  (tri_forM (Z := fun _ => True) fun a _ => (tri_touch (· = f)).post fun _ _ h => ⟨h, trivial⟩).post fun _ _ h => h.1
theorem find_f {names : Bool} : Tri c (fun w => w.f = f) (find p names) fun _ w => w.f = f := by
  unfold find
  exact by_seq begun_f fun _ => by_read (by_seq steps_f fun r => by_seq forM_touch fun _ => tri_pure fun _ h => h)
theorem tri_find (hb : Tab c g ρ st) (ht : Typ c g ρ st) (hc : Cov g ρ st f) (hr : Rooted g ρ p.root) (hs : wayTy g.S.D (rootTy c p.root, false) p.way = some (t, b))
    (hi : ∀ i, .elem i ∈ p.way → okIdx c i) (hu : ∀ x, p.root = .var x → (f.vs.getD x {}).has = .full) :
    Tri c (fun w => w.f = f) (find p) fun r w => w.f = f ∧ Finds g ρ st p r t b := by
  have main : ∀ o, st.place ρ p = st.at_ ρ false { o := o } p.way → Is g ρ st (rootLoc p.root) o → (∃ b0, st.objs[o]? = some b0 ∧ b0.live = true ∧ b0.val ≠ .none) → (g.T o).ty = rootTy c p.root → (g.T o).node = false →
      Tri c (fun w => w.f = f) (stepsOn p false 0 { at_ := [{ loc := rootLoc p.root, w := true }], ty := rootTy c p.root, via := [rootLoc p.root] } p.way >>= fun r => (r.at_.forM fun a => touch a.loc) >>= fun _ => pure r) fun r w => w.f = f ∧ Finds g ρ st p r t b := by
    intro o h0 h1 ⟨b0, h2, h3, h4⟩ h5 h6
    have hh : Found' g ρ st { o := o } { at_ := [{ loc := rootLoc p.root, w := true }], ty := rootTy c p.root, via := [rootLoc p.root] } (rootTy c p.root) false := by
      refine ⟨⟨b0.val, by simp [St.read, St.obj, h2, h3, bind, Got.bind, Val.get], h4, congrArg some h5, ?_⟩, rfl, rfl, ⟨_, List.mem_singleton.mpr rfl, h1, fun _ => ?_⟩, ?_⟩
      · rcases ht.typed.fits o b0 h2 with e | e
        · exact absurd e h4
        · rw [h5] at e; exact e
      · show ([] : List S) = endOf _ _ _; cases (g.T o).ty <;> simp [endOf]
      · intro b1 hb1 hn; have := (ht.typed.node _ _ hb1).mpr hn; rw [h6] at this; simp at this
    refine tri_bind (steps_on hb ht hc (.inl hh) hs hi) fun r => tri_bind (Q := fun _ w => w.f = f ∧ _) (tri_pull (Q0 := fun _ w => w.f = f) forM_touch fun h => forM_touch.post fun _ _ h' => ⟨h', h⟩) fun _ => tri_pure fun w hw => ⟨hw.1, ?_⟩
    unfold Finds; rw [h0]; exact hw.2
  refine by_seq begun_f fun _ => by_read ?_
  obtain ⟨root, way⟩ := p
  cases root with
  | var x =>
    obtain ⟨o, b0, h1, h2, h3⟩ := hc.there x (hu x rfl)
    exact main o (by simp [St.place, Env.obj, h1, bind, Got.bind]) h1 ⟨b0, h2, h3, (hc.vars x o b0 h1 h2).full (hu x rfl)⟩ (ht.vars x o h1).1 (ht.vars x o h1).2
  | glob n =>
    obtain ⟨b0, h2, h3, h4⟩ := ht.full n hr
    exact main n rfl ⟨rfl, hr⟩ ⟨b0, h2, h3, h4⟩ (ht.globTy n hr) (ht.globs n hr)
end Ku.Cover
