import Ku.Put
/-! # A variable has no value any more

It was given away, or it ends. Who leads there is good for nothing; all the rest is as it was. -/
namespace Ku.Cover
set_option autoImplicit true
open Ku.Base Ku.Judge
variable {c : Cx} {g : Call} {ρ : Env} {st st' : St} {f f1 f2 : Fact} {y o : Nat}
/-- None of these leads to `y`. -/
def Off (y : Nat) (L : List Loan) : Prop := ∀ l ∈ L, l.loc ≠ .var y
theorem gone_hit {l : Loan} (h : c.hits { loc := .var y } .gone quiet l = none) : l.loc ≠ .var y := by
  intro e
  have hm : meets l.way [] = true := by cases l.way with | nil => rfl | cons s _ => cases s <;> rfl
  simp [Cx.hits, e, Cx.exact, hm] at h
/-- What is known behind it. -/
structure Went (y : Nat) (f f' : Fact) : Prop where
  size : f'.vs.size = f.vs.size
  vs : ∀ z, z ≠ y → LessV (f.vs.getD z {}) (f'.vs.getD z {}) ∧ ((f'.vs.getD z {}).has = .full ∨ (f'.vs.getD z {}).has = .maybe → Off y (f.vs.getD z {}).loans)
  it : (f'.vs.getD y {}).has ≠ .full
  outs : ∀ l u, (l, u) ∈ f.outs → ∃ u', (l, u') ∈ f'.outs ∧ LessV u u' ∧ ((∀ w, u'.has ≠ .bad w) → Off y u.loans)
  flags : ∀ x l, (x, l) ∈ f'.flags → x ≠ y ∧ ∃ l', (x, l') ∈ f.flags ∧ (l = none ∧ l' = none ∨ ∃ k k', l = some k ∧ l' = some k' ∧ ∀ z ∈ k, z ∈ k' ∧ z ≠ y)
  rest : f'.stale = f.stale ∧ f'.old = f.old ∧ f'.renew = f.renew ∧ f'.fresh = f.fresh
  asked : f'.asked = none ∨ f'.asked = f.asked ∧ ∀ p l v, f.asked = some (p, l, v) → .var y ∉ v
theorem getD_none {vs : Array VF} : ((vs.setIfInBounds y v).getD y {}) = if y < vs.size then v else {} := by
  rw [getD_set]; by_cases h : y < vs.size
  · rw [ite_eq_left ⟨rfl, h⟩, ite_eq_left h]
  · rw [ite_eq_right (fun e => h e.2), ite_eq_right h]; simp [Array.getD_eq_getD_getElem?, h]
theorem has_of_less {a b : VF} (h : LessV a b) (e : b.has = .full ∨ b.has = .maybe) : b.has = a.has := by
  rcases h.2.2 with h | ⟨w, h⟩
  · exact h
  · rw [h] at e; simp at e
/-- What the judge does: it says nothing of `y` any more, and who leads there is good for nothing. -/
theorem went (now : Nat) (f : Fact) : Went y f (c.actOn now { loc := .var y } .gone by_ true
    { f with vs := f.vs.setIfInBounds y { has := .none }, flags := (f.flags.filter (·.1 != y)).map fun (z, l) => (z, l.map (·.filter (· != y))) }) := by
  have fl : ∀ x l, (x, l) ∈ ((f.flags.filter (·.1 != y)).map fun (z, l) => (z, l.map (·.filter (· != y)))) → x ≠ y ∧ ∃ l', (x, l') ∈ f.flags ∧ (l = none ∧ l' = none ∨ ∃ k k', l = some k ∧ l' = some k' ∧ ∀ z ∈ k, z ∈ k' ∧ z ≠ y) := by
    intro x l h
    obtain ⟨⟨x', l'⟩, h1, h2⟩ := List.mem_map.mp h
    cases h2
    obtain ⟨h3, h4⟩ := List.mem_filter.mp h1
    refine ⟨by simpa using h4, l', h3, ?_⟩
    cases l' with
    | none => exact .inl ⟨rfl, rfl⟩
    | some k => exact .inr ⟨_, k, rfl, rfl, fun z hz => by have := List.mem_filter.mp hz; exact ⟨this.1, by simpa using this.2⟩⟩
  have nr : (Hit.gone == .read) = false := rfl
  have nv : (Hit.gone == .value) = false := rfl
  -- first `y` alone, then each
  let v1 : Array VF := f.vs.setIfInBounds y { has := .none }
  have other_vs : ∀ f0 : Fact, (c.other (.var y) f0).vs.size = f0.vs.size := fun f0 => by simp only [Cx.other]; split <;> simp
  refine ⟨?_, fun z hz => ?_, ?_, fun l u h => ?_, fun x l h => fl x l ?_, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  · simp only [Cx.actOn, nr, Bool.false_eq_true, ite_false, ite_true, Array.size_mapIdx]; rw [other_vs]; simp
  · simp only [Cx.actOn, nr, Bool.false_eq_true, ite_false, ite_true]
    rw [getD_mapIdx_eq, other_vs, Array.size_setIfInBounds]
    by_cases hs : z < f.vs.size
    · rw [ite_eq_left hs]
      have e : (f.vs.setIfInBounds y { has := .none }).getD z {} = f.vs.getD z {} := by rw [getD_set, ite_eq_right (fun h => hz h.1.symm)]
      have l1 := (less_other (c := c) (f := { f with vs := f.vs.setIfInBounds y { has := .none }, flags := (f.flags.filter (·.1 != y)).map fun (z, l) => (z, l.map (·.filter (· != y))) }) (l := .var y) z).1
      dsimp only at l1
      rw [e] at l1
      refine ⟨l1.trans less_left, fun h l hl => ?_⟩
      rw [← l1.1] at hl
      unfold Cx.left at h; dsimp only at h
      split at h
      · rename_i e
        simp only [nr, nv, Bool.or_self, Bool.and_false, Bool.false_or, Bool.not_eq_true'] at e
        rcases h with h | h <;> (unfold VF.has_ at e; rw [h] at e; cases e)
      · unfold VF.spoilt at h
        split at h
        · rcases h with h | h <;> simp at h
        · rename_i e; exact gone_hit (List.findSome?_eq_none_iff.mp e l hl)
    · rw [ite_eq_right hs]
      have : f.vs.getD z {} = {} := by simp [Array.getD_eq_getD_getElem?, hs]
      rw [this]; exact ⟨LessV.refl, fun _ l hl => by simp at hl⟩
  · simp only [Cx.actOn, nr, Bool.false_eq_true, ite_false, ite_true]
    rw [getD_mapIdx_eq, other_vs, Array.size_setIfInBounds]
    split
    · rename_i hs
      have l1 := ((less_other (c := c) (f := { f with vs := f.vs.setIfInBounds y { has := .none }, flags := (f.flags.filter (·.1 != y)).map fun (z, l) => (z, l.map (·.filter (· != y))) }) (l := .var y) y).1).trans (less_left (c := c) (now := now) (a := { loc := .var y }) (how := .gone) (by_ := by_) (x := y))
      dsimp only at l1
      rw [getD_none, ite_eq_left hs] at l1
      intro e
      have := has_of_less l1 (.inl e); rw [this] at e; cases e
    · intro e; cases e
  · refine ⟨c.leftOut now { loc := .var y } .gone u, ?_, less_leftOut, fun h => ?_⟩
    · simp only [Cx.actOn, nr, Bool.false_eq_true, ite_false, ite_true, Cx.other]; exact List.mem_map.mpr ⟨_, h, rfl⟩
    · intro l hl
      unfold Cx.leftOut at h
      split at h
      · rename_i w e; exact absurd e (h w)
      · unfold VF.spoilt at h
        split at h
        · exact absurd rfl (h _)
        · rename_i e
          have := List.findSome?_eq_none_iff.mp e l hl
          by_cases hn : l.loc = .node
          · rw [hn]; simp
          · rw [ite_eq_right (by simpa using hn)] at this; exact gone_hit this
  · simp only [Cx.actOn, nr, Bool.false_eq_true, ite_false, ite_true, Cx.other] at h
    exact (List.mem_filter.mp h).1
  · simp only [Cx.actOn, nr, Bool.false_eq_true, ite_false, ite_true, Cx.other]
    cases e1 : f.asked with
    | none => exact .inl rfl
    | some z =>
      obtain ⟨p, l, v⟩ := z
      dsimp only
      by_cases h : v.contains (.var y) = true
      · left; rw [ite_eq_left h]
      · right; rw [ite_eq_right h]; exact ⟨rfl, fun p' l' v' e' => by cases e'; simpa using h⟩
/-- In memory: this object has no value any more, or is not there; all others are as they were. -/
structure Left (o : Nat) (st st' : St) : Prop where
  objs : ∀ (i : Nat) (b : Obj), st.objs[i]? = some b → ∃ b', st'.objs[i]? = some b' ∧ b'.arena = b.arena ∧ (i ≠ o → b' = b) ∧ (i = o → b'.live = true → b'.val = .none)
  back : ∀ (i : Nat) (b' : Obj), st'.objs[i]? = some b' → ∃ b, st.objs[i]? = some b
  asked : st'.asked = st.asked
theorem Left.else_ (S : Left o st st') (h : i ≠ o) : st'.objs[i]? = st.objs[i]? := by
  cases e : st.objs[i]? with
  | some b => obtain ⟨b', h1, _, h2, _⟩ := S.objs i b e; rw [h1, h2 h]
  | none =>
    cases e' : st'.objs[i]? with
    | none => rfl
    | some b' => obtain ⟨b, h1⟩ := S.back i b' e'; rw [e] at h1; cases h1
theorem Left.is (S : Left o st st') : Is g ρ st l i → Is g ρ st' l i := by
  cases l <;> try exact id
  rintro ⟨b, h1, h2⟩; obtain ⟨b', h3, h4, _⟩ := S.objs i b h1; exact ⟨b', h3, by rw [h4]; exact h2⟩
theorem Left.ofNode (S : Left o st st') : OfNode st r → OfNode st' r := S.is (l := .node) (g := { start := 0, globs := 0, outs := fun _ _ _ => False, near := fun _ _ _ => False, mine := fun _ => false, hot := fun _ => False, asks := fun _ => False, inner := [], S := ⟨default, fun _ _ => .void, fun _ => [], fun _ => .void, 0, fun _ => .void, false⟩, T := ⟨0, fun _ => ⟨.void, false, false⟩⟩ }) (ρ := [])
/-- What this variable is, it is by no other name. -/
structure Lone (g : Call) (ρ : Env) (y o : Nat) : Prop where
  at_ : ρ.lookup y = some o
  /-- it is of this call, or a variable that a closure has -/
  late : o < g.start → ¬ g.kept o
  vars : ∀ z, ρ.lookup z = some o → z = y
  hot : ∀ l k, g.hot l ∨ Still l → From g ρ l k → k.o = o → l = .var y
  firm : ∀ r, Firm g r → r.o ≠ o
theorem Left.there (S : Left o st st') (N : Lone g ρ y o) (hb : Tab c g ρ st) (h : There st r) (hr : r.o ≠ o) : There st' r := by
  have key : ∀ k, Reach st' r k → There st k ∧ k.o ≠ o := by
    intro k hk
    induction hk with
    | here => exact ⟨h, hr⟩
    | @on k b l h1 h2 h3 h4 ih =>
      rw [S.else_ ih.2] at h2
      have hli : b.live = true := by
        obtain ⟨u, h5, _⟩ := ih.1 _ .here
        obtain ⟨b1, h6, h7, _⟩ := read_get h5
        dsimp only at h6; rw [h2] at h6; cases h6; exact h7
      obtain ⟨z, h8, h9⟩ := hb.nodes b.val ⟨_, b, ⟨b, h2, h3⟩, h2, hli, rfl⟩ l h4
      exact ⟨fun k' hk' => ih.1 k' (reach_on h2 h3 h4 hk'), N.firm l (firm_of_still h9 (hb.onlyN z h8))⟩
  intro k hk
  obtain ⟨h1, h2⟩ := key k hk
  obtain ⟨v, h3, h4⟩ := h1 k .here
  refine ⟨v, ?_, h4⟩
  simp only [St.read, St.obj] at h3 ⊢; rw [S.else_ h2]; exact h3
theorem Left.good (S : Left o st st') (N : Lone g ρ y o) (hb : Tab c g ρ st) {l : Loan} (h : Tells g ρ l r) (hh : g.hot l.loc ∨ Firm g r → There st r) (hl : l.loc ≠ .var y) : g.hot l.loc ∨ Firm g r → There st' r := by
  intro e
  refine S.there N hb (hh e) ?_
  rcases e with e | e
  · intro eo
    obtain ⟨k, _, _, h1, h2, _⟩ := h.1
    exact hl (N.hot l.loc k (.inl e) h1 (h2.trans eo))
  · exact N.firm r e
theorem Left.var (S : Left o st st') (N : Lone g ρ y o) (hx : x ≠ y) : st'.var ρ x = st.var ρ x := by
  simp only [St.var, Env.obj]
  cases e : ρ.lookup x with
  | none => rfl
  | some i =>
    have : i ≠ o := fun h => hx (N.vars x (by rw [e, h]))
    simp only [bind, Got.bind, St.read, St.obj, S.else_ this]
/-- **What the judge knows is so when a variable has no value any more.** -/
theorem gone_cov (hc : Cov g ρ st f) (S : Left o st st') (N : Lone g ρ y o) (hb : Tab c g ρ st) (h : Went y f f') (ha : Aside g ρ st' f') : Cov g ρ st' f' := by
  obtain ⟨r1, r2, r3, r4⟩ := h.rest
  refine ⟨fun x o h1 => by rw [h.size]; exact hc.size x o h1, fun x e => ?_, fun x i b' hx hb' hli => ?_, fun x d v hot hl r hr => ?_, ha.1.marks, ha.1.made, ha.1.classes, fun x l e => ?_, fun l v n h1 hl h3 h4 r hr h5 => ?_, ha.2, ha.1.last, ?_, ?_⟩
  rotate_right
  · refine hc.since.keep (fun i b h1 h2 h3 h4 => ⟨b, by rw [S.else_ (fun e => N.late (e ▸ h1) (e ▸ h2))]; exact h4, h3, rfl, rfl⟩) (fun l u hu => ?_) fun r h2 h3 ⟨v, h4, h5⟩ => ?_
    · obtain ⟨u', h1, h2, _⟩ := h.outs l u hu
      exact ⟨u', h1, by rw [h2.1]; exact fun _ h => h, fun w hw => h2.2.2.elim (fun e => ⟨w, e.trans hw⟩) id⟩
    · have hne : r.o ≠ o := by
        intro e
        rcases h3 with ⟨h1, h3 | ⟨l, m, h3, h6, ⟨u, h7, h8⟩, h9⟩⟩ | h3
        rotate_right
        · exact N.firm r h3 e
        · exact N.late (e ▸ h1) (e ▸ h3)
        · obtain ⟨u', h10, _, h11⟩ := h.outs l u h7
          obtain ⟨⟨k, _, _, e1, e2, _⟩, _⟩ := h3
          exact h11 (fun w => h9 u' w h10) m h8 (N.hot m.loc k (.inl h6) e1 (e2.trans e))
      refine ⟨v, ?_, h5⟩
      simp only [St.read, St.obj] at h4 ⊢; rw [S.else_ hne]; exact h4
  · have hne : x ≠ y := by rintro rfl; exact h.it e
    obtain ⟨i, b, h1, h2, h3⟩ := hc.there x (by rw [← has_of_less (h.vs x hne).1 (.inl e)]; exact e)
    exact ⟨i, b, h1, by rw [S.else_ (fun h => hne (N.vars x (by rw [h1, h])))]; exact h2, h3⟩
  · by_cases hne : x = y
    · subst hne
      rw [N.at_] at hx; cases hx
      obtain ⟨b, h1⟩ := S.back _ b' hb'
      obtain ⟨b1, h2, _, _, h3⟩ := S.objs _ b h1
      rw [hb'] at h2; cases h2
      rw [h3 rfl hli]
      exact ⟨fun _ => rfl, fun e => absurd e h.it, by simp [refs], by simp [codesOf], fun _ => by simp [refs]⟩
    · rw [S.else_ (fun h => hne (N.vars x (by rw [hx, h])))] at hb'
      have hv := (h.vs x hne).1.val (hc.vars x i b' hx hb' hli)
      refine ⟨hv.empty, hv.full, hv.loans, fun k hk => ⟨(hv.codes k hk).1, fun n p hp => by obtain ⟨l, h1, h2⟩ := (hv.codes k hk).2 n p hp; exact ⟨l, h1, S.is h2⟩⟩, fun e r hr => ?_⟩
      obtain ⟨l, h1, h2, h3⟩ := hv.good e r hr
      exact ⟨l, h1, h2, S.good N hb h2 h3 ((h.vs x hne).2 e l (by rw [← (h.vs x hne).1.1]; exact h1))⟩
  · obtain ⟨k, b, h1, h2, h3, h4⟩ := hl
    have hne : k.o ≠ o := fun e => by have := N.hot (.out x d) k (.inl hot) (.inl h1) e; cases this
    rw [S.else_ hne] at h2
    obtain ⟨a, e1, e2, e3⟩ := hc.outs x d v hot ⟨k, b, h1, h2, h3, h4⟩ r hr
    have base := fun (q2 : Loc.out x d ∉ f'.stale) (q3 : f'.old = true → OfNode st' r → Loc.out x d ∈ f'.renew) => e3 (by rw [← r1]; exact q2) (fun e on => by rw [← r3]; exact q3 (by rw [r2]; exact e) (S.ofNode on))
    refine ⟨a, ?_, e2, fun q2 q3 q4 => q4.elim (fun ⟨q4, q5⟩ => S.good N hb e2 (fun hp => base q2 q3 (hp.imp (fun hq => ⟨fun u w hu hw => ?_, hq⟩) id)) ?_ (.inl q5)) fun q5 => S.there N hb (base q2 q3 (.inr q5)) (N.firm r q5)⟩
    · rcases e1 with e1 | ⟨u, hu, hl⟩
      · exact .inl e1
      · obtain ⟨u', hu', h5, _⟩ := h.outs _ u hu; exact .inr ⟨u', hu', by rw [h5.1]; exact hl⟩
    · obtain ⟨u', hu', h5, _⟩ := h.outs _ u hu
      rcases h5.2.2 with e | ⟨w', e⟩
      · exact q4 u' w hu' (e.trans hw)
      · exact q4 u' w' hu' e
    · rcases e1 with rfl | ⟨u, hu, hl⟩
      · simp [loan]
      · obtain ⟨u', hu', _, h5⟩ := h.outs _ u hu; exact h5 (fun w => q4 u' w hu') a hl
  · obtain ⟨hne, l', h1, h2⟩ := h.flags x l e
    have h3 := hc.flags x l' h1
    rcases h2 with ⟨rfl, rfl⟩ | ⟨k, k', rfl, rfl, h2⟩
    · intro v hv; rw [S.var N hne] at hv; exact h3 v hv
    · intro n hn hn0 z hz
      rw [S.var N hne] at hn
      obtain ⟨h4, h5⟩ := h2 z hz
      rw [S.var N h5]; exact h3 n hn hn0 z h4
  · obtain ⟨i, b, h6, h7, h8, rfl⟩ := hl
    have hne : i ≠ o := fun e => by have := N.hot (.glob n) ⟨i, [], false, none, 0, false⟩ (.inr trivial) ⟨h6.1, h6.2, rfl, rfl⟩ e; cases this
    rw [S.else_ hne] at h7
    have hl : Lies g ρ st (.glob n) b.val := ⟨i, b, h6, h7, h8, rfl⟩
    obtain ⟨z, e1, e2⟩ := hb.globs n _ hl r hr
    refine S.there N hb (hc.stale l _ n (by rw [← r4]; exact h1) hl h3 (by rw [← r1]; exact h4) r hr fun e on => ?_) (N.firm r (firm_of_still e2 (hb.only n z e1)))
    rw [← r3, ← r4]; exact h5 (by rw [r2]; exact e) (S.ofNode on)
  · rcases h.asked with e | ⟨e, h5⟩
    · rw [e]; trivial
    · rw [e]
      have := hc.asked
      cases hz : f.asked with
      | none => trivial
      | some z =>
        obtain ⟨p, t, V⟩ := z
        rw [hz] at this
        obtain ⟨a, h1, ⟨l1, g2, g3, k, u, r, g4, g5, g6⟩, h2⟩ := this
        have hne : a.o ≠ o := fun e => h5 p t V hz (by have := N.hot l1.loc k (.inl g3) g4 (g5.trans e); rw [← this]; exact g2)
        refine ⟨a, by rw [S.asked]; exact h1, ⟨l1, g2, g3, k, u, r, g4, g5, g6⟩, fun ht => ?_⟩
        obtain ⟨t', l', h3, h4⟩ := h2 ht
        exact ⟨t', l', by simp only [St.read, St.obj] at h3 ⊢; rw [S.else_ hne]; exact h3, h4⟩
/-! ## The judge does so -/
theorem unsaid (y : Nat) (f : Fact) : (if f.flags.isEmpty = true then f else { f with flags := (f.flags.filter (·.1 != y)).map fun (z, l) => (z, l.map (·.filter (· != y))) }) = { f with flags := (f.flags.filter (·.1 != y)).map fun (z, l) => (z, l.map (·.filter (· != y))) } := by
  split
  · rename_i h; rw [List.isEmpty_iff] at h; simp [h]; cases f; simp_all
  · rfl
/-- **It has no value from here on**: what is on its way does not lead there either. -/
theorem tri_leaves {H : List VF} : Tri c (fun w => w.f = f ∧ w.held = H) (do unsay y; setV y { has := .none }; act { loc := .var y } .gone) fun _ w => Went y f w.f ∧ w.held = H ∧ ∀ v ∈ H, Off y v.loans := by
  refine tri_bind (Q := fun _ w => w.f = { f with flags := (f.flags.filter (·.1 != y)).map fun (z, l) => (z, l.map (·.filter (· != y))) } ∧ w.held = H) (tri_upd fun w h => ⟨by rw [h.1]; exact unsaid y f, h.2⟩) fun _ => ?_
  refine tri_bind (Q := fun _ w => w.f = { f with vs := f.vs.setIfInBounds y { has := .none }, flags := (f.flags.filter (·.1 != y)).map fun (z, l) => (z, l.map (·.filter (· != y))) } ∧ w.held = H) (tri_upd fun w h => ⟨by rw [h.1], h.2⟩) fun _ => ?_
  unfold act
  refine tri_bind ((tri_told' (F := fun w => w.f = _ ∧ w.held = H) fun _ _ h => h).post fun _ _ h => h.1) fun _ => by_seq (tri_passed_frame fun _ _ h => h) fun _ => by_read (by_get fun w0 => ?_)
  refine tri_bind (Q := fun _ w => Went y f w.f ∧ w.held = H) (tri_upd fun w hw => ⟨by rw [hw.2.1]; exact went _ _, hw.2.2⟩) fun _ => ?_
  simp only [Option.all_none, ite_true]
  exact tri_holders_checked.post fun _ w h => ⟨h.1.1,h.1.2,fun v hv l hl =>
    gone_hit ((h.2 v (by rw [h.1.2]; exact hv)).1 l hl)⟩
/-! ## The machine does so -/
theorem write_left (ok : st.write { o := o } .none = .ok st') (hl : Lasts st st') : Left o st st' := by
  obtain ⟨h1, h2⟩ := write_objs ok
  have ha : st'.asked = st.asked := by
    simp only [St.write, bind] at ok; obtain ⟨_, _, h⟩ := Got.bind_ok ok; obtain ⟨_, _, h⟩ := Got.bind_ok h; cases h; rfl
  refine ⟨fun i b hb => ?_, fun i b' hb' => ?_, ha⟩
  · obtain ⟨b', h3, h4, h5⟩ := h2 i b hb
    have h6 := hl i b b' hb h3
    refine ⟨b', h3, h4, fun e => ?_, fun e _ => ?_⟩
    · simp only [St.write, bind] at ok
      obtain ⟨c0, _, h⟩ := Got.bind_ok ok; obtain ⟨_, _, h⟩ := Got.bind_ok h
      simp only [Got.ok.injEq] at h
      rw [← h] at h3
      simp only [List.isEmpty_nil, ite_true, List.getElem?_map, List.getElem?_set_ne (Ne.symm e), hb, Option.map_some, Option.some.injEq] at h3
      rw [← h3] at h6 ⊢
      split
      · rename_i e1; rw [ite_eq_left e1] at h6; cases b; simp at h6 ⊢; exact h6
      · rfl
    · rcases h5 with ⟨h5, _⟩ | ⟨_, _, h5⟩
      · exact absurd e h5
      · simpa [Val.set] using h5.symm
  · have : i < st.objs.length := by rw [← h1]; exact (List.getElem?_eq_some_iff.mp hb').1
    exact ⟨_, List.getElem?_eq_getElem this⟩
theorem kill_left : Left o st (st.kill fun i _ => i == o) := by
  refine ⟨fun i b hb => ?_, fun i b' hb' => ?_, rfl⟩
  · refine ⟨if i == o then { b with live := false } else b, by simp [St.kill, hb], ?_, fun e => ?_, fun e h => ?_⟩
    · split <;> rfl
    · rw [ite_eq_right (by simpa using e)]
    · rw [ite_eq_left (by simpa using e)] at h; cases h
  · simp only [St.kill, List.getElem?_mapIdx, Option.map_eq_some_iff] at hb'
    obtain ⟨b, h, _⟩ := hb'; exact ⟨b, h⟩
end Ku.Cover
