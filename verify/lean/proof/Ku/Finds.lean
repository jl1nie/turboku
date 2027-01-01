import Ku.Ways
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
def mineB (c : Cx) : Loc → Bool | .var x => c.f.mine.getD x true | _ => false
def cloB (c : Cx) : Loc → Bool | .out x _ => (match c.f.types.getD x .void with | .clo .. => true | _ => false) | _ => false
/-- It is of this call, or behind a closure, which is told where that was given, or it is told that this function looks at it. -/
def Seen (c : Cx) (l : Loc) : Prop := mineB c l = true ∨ cloB c l = true ∨ l ∈ c.said.touch
/-! ## What is known of all of it -/
/-- What the types say, and what is so from the beginning of a function on. -/
structure Typ (c : Cx) (g : Call) (ρ : Env) (st : St) : Prop where
  mine : ∀ x, g.mine x = c.f.mine.getD x true
  inner : g.inner = c.said.inner
  /-- who is asked for is told -/
  hot : ∀ l, Seen c l → g.hot l
  asks : ∀ n ∈ c.said.needs, g.asks n
  D : g.S.D = c.D
  typed : Typed g.S g.T st
  vars : ∀ x o, ρ.lookup x = some o → (g.T o).ty = c.f.types.getD x .void ∧ (g.T o).node = false
  /-- global variables always have a value -/
  full : ∀ n, n < g.globs → ∃ b, st.objs[n]? = some b ∧ b.live = true ∧ b.val ≠ .none
  /-- the first one is there for what leads nowhere -/
  first : ∃ b, st.objs[0]? = some b ∧ b.live = true
  globTy : ∀ n, 0 < n → n < g.globs → (g.T n).ty = (c.D.globals.getD (n - 1) default).ty
  /-- every global variable of the program is one of the call's -/
  rooms : c.D.globals.size < g.globs
  text : ∀ o, (g.T o).text = true → (g.T o).node = false
  globs : ∀ n, n < g.globs → (g.T n).node = false
  /-- behind what is of a type that leads to no node there is none -/
  outs : ∀ x d v, Lies' g ρ st (.out x d) v → toNode c.D 20 (c.f.types.getD x .void) = false → ∀ r ∈ refs v, ¬ OfNode st r
/-- From this place the tables lead to that one. -/
def On (c : Cx) : Loc → Loc → Prop
  | .glob n, l => ∃ a ∈ (c.t.globs.getD n {}).loans, a.loc = l
  | .node, l => ∃ a ∈ c.t.nodes.loans, a.loc = l
  | _, _ => False
/-- This is a loan that the tables have for this place. -/
def InT (c : Cx) : Loc → Loan → Prop
  | .glob n, a => a ∈ (c.t.globs.getD n {}).loans
  | .node, a => a ∈ c.t.nodes.loans
  | _, _ => False
theorem on_iff : On c k l ↔ ∃ a, InT c k a ∧ a.loc = l := by
  cases k <;> first | exact Iff.rfl | exact ⟨fun h => h.elim, fun ⟨_, h, _⟩ => h.elim⟩
/-- The tables are right: what a global variable, or a node, leads to. -/
structure Tab (c : Cx) (g : Call) (ρ : Env) (st : St) : Prop where
  globs : ∀ n v, Lies g ρ st (.glob n) v → ∀ r ∈ refs v, ∃ l ∈ (c.t.globs.getD n {}).loans, Tells g ρ l r
  nodes : ∀ v, Lies g ρ st .node v → ∀ r ∈ refs v, ∃ l ∈ c.t.nodes.loans, Tells g ρ l r
  only : ∀ n l, l ∈ (c.t.globs.getD n {}).loans → Still l.loc
  onlyN : ∀ l, l ∈ c.t.nodes.loans → Still l.loc
  /-- what the tables lead to is also where somebody else may have led to -/
  far : ∀ x d k a, g.firm x d k → InT c k a → g.near x (min (d + 1) 3) a
theorem refs_junk (z : Shp) : refs z.junk = [] := by
  induction z with
  | num => rfl
  | nil => rfl
  | cons a r h1 h2 =>
    simp only [Shp.junk]
    cases e : r.junk <;> simp only [refs, refsL, h1, List.append_nil, List.nil_append]
    rw [e] at h2; simpa [refs] using h2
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
theorem by_look' {m : J α} {k : α → J β} (a : α) (hm : ∀ w, (m c) w = (a, w)) (h : Tri c P (k a) Z) : Tri c P (m >>= k) Z := by
  have e : ∀ w, ((m >>= k) c) w = (k a c) w := fun w => by show (k ((m c) w).1 c) ((m c) w).2 = _; rw [hm w]
  exact ⟨fun w he => h.mono w (by rw [← e]; exact he), fun w hp he => by rw [e] at he ⊢; exact h.spec w hp he⟩
theorem by_mineB {k : Bool → J β} (h : Tri c P (k (mineB c l)) Z) : Tri c P (mine l >>= k) Z :=
  by_look' _ (by cases l <;> exact fun _ => rfl) h
theorem by_cloB {k : Bool → J β} (h : Tri c P (k (cloB c l)) Z) : Tri c P (ofClo l >>= k) Z :=
  by_look' _ (by cases l <;> exact fun _ => rfl) h
theorem by_mine {k : Bool → J β} (h : ∀ b, Tri c P (k b) Z) : Tri c P (mine l >>= k) Z := by_mineB (h _)
theorem by_ofClo {k : Bool → J β} (h : ∀ b, Tri c P (k b) Z) : Tri c P (ofClo l >>= k) Z := by_cloB (h _)
/-- Nothing but what is told changes. -/
theorem tri_touch (F : Fact → Prop) : Tri c (fun w => F w.f) (touch l) (fun _ w => F w.f ∧ Seen c l) := by
  refine by_mineB (by_cloB (tri_ite (fun _ => ?_) fun h => tri_pure fun w hw => ⟨hw, ?_⟩))
  · exact tri_tell (fun s => ⟨fun _ h => mem_un.mpr (.inl h), fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => by first | exact h | exact mem_un.mpr (.inl h) | cases h⟩) fun w h hu => ⟨h, .inr (.inr (hu.touch _ (mem_un.mpr (.inr (List.mem_singleton.mpr rfl)))))⟩
  · unfold Seen; cases h1 : mineB c l <;> cases h2 : cloB c l <;> simp_all
theorem tri_touch' (F : Fact → Prop) : Tri c (fun w => F w.f) (touch l) (fun _ w => F w.f) := (tri_touch F).post fun _ _ h => h.1
/-- Legacy static acceptance condition, not a semantic no-node guarantee.
During migration, the old E proof still has Typ.outs as a premise; the
replacement proof uses PastClean instead. -/
abbrev LegacyClean := StalesStatic
/-- The new check records a call-entry obligation, with the exact renewal
exception of passed. It is not the former type-based non-node claim. -/
abbrev Clean := PastClean
theorem tri_stales : Tri c (fun w => w.f = f) (stales l) (fun _ w => w.f = f ∧ Clean c f l) :=
  tri_stales_past
theorem tri_looks : Tri c (fun w => w.f = f) (looks l) (fun _ w => w.f = f ∧ Clean c f l) :=
  tri_looks_past

theorem tri_stales_legacy : Tri c (fun w => w.f = f) (stales l) (fun _ w => w.f = f ∧ LegacyClean c f l) := by
  rw [stales_split]
  exact by_seq (tri_passed_f (· = f)) fun _ => tri_stales_check
theorem tri_looks_legacy : Tri c (fun w => w.f = f) (looks l) (fun _ w => w.f = f ∧ LegacyClean c f l) := by
  unfold looks
  refine tri_bind tri_stales_legacy fun _ => ?_
  cases l with
  | glob g => exact by_get fun k => tri_ite (fun _ => tri_tell (fun s => ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => by first | exact h | exact mem_un.mpr (.inl h) | cases h⟩) fun w h _ => h.2) fun _ => tri_pure fun w h => h.2
  | _ => exact tri_pure fun _ h => h
theorem by_behind {k : List Nat → J β} (h : Tri c P (k (((c.t.gets.getD c.me []).lookup (FUNS x)).getD [])) Z) : Tri c P (behind x >>= k) Z := ⟨h.mono, h.spec⟩
theorem text_refs {s : World} (h : Fits s false T v (.arr n .u8)) : refs v = [] := by
  cases h with
  | arr _ h =>
    simp only [refs]
    cases e : refsL _ with
    | nil => rfl
    | cons r l =>
      obtain ⟨v, hv, hr⟩ := refsL_mem.mp (e ▸ List.mem_cons_self ..)
      cases h v hv <;> simp_all [refs]
  | _ => rfl
theorem tells_far {l : Loan} (h : Tells g ρ l r) : Tells g ρ { l with far := b } r := h
theorem refs_of (h : Val.get b w = .ok v) : ∀ k ∈ refs v, k ∈ refs b := fun _ hk => get_refs h hk
theorem tri_looks' : Tri c (fun w => w.f = f ∧ Seen c l) (looks l) (fun _ w => w.f = f ∧ Clean c f l ∧ Seen c l) :=
  (tri_pull (Q0 := fun _ _ => True) (tri_looks.post fun _ _ _ => trivial) fun h => tri_looks.post fun _ _ hw => ⟨hw.1, hw.2, h⟩)
theorem tri_looks_legacy' : Tri c (fun w => w.f = f ∧ Seen c l) (looks l) (fun _ w => w.f = f ∧ LegacyClean c f l ∧ Seen c l) :=
  (tri_pull (Q0 := fun _ _ => True) (tri_looks_legacy.post fun _ _ _ => trivial) fun h => tri_looks_legacy.post fun _ _ hw => ⟨hw.1, hw.2, h⟩)
/-- It was set here, or it is said that its value from before is asked for. -/
def AsksFor (c : Cx) (f : Fact) (l : Loc) : Prop := ∀ n, l = .glob n → n ∈ f.fresh ∨ n ∈ c.said.needs
theorem tri_looks_asks : Tri c (fun w => w.f = f) (looks l) (fun _ w => w.f = f ∧ AsksFor c f l) := by
  unfold looks
  refine tri_bind (tri_stales_past.post fun _ _ h => h.1) fun _ => ?_
  cases l with
  | glob g =>
    refine by_get fun k => tri_ite (fun _ => tri_tell (fun _ => ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => mem_un.mpr (.inl h)⟩) fun w h hu =>
      ⟨h.2, fun n e => by cases e; exact .inr (hu.needs _ (mem_un.mpr (.inr (List.mem_singleton.mpr rfl))))⟩) fun hn => tri_pure fun w h => ⟨h.2, fun n e => by
        cases e; obtain ⟨rfl, hf⟩ := h; rw [hf] at hn; exact .inl (by simpa using hn)⟩
  | _ => exact tri_pure fun w h => ⟨h, fun _ e => by cases e⟩
theorem tri_looks_all : Tri c (fun w => w.f = f ∧ Seen c l) (looks l) (fun _ w => w.f = f ∧ Clean c f l ∧ Seen c l ∧ AsksFor c f l) :=
  have a := tri_looks' (c := c) (f := f) (l := l); have b := tri_looks_asks (c := c) (f := f) (l := l)
  ⟨a.mono, fun w h he => have x := a.spec w h he; ⟨x.1, x.2.1, x.2.2, (b.spec w h.1 he).2⟩⟩
theorem tri_looks_legacy_all : Tri c (fun w => w.f = f ∧ Seen c l) (looks l) (fun _ w => w.f = f ∧ LegacyClean c f l ∧ Seen c l ∧ AsksFor c f l) :=
  have a := tri_looks_legacy' (c := c) (f := f) (l := l); have b := tri_looks_asks (c := c) (f := f) (l := l)
  ⟨a.mono, fun w h he => have x := a.spec w h he; ⟨x.1, x.2.1, x.2.2, (b.spec w h.1 he).2⟩⟩
/-- Legacy conditional inLoc: still relies on Typ.outs, under migration.
The current F proof must not count this condition as established. -/
theorem tri_inLoc (ht : Typ c g ρ st) (hb : Tab c g ρ st) (hc : Cov g ρ st f) (hw : ∃ q : Loan, q.loc = l ∧ Way g ρ q false o way) (ho : st.objs[o]? = some b) (hl : b.live = true)
    (hg : b.val.get way = .ok v) (hn : b.arena.isSome = true → ∀ k ∈ refs b.val, There st k) :
    Tri c (fun w => w.f = f) (inLoc l) fun r w => w.f = f ∧ ∀ k ∈ refs v, ∃ a ∈ r.1, Tells g ρ a k ∧ (g.hot a.loc ∨ Firm g k → There st k) := by
  obtain ⟨q, rfl, hw⟩ := hw
  have text : (g.T o).text = true → refs b.val = [] := by
    intro hi
    rcases ht.typed.fits o b ho with e | e
    · rw [e]; rfl
    · obtain ⟨_, h9⟩ := ht.typed.text o b ho hi; rw [h9] at e; exact text_refs e
  have sees : ∀ k ∈ refs b.val, ∃ u, Sees g.S.D (g.T k.o).ty k u := by
    intro k hk
    rcases ht.typed.fits o b ho with e | e
    · rw [e] at hk; simp [refs] at hk
    · exact refs_sees e hk
  obtain ⟨r0, t0, r, h1, h2, h3, _⟩ := hw
  subst h2
  suffices H : (∀ x d, q.loc = .out x d → g.outs x d r0 → Tri c (fun w => w.f = f) (inLoc q.loc) fun r w => w.f = f ∧ ∀ k ∈ refs v, ∃ a ∈ r.1, Tells g ρ a k ∧ (g.hot a.loc ∨ Firm g k → There st k)) →
      Tri c (fun w => w.f = f) (inLoc q.loc) fun r w => w.f = f ∧ ∀ k ∈ refs v, ∃ a ∈ r.1, Tells g ρ a k ∧ (g.hot a.loc ∨ Firm g k → There st k) by
    refine H fun x d e h1 => ?_
    rw [e]
    have : ∃ v0, b.val.get r0.way = .ok v0 ∧ v0.get r = .ok v := by
      rw [h3, get_app] at hg; exact Got.bind_ok hg
    obtain ⟨v0, g1, g2⟩ := this
    have hlies : Lies g ρ st (.out x d) v0 := ⟨r0, b, h1, ho, hl, g1⟩
    unfold inLoc
    refine tri_bind (tri_touch (· = f)) fun _ => tri_bind tri_looks_legacy' fun _ => ?_
    refine by_get fun k0 => tri_bind (Q := fun _ w => (k0.f = f ∧ w.f = f ∧ LegacyClean c f (.out x d) ∧ Seen c (.out x d)) ∧ ∀ v ∈ (k0.f.outs.filter (·.1 == Loc.out x d)).map (·.2), ∀ w, v.has ≠ .bad w) ?_ fun _ => ?_
    · refine (tri_forM (Z := fun v => ∀ w, v.has ≠ .bad w) fun a _ => ?_).weak (fun w hw => ⟨by rw [← hw.1]; exact hw.2.1, hw.2⟩) fun _ _ h => h
      split
      · exact tri_err
      · rename_i hb; exact tri_pure fun _ h => ⟨h, hb⟩
    · refine by_behind (tri_pure fun w hw => ⟨hw.1.2.1, fun k hk => ?_⟩)
      have hk := refs_of g2 k hk
      obtain ⟨⟨hk0, _, hcl, hsn⟩, hbad⟩ := hw
      have h1 := hcl (by simp) (by simp) (by simp)
      obtain ⟨a, h2, h3, h4⟩ := hc.outs x d _ (ht.hot _ hsn) hlies k hk
      refine ⟨a, ?_, h3, fun hh => h4 h1.1 (fun hold hnode => ?_) (hh.imp (fun hq => ⟨fun u w hu hw => ?_, hq⟩) id)⟩
      · rcases h2 with rfl | ⟨u, hu, ha⟩
        · exact loans_un.mpr (.inl (List.mem_singleton.mpr rfl))
        · refine loans_un.mpr (.inr ⟨u, ?_, ha⟩)
          rw [hk0]; exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hu, by simp⟩, rfl⟩
      · rcases h1.2 hold with h2 | h2
        · exact h2
        · exact absurd hnode (ht.outs x d _ (.inl hlies) h2 k hk)
      · exact hbad u (by rw [hk0]; exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hu, by simp⟩, rfl⟩) w hw
  intro H
  unfold inLoc at H ⊢
  cases e : q.loc with
  | var x =>
    refine tri_bind (tri_touch (· = f)) fun _ => tri_bind tri_looks_legacy' fun _ => ?_
    rw [e] at h1
    refine tri_bind tri_usable fun _ => by_vf fun v => tri_pure fun w hw => ?_
    obtain ⟨rfl, ⟨e, _⟩, hu⟩ := hw
    rw [e] at hu ⊢
    have := hc.vars x _ b h1.1 ho hl
    exact ⟨rfl, fun k hk => this.good (.inl hu) k (refs_of hg k hk)⟩
  | glob n =>
    refine tri_bind (tri_touch (· = f)) fun _ => tri_bind tri_looks_legacy_all fun _ => ?_
    rw [e] at h1
    have hlies : Lies g ρ st (.glob n) b.val := ⟨r0.o, b, ⟨h1.1, h1.2.1⟩, ho, hl, rfl⟩
    refine by_read (tri_pure fun w hw => ⟨hw.1, fun k hk => ?_⟩)
    have hk := refs_of hg k hk
    obtain ⟨a, ha, ht1⟩ := hb.globs n _ hlies k hk
    refine ⟨_, List.mem_map_of_mem ha, tells_far ht1, fun _ => ?_⟩
    have h1 := hw.2.1 (by simp) (by simp) (by simp)
    refine hc.stale (.glob n) _ n (.inl ⟨rfl, (hw.2.2.2 n rfl).imp id (ht.asks n)⟩) hlies (ht.hot _ hw.2.2.1) h1.1 k hk fun hold hnode => ?_
    rcases h1.2 hold with h2 | h2
    · exfalso
      obtain ⟨b', hb1, hb2⟩ := hnode
      have hN : (g.T k.o).node = true := (ht.typed.node _ _ hb1).mpr hb2
      have hs := hb.only n a ha
      obtain ⟨r1, _, _, g1, g2, _⟩ := ht1.1
      cases e : a.loc <;> rw [e] at hs g1 <;> try exact hs.elim
      · obtain ⟨g3, g4, _⟩ := g1; rw [← g2, g3, ht.globs _ g4] at hN; simp at hN
      · exact h2 a ha e
      · rw [← g2, ht.text _ g1.1] at hN; simp at hN
    · exact .inl ⟨rfl, h2⟩
  | out x d =>
    rw [e] at h1
    rcases h1 with h1 | ⟨hp, hf, hd, hh, hfirm⟩
    · have := H x d e h1; rw [e] at this; exact this
    refine tri_bind (tri_touch (· = f)) fun _ => tri_bind tri_looks_legacy' fun _ => ?_
    refine by_get fun k0 => tri_bind (Q := fun _ w => (k0.f = f ∧ w.f = f ∧ LegacyClean c f (.out x d) ∧ Seen c (.out x d)) ∧ ∀ v ∈ (k0.f.outs.filter (·.1 == Loc.out x d)).map (·.2), ∀ w, v.has ≠ .bad w) ?_ fun _ => ?_
    · refine (tri_forM (Z := fun v => ∀ w, v.has ≠ .bad w) fun a _ => ?_).weak (fun w hw => ⟨by rw [← hw.1]; exact hw.2.1, hw.2⟩) fun _ _ h => h
      split
      · exact tri_err
      · rename_i hb; exact tri_pure fun _ h => ⟨h, hb⟩
    · refine by_behind (tri_pure fun w hw => ⟨hw.1.2.1, fun k hk => ?_⟩)
      have hk := refs_of hg k hk
      have hcl := hw.1.2.2.1 (by simp) (by simp) (by simp)
      -- What lies in such a place leads to such a place.
      have fin : (∃ L : List Loan, ∃ a ∈ L, Still a.loc ∧ InT c hp a ∧ Tells g ρ a k) → There st k → ∃ a ∈ (k0.f.outs.filter (·.1 == Loc.out x d)).map (·.2) |>.foldl (fun l v => un l v.loans) [loan (.out x (min (d + 1) 3)) true], Tells g ρ a k ∧ (g.hot a.loc ∨ Firm g k → There st k) := by
        rintro ⟨_, a, _, h4, hon, h5⟩ h6
        obtain ⟨u, hu⟩ := sees k hk
        exact ⟨_, loans_un.mpr (.inl (List.mem_singleton.mpr rfl)), tells_out (l := loan (.out x (min (d + 1) 3)) true) (.inr ⟨a.loc, byOther_of (hb.far _ _ _ _ hf.firm hon) h5 h4, by omega, here_of_still h5 h4, firm_of_still h5 h4⟩) hu rfl (fun h => h), fun _ => h6⟩
      rcases here_cases hh with ⟨e, h4⟩ | ⟨e, h4⟩ | ⟨e, h4⟩
      · have hlies : Lies g ρ st (.glob r0.o) b.val := ⟨r0.o, b, ⟨rfl, h4⟩, ho, hl, rfl⟩
        obtain ⟨a, ha, ht1⟩ := hb.globs _ _ hlies k hk
        refine fin ⟨_, a, ha, hb.only _ a ha, by rw [e]; exact ha, ht1⟩ (hc.stale (.out x d) _ r0.o (.inr ⟨x, d, rfl, e ▸ hf.firm, hd⟩) hlies (ht.hot _ hw.1.2.2.2) hcl.1 k hk fun hold hnode => ?_)
        rcases hcl.2 hold with h2 | h2
        · exact .inr h2
        · exact absurd hnode (ht.outs x d _ (.inr ⟨x, d, _, rfl, e ▸ hf.firm, hlies⟩) h2 k hk)
      · rw [text h4] at hk; simp at hk
      · have h5 := (ht.typed.node _ _ ho).mp h4
        have hlies : Lies g ρ st .node b.val := ⟨r0.o, b, ⟨b, ho, h5⟩, ho, hl, rfl⟩
        obtain ⟨a, ha, ht1⟩ := hb.nodes _ hlies k hk
        exact fin ⟨_, a, ha, hb.onlyN a ha, by rw [e]; exact ha, ht1⟩ (hn h5 k hk)
  | node =>
    refine tri_bind (tri_touch (· = f)) fun _ => tri_bind tri_looks_legacy' fun _ => ?_
    rw [e] at h1
    refine by_read (tri_pure fun w hw => ⟨hw.1, fun k hk => ?_⟩)
    have hk := refs_of hg k hk
    have hb2 := (ht.typed.node _ _ ho).mp h1.1
    have hlies : Lies g ρ st .node b.val := ⟨r0.o, b, ⟨b, ho, hb2⟩, ho, hl, rfl⟩
    obtain ⟨a, ha, ht1⟩ := hb.nodes _ hlies k hk
    exact ⟨_, List.mem_map_of_mem ha, tells_far ht1, fun _ => hn hb2 k hk⟩
  | text =>
    refine tri_bind (tri_touch (· = f)) fun _ => tri_bind tri_looks_legacy' fun _ => ?_
    rw [e] at h1
    refine tri_pure fun w hw => ⟨hw.1, fun k hk => ?_⟩
    have hk := refs_of hg k hk
    rw [text h1.1] at hk; simp at hk
  | raw => rw [e] at h1; exact h1.elim
theorem tri_inLoc_f : Tri c (fun w => w.f = f) (inLoc l) fun _ w => w.f = f ∧ Seen c l := by
  unfold inLoc
  refine tri_bind (tri_touch (· = f)) fun _ => tri_bind (tri_looks'.post fun _ _ h => (⟨h.1, h.2.2⟩ : _ ∧ _)) fun _ => ?_
  cases l with
  | var x => exact by_seq (tri_usable.post fun _ _ h => h.1) fun _ => by_vf fun v => tri_pure fun w hw => hw.2
  | glob n => exact by_read (tri_pure fun w hw => hw)
  | out x d =>
    refine by_get fun k0 => by_seq ((tri_forM (Z := fun _ => True) fun a _ => ?_).post fun _ _ h => h.1) fun _ => by_behind (tri_pure fun w hw => hw.2)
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
  loan : ∃ l ∈ r.at_, Way g ρ l bare a.o a.way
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
    have hv := (hc.vars x o b h1 h2 h3).full hu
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
    (hv : tyAt g.S.D (g.T a.o).ty a.way = some v) (hx : OneStep g.S.D b v x y) (hu : tySel g.S.D v y = some u) : Found' g ρ st' a' (r.on x u) u false := by
  obtain ⟨l, h1, h2⟩ := h.loan
  refine ⟨hh, rfl, rfl, ⟨_, List.mem_map_of_mem h1, ?_⟩, ?_⟩
  · rw [hw.1, hw.2]; exact way_step h2 hv hx hu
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
/-- Nobody knows whether anything is there: but then this function would have told that it asks for it, and it does not. -/
def Doomed (g : Call) (r : Found) : Prop := ∃ l ∈ r.at_, ¬ g.hot l.loc
/-- Both have gone on, or the program stopped. -/
def Both (g : Call) (ρ : Env) (st : St) (a : Base.At) (s : Step) (r : Found) (u : Ty) (b : Bool) : Prop :=
  Doomed g r ∨ ∀ rest, Goes st ρ false a (s :: rest) rest fun a' st' => FoundZ g ρ st' a' r u b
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
    · exact tri_bind (tri_mapM (Z := fun _ _ => True) fun l _ => by_seq (tri_inLoc_f.post fun _ _ h => h.1) fun m => tri_pure fun w hw => ⟨hw, trivial⟩) fun ms => tri_pure fun w hw => hw.1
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
      refine tri_pure fun w hw => ⟨hw, .inr fun rest => ?_⟩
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
      exact (goes_part h.here hs).mono fun a' st' h1 h2 => .inl <| found_on h h1 (by rw [h2.1]; exact ⟨rfl, rfl⟩) h2.2 (here_ty h.here) (by simp [OneStep, Stp]) hu
  | elem i =>
    have hn : i ≠ .near := by rintro rfl; cases b <;> simp [stepTy] at hs
    have fin : Tri c (fun w => w.f = f) (idx i >>= fun _ => pure (r.on (Ty.elem_ c.D r.bare r.ty).1 (Ty.elem_ c.D r.bare r.ty).2)) fun r' w => w.f = f ∧ Both g ρ st a (.elem i) r' u b' := by
      refine tri_bind (tri_idx ht hc (hi i rfl)) fun _ => tri_pure fun w hw => ⟨hw.1, .inr fun rest => ?_⟩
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
        · exact .inl <| found_on h h1 ⟨rfl, rfl⟩ h3 (here_ty h.here) (by simp [OneStep, Stp, Ty.elem_]) rfl
        · exact .inl <| found_on h h1 ⟨rfl, rfl⟩ h3 (here_ty h.here) (by simp [OneStep, Stp, Ty.elem_, cellOf]) rfl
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
      have fin : ∀ w : W, w.f = f → (raw = none → names = true) → w.f = f ∧ Both g ρ st a (.in_ i n raw) (r.on (.in_ (if raw.isSome then 0 else match r.ty with | .enum i _ => i + 1 | _ => 0) i n) (Ty.of_ c.D i n r.ty)) u' false := by
        refine fun w hw hr => ⟨hw, .inr fun rest => ?_⟩
        refine (goes_in h.here hs fun e => hk i n (by rw [e]) (hr e)).mono fun a' st' h1 h2 => ?_
        rw [e, h.ty]
        exact .inl <| found_on h h1 (by rw [h2.1]; exact ⟨rfl, rfl⟩) h2.2 (here_ty h.here) (by simp [OneStep, Stp]) hu
      refine by_get fun k => tri_ite (fun _ => tri_bind (Q := fun _ _ => False) tri_err fun _ => tri_pure fun w hw => hw.elim) fun hn => tri_pure fun w hw => fin w hw.2 fun hr => ?_
      · subst hr; revert hn; cases names <;> simp
  | to =>
    cases b with
    | true => simp [stepTy] at hs
    | false =>
      obtain ⟨v, hv, hz⟩ := goes_to ht.typed h.here hs
      obtain ⟨b0, h1, h2, h3⟩ := read_get hv
      have hz : (∀ r' : Found, Both g ρ st a .to r' u b') ∨ ∃ rf, refs v = [rf] ∧ _ := hz.imp (fun ⟨since, h4, h5⟩ r' => .inr fun rest => .inr ⟨_, st, Same.rfl_, h4 _ _ _, .inr ⟨h5, rfl, rfl, rfl⟩⟩) id
      rcases hz with hz | ⟨rf, href, hkn, hgo⟩
      · have q := step_f' (c := c) (f := f) (p := p) (names := names) (k := k) (r := r) (s := .to) hz
        exact ⟨q.mono, q.spec⟩
      have hd : deref r.ty = some (u, b') := by rw [h.ty]; revert hs; cases t <;> simp [stepTy, deref, tySel]
      rw [hd]
      dsimp only
      refine tri_bind (tri_mapM (Z := fun l m => Way g ρ l false a.o a.way → ∃ m' ∈ m, Tells g ρ m' rf ∧ (g.hot m'.loc ∨ Firm g rf → There st rf)) fun l _ => ?_) fun ms => ?_
      · by_cases hl : Way g ρ l false a.o a.way
        · exact tri_bind (tri_inLoc ht hb hc ⟨l, rfl, hl⟩ h1 h2 h3 (h.good b0 h1)) fun m => tri_pure fun w hw => ⟨hw.1, fun _ => hw.2 rf (by rw [href]; simp)⟩
        · exact by_seq (tri_inLoc_f.post fun _ _ h => h.1) fun m => tri_pure fun w hw => ⟨hw, fun e => absurd e hl⟩
      · refine tri_pure fun w hw => ⟨hw.1, ?_⟩
        obtain ⟨l0, hl0, hi0⟩ := h.loan
        obtain ⟨m, hm, h4⟩ := hw.2 l0 hl0
        obtain ⟨m', hm', htl, hth⟩ := h4 hi0
        have hfold : m' ∈ ms.foldl un [] := mem_uns.mpr (.inr ⟨m, hm, hm'⟩)
        have hloc : (∀ t', t ≠ .ref t') → ((g.T rf.o).text = true → u = Ty.u8 ∧ Ty.mut_ t = false) → ∀ far, (({ m' with far := far } : Loan).loc != .text || Ty.isU8 u && !Ty.mut_ t) = true := by
          intro _ htext far
          by_cases e : m'.loc = .text
          · obtain ⟨r1, _, _, g1, g2, _⟩ := htl.1; rw [e] at g1
            obtain ⟨rfl, h7⟩ := htext (by rw [← g2]; exact g1.1)
            rw [h7, e]; rfl
          · simp [e]
        by_cases hhot : g.hot m'.loc ∨ Firm g rf
        case neg =>
          -- Nobody has asked for it.
          rw [not_or] at hhot
          have hnr : ∀ t', t ≠ .ref t' := by
            rintro t' rfl
            obtain ⟨h5, h6, h7⟩ := hkn ⟨t', rfl⟩
            exact hhot.2 ⟨.inr (.inr h5), plain_nil h6 h7⟩
          have hf : Ty.isRef t = false := by cases t <;> first | rfl | exact absurd rfl (hnr _)
          have hnt : ∀ far, (({ m' with far := far } : Loan).loc != .text || Ty.isU8 u && !Ty.mut_ t) = true := by
            intro far
            have : m'.loc ≠ .text := fun e => hhot.2 (firm_of_still htl (by rw [e]; trivial))
            simp [this]
          left
          rw [h.ty, hf]
          simp only [Bool.false_eq_true, ite_false]
          generalize cares c p k t = own
          cases own with
          | true => exact ⟨m', List.mem_filter.mpr ⟨hfold, hnt m'.far⟩, hhot.1⟩
          | false => exact ⟨{ m' with far := true }, List.mem_filter.mpr ⟨List.mem_map_of_mem hfold, hnt true⟩, hhot.1⟩
        have hth := hth hhot
        refine .inr fun rest => ?_
        obtain ⟨since, hat, hh, hsl, hkind⟩ := hgo (hth rf .here)
        refine .inr ⟨_, st, Same.rfl_, hat _ _ _, .inl ⟨hh, rfl, rfl, ?_, ?_⟩⟩
        · have hu : ∀ {L : List Loan} {q : Loan}, q ∈ L → Way g ρ q b' rf.o rf.way → ∃ l ∈ L, Way g ρ l b' rf.o rf.way := fun a b => ⟨_, a, b⟩
          rw [h.ty]
          rcases hkind with ⟨hnode, hway, t', rfl⟩ | ⟨hnot, htext⟩
          · have hisn := hnode
            have hq : ∀ q : Bool, loan .node true ∈ (if q = true then [loan .raw true, loan .node true] else [loan .node true]) := by intro q; cases q <;> simp
            have hs : b' = false := by simp only [stepTy, Option.some.injEq, Prod.mk.injEq] at hs; exact hs.2.symm
            subst hs
            exact hu (q := loan .node true) (hq _) ⟨⟨rf.o, [], false, none, 0, false⟩, _, [], ⟨hisn, plain_nil rfl rfl⟩, rfl, hway, by simp, ⟨_, rfl, rfl⟩, by cases (g.T rf.o).ty <;> simp [Along, endOf, loan]⟩
          · have hf : Ty.isRef t = false := by cases t <;> first | rfl | exact absurd rfl (hnot _)
            have hloc := hloc hnot htext
            rw [hf]
            have hal : Way g ρ m' b' rf.o rf.way := by rw [← hsl]; exact htl.1
            simp only [Bool.false_eq_true, if_false]
            generalize cares c p k t = own
            cases own with
            | true => exact hu (List.mem_filter.mpr ⟨hfold, hloc m'.far⟩) hal
            | false => exact hu (List.mem_filter.mpr ⟨List.mem_map_of_mem hfold, hloc true⟩) hal
        · intro b1 hb1 hn1 k hk k' hk'
          have : ∀ k1, Reach st k k1 → Reach st rf k1 := by
            intro k1 h5
            induction h5 with
            | here => exact .on .here hb1 hn1 hk
            | on _ h6 h7 h8 ih => exact .on ih h6 h7 h8
          exact hth k' (this k' hk')
theorem Same.typ (h : Same st st') (ht : Typ c g ρ st) : Typ c g ρ st' := by
  exact ⟨ht.mine, ht.inner, ht.hot, ht.asks, ht.D, h.typed ht.typed, ht.vars, by simp only [h.objs]; exact ht.full, by simp only [h.objs]; exact ht.first, ht.globTy, ht.rooms, ht.text, ht.globs, by simp only [h.lies', OfNode, h.objs]; exact ht.outs⟩
theorem Same.tab (h : Same st st') (ht : Tab c g ρ st) : Tab c g ρ st' := by
  have hl : ∀ l v, Lies g ρ st' l v ↔ Lies g ρ st l v := by intro l v; exact h.lies
  exact ⟨by simp only [hl]; exact ht.globs, by simp only [hl]; exact ht.nodes, ht.only, ht.onlyN, ht.far⟩
/-- There is no element where nothing is. -/
theorem step_zero {names : Bool} (ht : Typ c g ρ st) (hc : Cov g ρ st f) (h : Zero a) (hs : stepTy g.S.D (t, true) s = some (u, b')) (hi : ∀ i, s = .elem i → okIdx c i) :
    Tri c (fun w => w.f = f) (stepOn p names k r s) fun r' w => w.f = f ∧ Both g ρ st a s r' u b' := by
  obtain ⟨i, rfl⟩ : ∃ i, s = .elem i := by cases s <;> first | exact ⟨_, rfl⟩ | simp [stepTy] at hs
  obtain ⟨b0, h1, h2⟩ := ht.first
  obtain ⟨o, w, s, since⟩ := a
  obtain ⟨rfl, rfl, rfl⟩ := h
  have hr : st.read ⟨0, [], some (0, 0), since⟩ = .ok b0.val := by simp [St.read, St.obj, h1, h2, bind, Got.bind, Val.get]
  have fin : ∀ r', IdxOk st ρ i → Both g ρ st ⟨0, [], some (0, 0), since⟩ (.elem i) r' u b' := by
    intro r' hi'; right; intro rest; left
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
/-- Who asks for it at the end tells that. -/
theorem step_doom {names : Bool} (ht : Typ c g ρ st) (h : Doomed g r) : Tri c (fun w => w.f = f) (stepOn p names k r s) fun r' w => w.f = f ∧ Doomed g r' := by
  obtain ⟨l, h1, h2⟩ := h
  have on : ∀ x t, Doomed g (r.on x t) := fun x t => ⟨_, List.mem_map_of_mem h1, h2⟩
  unfold stepOn
  refine by_read ?_
  cases s with
  | part n => exact tri_pure fun _ h => ⟨h, on _ _⟩
  | elem i =>
    cases i <;> first
      | exact by_seq idx_f fun _ => tri_pure fun _ h => ⟨h, on _ _⟩
      | (refine tri_pure fun _ h => ⟨h, _, List.mem_map_of_mem h1, ?_⟩; split <;> exact h2)
  | in_ i n raw => exact by_get fun k => tri_ite (fun _ => tri_bind (Q := fun _ _ => False) tri_err fun _ => tri_pure fun w hw => hw.elim) fun _ => tri_pure fun _ h => ⟨h.2, on _ _⟩
  | to =>
    dsimp only
    split
    · exact tri_bind (Q := fun _ _ => False) tri_err fun _ => tri_pure fun w hw => hw.elim
    · refine tri_bind (tri_mapM (Z := fun l _ => Seen c l.loc) fun l _ => tri_bind (tri_inLoc_f (f := f)) fun m => tri_pure fun w hw => hw) fun ms => tri_pure fun w hw => ?_
      obtain ⟨_, _, h3⟩ := hw.2 l h1
      exact absurd (ht.hot _ h3) h2
theorem steps_doom {names : Bool} (ht : Typ c g ρ st) (h : Doomed g r) : Tri c (fun w => w.f = f) (stepsOn p names k r l) fun r' w => w.f = f ∧ Doomed g r' := by
  induction l generalizing k r with
  | nil => exact tri_pure fun _ hw => ⟨hw, h⟩
  | cons s l ih => exact tri_bind (step_doom ht h) fun r1 => tri_pull steps_f fun h => ih h
theorem steps_on (hb : Tab c g ρ st) (ht : Typ c g ρ st) (hc : Cov g ρ st f) (h : FoundZ g ρ st a r t b) (hs : wayTy g.S.D (t, b) l = some (u, b'))
    (hi : ∀ i, .elem i ∈ l → okIdx c i) :
    Tri c (fun w => w.f = f) (stepsOn p false k r l) fun r' w => w.f = f ∧ (Doomed g r' ∨ st.at_ ρ false a l = .stop ∨ ∃ a' st', Same st st' ∧ st.at_ ρ false a l = .ok (a', st') ∧ FoundZ g ρ st' a' r' u b') := by
  induction l generalizing k r t b a st with
  | nil =>
    simp only [wayTy, Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
    exact tri_pure fun w hw => ⟨hw, .inr (.inr ⟨a, st, Same.rfl_, rfl, h⟩)⟩
  | cons s l ih =>
    simp only [wayTy, Option.bind_eq_some_iff] at hs
    obtain ⟨⟨t1, b1⟩, h1, h2⟩ := hs
    refine tri_bind (step_onZ ht hb hc h h1 (fun i e => hi i (by rw [e]; exact List.mem_cons_self ..)) (by simp)) fun r1 => tri_pull steps_f fun hg => ?_
    rcases hg with hg | hg
    · exact (steps_doom ht hg).post fun _ w hw => ⟨hw.1, .inl hw.2⟩
    rcases hg l with e | ⟨a1, st1, hst, e, h3⟩
    · exact steps_f.post fun _ w hw => ⟨hw, .inr (.inl e)⟩
    · refine (ih (hst.tab hb) (hst.typ ht) (hst.cov hc) h3 h2 fun i e => hi i (List.mem_cons_of_mem _ e)).post fun r2 w hw => ⟨hw.1, ?_⟩
      rw [e]
      rcases hw.2 with e2 | e2 | ⟨a2, st2, h4, h5, h6⟩
      · exact .inl e2
      · exact .inr (.inl e2)
      · exact .inr (.inr ⟨a2, st2, hst.trans h4, h5, h6⟩)
/-- The place is there: its root is one of the variables, or a global one. -/
def Rooted (g : Call) (ρ : Env) : Root → Prop | .var x => ∃ o, ρ.lookup x = some o | .glob n => 0 < n ∧ n < g.globs
/-- **The judge finds a place where the machine finds it**, and there is something of its type; or the program stops. -/
def Finds (g : Call) (ρ : Env) (st : St) (p : Place) (r : Found) (t : Ty) (b : Bool) : Prop :=
  st.place ρ p = .stop ∨ ∃ a st', Same st st' ∧ st.place ρ p = .ok (a, st') ∧ FoundZ g ρ st' a r t b
theorem begun_f : Tri c (fun w => w.f = f) (begun p) fun _ w => w.f = f := by
  unfold begun; split
  · exact tri_ite (fun _ => tri_pure fun _ h => h) fun _ => tri_usable.post fun _ _ h => h.1
  · exact tri_pure fun _ h => h
theorem forM_touch {l : List Loan} : Tri c (fun w => w.f = f) (l.forM fun a => touch a.loc) fun _ w => w.f = f ∧ ∀ a ∈ l, Seen c a.loc :=
  tri_forM fun a _ => tri_touch (· = f)
theorem find_f {names : Bool} : Tri c (fun w => w.f = f) (find p names) fun _ w => w.f = f := by
  unfold find
  exact by_seq begun_f fun _ => by_read (by_seq steps_f fun r => by_seq (forM_touch.post fun _ _ h => h.1) fun _ => tri_pure fun _ h => h)
theorem tri_find (hb : Tab c g ρ st) (ht : Typ c g ρ st) (hc : Cov g ρ st f) (hr : Rooted g ρ p.root) (hs : wayTy g.S.D (rootTy c p.root, false) p.way = some (t, b))
    (hi : ∀ i, .elem i ∈ p.way → okIdx c i) (hu : ∀ x, p.root = .var x → (f.vs.getD x {}).has = .full) :
    Tri c (fun w => w.f = f) (find p) fun r w => w.f = f ∧ Finds g ρ st p r t b := by
  have main : ∀ o, st.place ρ p = st.at_ ρ false { o := o } p.way → Is g ρ st (rootLoc p.root) o → (∃ b0, st.objs[o]? = some b0 ∧ b0.live = true ∧ b0.val ≠ .none) → (g.T o).ty = rootTy c p.root → (g.T o).node = false →
      Tri c (fun w => w.f = f) (stepsOn p false 0 { at_ := [{ loc := rootLoc p.root, w := true }], ty := rootTy c p.root, via := [rootLoc p.root] } p.way >>= fun r => (r.at_.forM fun a => touch a.loc) >>= fun _ => pure r) fun r w => w.f = f ∧ Finds g ρ st p r t b := by
    intro o h0 h1 ⟨b0, h2, h3, h4⟩ h5 h6
    have hh : Found' g ρ st { o := o } { at_ := [{ loc := rootLoc p.root, w := true }], ty := rootTy c p.root, via := [rootLoc p.root] } (rootTy c p.root) false := by
      refine ⟨⟨b0.val, by simp [St.read, St.obj, h2, h3, bind, Got.bind, Val.get], h4, congrArg some h5, ?_⟩, rfl, rfl, ⟨_, List.mem_singleton.mpr rfl, ⟨o, [], false, none, 0, false⟩, _, [], ?_, rfl, rfl, by simp, ⟨_, rfl, rfl⟩, ?_⟩, ?_⟩
      · rcases ht.typed.fits o b0 h2 with e | e
        · exact absurd e h4
        · rw [h5] at e; exact e
      · obtain ⟨root, way⟩ := p; cases root
        · exact ⟨h1, rfl, rfl⟩
        · exact ⟨h1.1, h1.2, rfl, rfl⟩
      · show ([] : List S) = endOf _ _ _; cases (g.T o).ty <;> simp [endOf]
      · intro b1 hb1 hn; have := (ht.typed.node _ _ hb1).mpr hn; rw [h6] at this; simp at this
    refine tri_bind (steps_on hb ht hc (.inl hh) hs hi) fun r => tri_bind (Q := fun _ w => w.f = f ∧ _) (tri_pull (Q0 := fun _ w => w.f = f) (forM_touch.post fun _ _ h => h.1) fun h => forM_touch.post fun _ _ h' => ⟨h'.1, h.resolve_left fun ⟨l, h1, h2⟩ => h2 (ht.hot _ (h'.2 l h1))⟩) fun _ => tri_pure fun w hw => ⟨hw.1, ?_⟩
    unfold Finds; rw [h0]; exact hw.2
  refine by_seq begun_f fun _ => by_read ?_
  obtain ⟨root, way⟩ := p
  cases root with
  | var x =>
    obtain ⟨o, b0, h1, h2, h3⟩ := hc.there x (hu x rfl)
    exact main o (by simp [St.place, Env.obj, h1, bind, Got.bind]) h1 ⟨b0, h2, h3, (hc.vars x o b0 h1 h2 h3).full (hu x rfl)⟩ (ht.vars x o h1).1 (ht.vars x o h1).2
  | glob n =>
    obtain ⟨b0, h2, h3, h4⟩ := ht.full n hr.2
    exact main n rfl ⟨rfl, hr.2⟩ ⟨b0, h2, h3, h4⟩ (ht.globTy n hr.1 hr.2) (ht.globs n hr.2)
end Ku.Cover
