import Ku.EventPastReach
namespace Ku.Cover
open Ku.Base Ku.Judge
set_option autoImplicit true

/-- The exact deferred requirement of Cov.outs/stale. The only
conditional case is an out whose current contents lead to a node after
reset. This is NOT assumed about a whole state or about all writes:
the next actual use, entry provenance, or renewal discharges it. -/
def OutRenewReady (st : St) (f : Fact) (l : Loc) (r : Ref) : Prop :=
  ∀ x d, l = .out x d → f.old = true → OfNode st r → l ∈ f.renew

theorem tri_inLoc_deferred (ht : TypCore c g ρ st) (hb : Tab c g ρ st) (hc : Cov g ρ st f) (hw : ∃ q : Loan, q.loc = l ∧ Way g ρ q false o way) (ho : st.objs[o]? = some b) (hl : b.live = true)
    (hg : b.val.get way = .ok v) (hn : b.arena.isSome = true → ∀ k ∈ refs b.val, There st k) :
    Tri c (fun w => w.f = f) (inLoc l) fun r w => w.f = f ∧ ∀ k ∈ refs v, ∃ a ∈ r.1, Tells g ρ a k ∧ (OutRenewReady st f l k → g.hot a.loc ∨ Firm g k → There st k) := by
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
  suffices H : (∀ x d, q.loc = .out x d → g.outs x d r0 → Tri c (fun w => w.f = f) (inLoc q.loc) fun r w => w.f = f ∧ ∀ k ∈ refs v, ∃ a ∈ r.1, Tells g ρ a k ∧ (OutRenewReady st f q.loc k → g.hot a.loc ∨ Firm g k → There st k)) →
      Tri c (fun w => w.f = f) (inLoc q.loc) fun r w => w.f = f ∧ ∀ k ∈ refs v, ∃ a ∈ r.1, Tells g ρ a k ∧ (OutRenewReady st f q.loc k → g.hot a.loc ∨ Firm g k → There st k) by
    refine H fun x d e h1 => ?_
    rw [e]
    have : ∃ v0, b.val.get r0.way = .ok v0 ∧ v0.get r = .ok v := by
      rw [h3, get_app] at hg; exact Got.bind_ok hg
    obtain ⟨v0, g1, g2⟩ := this
    have hlies : Lies g ρ st (.out x d) v0 := ⟨r0, b, h1, ho, hl, g1⟩
    unfold inLoc
    refine tri_bind (tri_touch (· = f)) fun _ => tri_bind tri_looks' fun _ => ?_
    refine by_get fun k0 => tri_bind (Q := fun _ w => (k0.f = f ∧ w.f = f ∧ Clean c f (.out x d) ∧ Seen c (.out x d)) ∧ ∀ v ∈ (k0.f.outs.filter (·.1 == Loc.out x d)).map (·.2), ∀ w, v.has ≠ .bad w) ?_ fun _ => ?_
    · refine (tri_forM (Z := fun v => ∀ w, v.has ≠ .bad w) fun a _ => ?_).weak (fun w hw => ⟨by rw [← hw.1]; exact hw.2.1, hw.2⟩) fun _ _ h => h
      split
      · exact tri_err
      · rename_i hb; exact tri_pure fun _ h => ⟨h, hb⟩
    · refine by_behind (tri_pure fun w hw => ⟨hw.1.2.1, fun k hk => ?_⟩)
      have hk := refs_of g2 k hk
      obtain ⟨⟨hk0, _, hcl, hsn⟩, hbad⟩ := hw
      have h1 := hcl (by simp) (by simp) (by simp)
      obtain ⟨a, h2, h3, h4⟩ := hc.outs x d _ (ht.hot _ hsn) hlies k hk
      refine ⟨a, ?_, h3, fun ready hh => h4 h1.1 (ready x d rfl) (hh.imp (fun hq => ⟨fun u w hu hw => ?_, hq⟩) id)⟩
      · rcases h2 with rfl | ⟨u, hu, ha⟩
        · exact loans_un.mpr (.inl (List.mem_singleton.mpr rfl))
        · refine loans_un.mpr (.inr ⟨u, ?_, ha⟩)
          rw [hk0]; exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hu, by simp⟩, rfl⟩
      · exact hbad u (by rw [hk0]; exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hu, by simp⟩, rfl⟩) w hw
  intro H
  unfold inLoc at H ⊢
  cases e : q.loc with
  | var x =>
    refine tri_bind (tri_touch (· = f)) fun _ => tri_bind tri_looks' fun _ => ?_
    rw [e] at h1
    refine tri_bind tri_usable fun _ => by_vf fun v => tri_pure fun w hw => ?_
    obtain ⟨rfl, ⟨e, _⟩, hu⟩ := hw
    rw [e] at hu ⊢
    have := hc.vars x _ b h1.1 ho hl
    exact ⟨rfl, fun k hk => let ⟨a,ha,ht,live⟩ := this.good (.inl hu) k (refs_of hg k hk); ⟨a,ha,ht,fun _ => live⟩⟩
  | glob n =>
    refine tri_bind (tri_touch (· = f)) fun _ => tri_bind tri_looks_all fun _ => ?_
    rw [e] at h1
    have hlies : Lies g ρ st (.glob n) b.val := ⟨r0.o, b, ⟨h1.1, h1.2.1⟩, ho, hl, rfl⟩
    refine by_read (tri_pure fun w hw => ⟨hw.1, fun k hk => ?_⟩)
    have hk := refs_of hg k hk
    obtain ⟨a, ha, ht1⟩ := hb.globs n _ hlies k hk
    refine ⟨_, List.mem_map_of_mem ha, tells_far ht1, fun _ _ => ?_⟩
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
    refine tri_bind (tri_touch (· = f)) fun _ => tri_bind tri_looks' fun _ => ?_
    refine by_get fun k0 => tri_bind (Q := fun _ w => (k0.f = f ∧ w.f = f ∧ Clean c f (.out x d) ∧ Seen c (.out x d)) ∧ ∀ v ∈ (k0.f.outs.filter (·.1 == Loc.out x d)).map (·.2), ∀ w, v.has ≠ .bad w) ?_ fun _ => ?_
    · refine (tri_forM (Z := fun v => ∀ w, v.has ≠ .bad w) fun a _ => ?_).weak (fun w hw => ⟨by rw [← hw.1]; exact hw.2.1, hw.2⟩) fun _ _ h => h
      split
      · exact tri_err
      · rename_i hb; exact tri_pure fun _ h => ⟨h, hb⟩
    · refine by_behind (tri_pure fun w hw => ⟨hw.1.2.1, fun k hk => ?_⟩)
      have hk := refs_of hg k hk
      have hcl := hw.1.2.2.1 (by simp) (by simp) (by simp)
      -- What lies in such a place leads to such a place.
      have fin : (∃ L : List Loan, ∃ a ∈ L, Still a.loc ∧ InT c hp a ∧ Tells g ρ a k) → (OutRenewReady st f (.out x d) k → There st k) → ∃ a ∈ (k0.f.outs.filter (·.1 == Loc.out x d)).map (·.2) |>.foldl (fun l v => un l v.loans) [loan (.out x (min (d + 1) 3)) true], Tells g ρ a k ∧ (OutRenewReady st f (.out x d) k → g.hot a.loc ∨ Firm g k → There st k) := by
        rintro ⟨_, a, _, h4, hon, h5⟩ h6
        obtain ⟨u, hu⟩ := sees k hk
        exact ⟨_, loans_un.mpr (.inl (List.mem_singleton.mpr rfl)), tells_out (l := loan (.out x (min (d + 1) 3)) true) (.inr ⟨a.loc, byOther_of (hb.far _ _ _ _ hf.firm hon) h5 h4, by omega, here_of_still h5 h4, firm_of_still h5 h4⟩) hu rfl (fun h => h), fun ready _ => h6 ready⟩
      rcases here_cases hh with ⟨e, h4⟩ | ⟨e, h4⟩ | ⟨e, h4⟩
      · have hlies : Lies g ρ st (.glob r0.o) b.val := ⟨r0.o, b, ⟨rfl, h4⟩, ho, hl, rfl⟩
        obtain ⟨a, ha, ht1⟩ := hb.globs _ _ hlies k hk
        refine fin ⟨_, a, ha, hb.only _ a ha, by rw [e]; exact ha, ht1⟩ (fun ready => hc.stale (.out x d) _ r0.o (.inr ⟨x, d, rfl, e ▸ hf.firm, hd⟩) hlies (ht.hot _ hw.1.2.2.2) hcl.1 k hk fun hold hnode => ?_)
        exact .inr (ready x d rfl hold hnode)
      · rw [text h4] at hk; simp at hk
      · have h5 := (ht.typed.node _ _ ho).mp h4
        have hlies : Lies g ρ st .node b.val := ⟨r0.o, b, ⟨b, ho, h5⟩, ho, hl, rfl⟩
        obtain ⟨a, ha, ht1⟩ := hb.nodes _ hlies k hk
        exact fin ⟨_, a, ha, hb.onlyN a ha, by rw [e]; exact ha, ht1⟩ (fun _ => hn h5 k hk)
  | node =>
    refine tri_bind (tri_touch (· = f)) fun _ => tri_bind tri_looks' fun _ => ?_
    rw [e] at h1
    refine by_read (tri_pure fun w hw => ⟨hw.1, fun k hk => ?_⟩)
    have hk := refs_of hg k hk
    have hb2 := (ht.typed.node _ _ ho).mp h1.1
    have hlies : Lies g ρ st .node b.val := ⟨r0.o, b, ⟨b, ho, hb2⟩, ho, hl, rfl⟩
    obtain ⟨a, ha, ht1⟩ := hb.nodes _ hlies k hk
    exact ⟨_, List.mem_map_of_mem ha, tells_far ht1, fun _ _ => hn hb2 k hk⟩
  | text =>
    refine tri_bind (tri_touch (· = f)) fun _ => tri_bind tri_looks' fun _ => ?_
    rw [e] at h1
    refine tri_pure fun w hw => ⟨hw.1, fun k hk => ?_⟩
    have hk := refs_of hg k hk
    rw [text h1.1] at hk; simp at hk
  | raw => rw [e] at h1; exact h1.elim

/-- No arena reset, or a fully renewed source, trivially discharges
the deferred condition. -/
theorem out_ready_before_reset {st : St} {f : Fact} {l : Loc} {r : Ref}
    (old : f.old = false) : OutRenewReady st f l r := by
  intro x d eq h _
  rw [old] at h
  contradiction

theorem out_ready_renewed {st : St} {f : Fact} {l : Loc} {r : Ref}
    (renew : l ∈ f.renew) : OutRenewReady st f l r :=
  fun _ _ _ _ _ => renew

/-- If the next loan really is the next incoming out and its path is
in the fixed entry map, the later actual use discharges the read
condition. For the precise d=2 exception, it proves renewal of the
source out1, rather than incorrectly requiring past membership. -/
theorem out_ready_direct_next {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact}
    {x d : Nat} {a : Loan} {r : Ref}
    (h : DirectOutWay g ρ x (min (d+1) 3) a r)
    (entry : EntryPast c g) (typed : Typed g.S g.T st)
    (used : PastRecorded c f a.loc) : OutRenewReady st f (.out x d) r := by
  intro y e eq old hn
  have hp := used old x (min (d+1) 3) h.1
  rcases hp with exempt | past
  · obtain ⟨hd,hr⟩ := exempt
    have h1 : d = 1 := by omega
    subst d
    exact hr
  · rw [h.1] at past
    exact (direct_out_nonnode h entry typed past hn).elim

end Ku.Cover
