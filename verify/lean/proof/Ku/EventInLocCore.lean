import Ku.EventTypCore
namespace Ku.Cover
open Ku.Base Ku.Judge
set_option autoImplicit true

/-- Reading the abstract origin of a reference establishes the loan
that describes it, without claiming that every reference in a value
is already live. In particular an out after reset is tracked by past;
its further references are checked at their actual use. This lemma
does not use Typ.outs. -/
theorem tri_inLoc_tells {c : Cx} {g : Call} {ρ : Env} {st : St}
    {f : Fact} {l : Loc} {o : Nat} {way : List Sel} {b : Obj} {v : Val}
    (ht : TypCore c g ρ st) (hb : Tab c g ρ st) (hc : Cov g ρ st f)
    (hw : ∃ q : Loan, q.loc = l ∧ Way g ρ q false o way)
    (ho : st.objs[o]? = some b) (hl : b.live = true)
    (hg : b.val.get way = .ok v) :
    Tri c (fun w => w.f = f) (inLoc l) fun r w =>
      w.f = f ∧ ∀ k ∈ refs v, ∃ a ∈ r.1, Tells g ρ a k := by
  obtain ⟨q,rfl,hw⟩ := hw
  have text : (g.T o).text = true → refs b.val = [] := by
    intro hi
    rcases ht.typed.fits o b ho with e | e
    · rw [e]; rfl
    · obtain ⟨_, h9⟩ := ht.typed.text o b ho hi
      rw [h9] at e; exact text_refs e
  have sees : ∀ k ∈ refs b.val, ∃ u, Sees g.S.D (g.T k.o).ty k u := by
    intro k hk
    rcases ht.typed.fits o b ho with e | e
    · rw [e] at hk; simp [refs] at hk
    · exact refs_sees e hk
  obtain ⟨r0,t0,r,h1,h2,h3,_⟩ := hw
  subst h2
  suffices H : (∀ x d, q.loc = .out x d → g.outs x d r0 →
      Tri c (fun w => w.f = f) (inLoc q.loc) fun r w =>
        w.f = f ∧ ∀ k ∈ refs v, ∃ a ∈ r.1, Tells g ρ a k) →
      Tri c (fun w => w.f = f) (inLoc q.loc) fun r w =>
        w.f = f ∧ ∀ k ∈ refs v, ∃ a ∈ r.1, Tells g ρ a k by
    refine H fun x d e h1 => ?_
    rw [e]
    have : ∃ v0, b.val.get r0.way = .ok v0 ∧ v0.get r = .ok v := by
      rw [h3,get_app] at hg; exact Got.bind_ok hg
    obtain ⟨v0,g1,g2⟩ := this
    have hlies : Lies g ρ st (.out x d) v0 := ⟨r0,b,h1,ho,hl,g1⟩
    unfold inLoc
    refine tri_bind (tri_touch (· = f)) fun _ => tri_bind tri_looks' fun _ => ?_
    refine by_get fun k0 => tri_bind
      (Q := fun _ w => k0.f = f ∧ w.f = f ∧ Seen c (.out x d))
      ?_ fun _ => ?_
    · refine (tri_forM (Z := fun _ => True) fun a _ => ?_).weak
        (fun w hw => ⟨by rw [← hw.1]; exact hw.2.1,hw.2.1,hw.2.2.2⟩) fun _ _ h => h.1
      split
      · exact tri_err
      · exact tri_pure fun _ h => ⟨h,trivial⟩
    · refine by_behind (tri_pure fun w hw => ⟨hw.2.1,fun k hk => ?_⟩)
      have hk := refs_of g2 k hk
      obtain ⟨a,ha,htell,_⟩ := hc.outs x d _ (ht.hot _ hw.2.2) hlies k hk
      refine ⟨a,?_,htell⟩
      rcases ha with rfl | ⟨u,hu,ha⟩
      · exact loans_un.mpr (.inl (List.mem_singleton.mpr rfl))
      · refine loans_un.mpr (.inr ⟨u,?_,ha⟩)
        rw [hw.1]; exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨hu,by simp⟩,rfl⟩
  intro H
  unfold inLoc at H ⊢
  cases e : q.loc with
  | var x =>
    refine tri_bind (tri_touch (· = f)) fun _ => tri_bind tri_looks' fun _ => ?_
    rw [e] at h1
    refine tri_bind tri_usable fun _ => by_vf fun A => tri_pure fun w hw => ?_
    obtain ⟨rfl,⟨e,_⟩,hu⟩ := hw
    rw [e] at hu ⊢
    have hval := hc.vars x _ b h1.1 ho hl
    exact ⟨rfl,fun k hk => let ⟨a,ha,ht,_⟩ := hval.good (.inl hu) k (refs_of hg k hk); ⟨a,ha,ht⟩⟩
  | glob n =>
    refine tri_bind (tri_touch (· = f)) fun _ => tri_bind tri_looks' fun _ => ?_
    rw [e] at h1
    have hlies : Lies g ρ st (.glob n) b.val := ⟨r0.o,b,⟨h1.1,h1.2.1⟩,ho,hl,rfl⟩
    refine by_read (tri_pure fun w hw => ⟨hw.1,fun k hk => ?_⟩)
    obtain ⟨a,ha,htell⟩ := hb.globs n _ hlies k (refs_of hg k hk)
    exact ⟨_,List.mem_map_of_mem ha,tells_far htell⟩
  | out x d =>
    rw [e] at h1
    rcases h1 with h1 | ⟨hf,hd,hfirm⟩
    · have this := H x d e h1
      rw [e] at this
      exact this
    refine tri_bind (tri_touch (· = f)) fun _ => tri_bind tri_looks' fun _ => ?_
    refine by_get fun k0 => tri_bind
      (Q := fun _ w => k0.f = f ∧ w.f = f ∧ Seen c (.out x d))
      ?_ fun _ => ?_
    · refine (tri_forM (Z := fun _ => True) fun a _ => ?_).weak
        (fun w hw => ⟨by rw [← hw.1]; exact hw.2.1,hw.2.1,hw.2.2.2⟩) fun _ _ h => h.1
      split
      · exact tri_err
      · exact tri_pure fun _ h => ⟨h,trivial⟩
    · refine by_behind (tri_pure fun w hw => ⟨hw.2.1,fun k hk => ?_⟩)
      have hk := refs_of hg k hk
      have fin : (∃ a : Loan, Still a.loc ∧ Tells g ρ a k) →
          ∃ a ∈ (k0.f.outs.filter (·.1 == Loc.out x d)).map (·.2)
            |>.foldl (fun l v => un l v.loans) [loan (.out x (min (d+1) 3)) true],
          Tells g ρ a k := by
        rintro ⟨a,hs,htell⟩
        obtain ⟨u,hu⟩ := sees k hk
        exact ⟨_,loans_un.mpr (.inl (List.mem_singleton.mpr rfl)),
          tells_out (l := loan (.out x (min (d+1) 3)) true)
            (.inr ⟨hf,by omega,firm_of_still htell hs⟩) hu rfl (fun h => h)⟩
      rcases hfirm.1 with h4 | h4 | h4
      · have hlies : Lies g ρ st (.glob r0.o) b.val := ⟨r0.o,b,⟨rfl,h4⟩,ho,hl,rfl⟩
        obtain ⟨a,ha,htell⟩ := hb.globs _ _ hlies k hk
        exact fin ⟨a,hb.only _ a ha,htell⟩
      · rw [text h4] at hk; simp at hk
      · have h5 := (ht.typed.node _ _ ho).mp h4
        have hlies : Lies g ρ st .node b.val := ⟨r0.o,b,⟨b,ho,h5⟩,ho,hl,rfl⟩
        obtain ⟨a,ha,htell⟩ := hb.nodes _ hlies k hk
        exact fin ⟨a,hb.onlyN a ha,htell⟩
  | node =>
    refine tri_bind (tri_touch (· = f)) fun _ => tri_bind tri_looks' fun _ => ?_
    rw [e] at h1
    refine by_read (tri_pure fun w hw => ⟨hw.1, fun k hk => ?_⟩)
    have h2 := (ht.typed.node _ _ ho).mp h1.1
    have hlies : Lies g ρ st .node b.val := ⟨r0.o,b,⟨b,ho,h2⟩,ho,hl,rfl⟩
    obtain ⟨a,ha,htell⟩ := hb.nodes _ hlies k (refs_of hg k hk)
    exact ⟨_,List.mem_map_of_mem ha,tells_far htell⟩
  | text =>
    refine tri_bind (tri_touch (· = f)) fun _ => tri_bind tri_looks' fun _ => ?_
    rw [e] at h1
    refine tri_pure fun w hw => ⟨hw.1,fun k hk => ?_⟩
    have hk := refs_of hg k hk
    rw [text h1.1] at hk; simp at hk
  | raw => rw [e] at h1; exact h1.elim

/-- The same inLoc action produces the new read-side condition and
the origin is declared as touched. -/
theorem tri_inLoc_clean {c : Cx} {f : Fact} {l : Loc} :
    Tri c (fun w => w.f = f) (inLoc l) fun _ w =>
      w.f = f ∧ Clean c f l ∧ Seen c l := by
  unfold inLoc
  refine tri_bind (tri_touch (· = f)) fun _ => tri_bind tri_looks' fun _ => ?_
  cases l with
  | var x =>
    exact by_seq (tri_usable.post fun _ _ h => h.1) fun _ =>
      by_vf fun _ => tri_pure fun _ hw => hw.2
  | glob n => exact by_read (tri_pure fun _ h => h)
  | out x d =>
    refine by_get fun k0 => by_seq
      ((tri_forM (Z := fun _ => True) fun a _ => ?_).post fun _ _ h => h.1) fun _ =>
      by_behind (tri_pure fun _ hw => hw.2)
    split
    · exact tri_err
    · exact tri_pure fun _ h => ⟨h,trivial⟩
  | node => exact by_read (tri_pure fun _ h => h)
  | text => exact tri_pure fun _ h => h
  | raw => exact tri_pure fun _ h => h

theorem tri_inLoc_core {c : Cx} {g : Call} {ρ : Env} {st : St}
    {f : Fact} {l : Loc} {o : Nat} {way : List Sel} {b : Obj} {v : Val}
    (ht : TypCore c g ρ st) (hb : Tab c g ρ st) (hc : Cov g ρ st f)
    (hw : ∃ q : Loan, q.loc = l ∧ Way g ρ q false o way)
    (ho : st.objs[o]? = some b) (hl : b.live = true)
    (hg : b.val.get way = .ok v) :
    Tri c (fun w => w.f = f) (inLoc l) fun r w =>
      w.f = f ∧ Clean c f l ∧ Seen c l ∧
      ∀ k ∈ refs v, ∃ a ∈ r.1, Tells g ρ a k := by
  have a := tri_inLoc_tells ht hb hc hw ho hl hg
  have b := tri_inLoc_clean (c := c) (f := f) (l := l)
  exact ⟨a.mono,fun w h ok => ⟨(a.spec w h ok).1,(b.spec w h ok).2.1,
    (b.spec w h ok).2.2,(a.spec w h ok).2⟩⟩

/-- The actual inLoc also records the current origin, including the
case where the location itself was renewed. Clean alone would permit
renew without that recorded evidence. -/
theorem tri_looks_recorded {c : Cx} {f : Fact} {l : Loc} :
    Tri c (fun w => w.f = f) (looks l) fun _ w =>
      w.f = f ∧ PastRecorded c f l := by
  unfold looks
  rw [stales_split]
  -- The bind of stales is nested inside looks; preserve the recorded
  -- proposition through the subsequent static test and global needs.
  have h : Tri c (fun w => w.f = f) (passed l) (fun _ w =>
      w.f = f ∧ PastRecorded c f l) :=
    (tri_passed (· = f)).post fun _ w h => ⟨h.1,by rw [← h.1]; exact h.2⟩
  have h1 : Tri c (fun w => w.f = f) (passed l >>= fun _ => stalesCheck l)
      (fun _ w => w.f = f ∧ PastRecorded c f l) := by
    refine tri_bind h fun _ => tri_pull (tri_stales_check (c := c) (f := f) (l := l)) fun pr => ?_
    exact tri_stales_check.post fun _ _ h => ⟨h.1,pr⟩
  refine tri_bind h1 fun _ => ?_
  cases l with
  | glob n =>
    refine by_get fun k => ?_
    exact tri_ite (fun _ => tri_tell (fun _ => ⟨fun _ h => h,fun _ h => h,fun _ h => h,fun _ h => h,fun _ h => h⟩) fun w h _ => h.2) fun _ => tri_pure fun _ h => h.2
  | _ => exact tri_pure fun _ h => h

theorem tri_inLoc_recorded {c : Cx} {f : Fact} {l : Loc} :
    Tri c (fun w => w.f = f) (inLoc l) fun _ w =>
      w.f = f ∧ PastRecorded c f l := by
  unfold inLoc
  refine by_seq (tri_touch' (· = f)) fun _ => tri_bind tri_looks_recorded fun _ => ?_
  cases l with
  | var x =>
    exact by_seq (tri_usable.post fun _ _ h => h.1) fun _ =>
      by_vf fun _ => tri_pure fun _ hw => hw.2
  | glob n => exact by_read (tri_pure fun _ h => h)
  | out x d =>
    refine by_get fun k0 => by_seq
      ((tri_forM (Z := fun _ => True) fun a _ => ?_).post fun _ _ h => h.1) fun _ =>
      by_behind (tri_pure fun _ hw => hw.2)
    split
    · exact tri_err
    · exact tri_pure fun _ h => ⟨h,trivial⟩
  | node => exact by_read (tri_pure fun _ h => h)
  | text => exact tri_pure fun _ h => h
  | raw => exact tri_pure fun _ h => h

#print axioms tri_inLoc_recorded
#print axioms tri_looks_recorded
#print axioms tri_inLoc_core
#print axioms tri_inLoc_clean
#print axioms tri_inLoc_tells
end Ku.Cover
