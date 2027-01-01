import Ku.Fitted
/-! # A variable gets a value -/
namespace Ku.Cover
set_option autoImplicit true
open Ku.Base Ku.Judge
/-- What the marks and the numbers have to be for the rest to be so; each has a proof of its own. -/
def Aside (g : Call) (ρ : Env) (st : St) (f : Fact) : Prop := MarksOk g ρ st f ∧ ∃ ν, numOf ρ st ν ∧ Num.Holds f.nums ν
/-- `f'` is `f`, but that `y` has `A`, and for marks and numbers. -/
structure Got1 (y : Nat) (A : VF) (f f' : Fact) : Prop where
  vs : f'.vs = f.vs.setIfInBounds y A
  outs : f'.outs = f.outs
  rest : f'.stale = f.stale ∧ f'.old = f.old ∧ f'.renew = f.renew ∧ f'.fresh = f.fresh
  flags : ∀ p ∈ f'.flags, p ∈ f.flags ∧ p.1 ≠ y
  asked : f'.asked = none ∨ f'.asked = f.asked ∧ ∀ p l v, f.asked = some (p, l, v) → .var y ∉ v
theorem Got1.marks (h : Got1 y A f f') (m : List MF) : Got1 y A f { f' with marks := m } := ⟨h.vs, h.outs, h.rest, h.flags, h.asked⟩
theorem Got1.nums (h : Got1 y A f f') (m : Num.State) : Got1 y A f { f' with nums := m } := ⟨h.vs, h.outs, h.rest, h.flags, h.asked⟩
variable {c : Cx} {g : Call} {ρ : Env} {st st' : St} {f : Fact} {y o : Nat} {v : Val}
theorem tri_loses {F : Fact → Prop} (hF : ∀ f m, F f → F { f with nums := m }) : Tri c (fun w => F w.f) (loses y) fun _ w => F w.f := by
  unfold loses; exact by_read (tri_upd fun w h => hF _ _ h)
theorem tri_renames {F : Fact → Prop} (hF : ∀ f m, F f → F { f with marks := m }) : Tri c (fun w => F w.f) (renames m n) fun _ w => F w.f := by
  unfold renames; exact tri_upd fun w h => hF _ _ h
theorem tri_aged {F : Fact → Prop} (hF : ∀ f m, F f → F { f with marks := m }) : Tri c (fun w => F w.f) (aged l a b d) fun _ w => F w.f := by
  unfold aged
  refine by_read ?_
  have J : Tri c (fun w => F w.f) (upd fun f => { f with marks := f.marks.map (MF.aged l a b d) }) fun _ w => F w.f := tri_upd fun w h => hF _ _ h
  dsimp only
  split
  · cases l <;> first | exact J | exact tri_bind (Q := fun _ _ => False) tri_err fun _ => J.no
  · exact J
/-- What of `f` and what of the value is known when it is there. -/
structure Got2 (c : Cx) (g : Call) (ρ : Env) (st : St) (y : Nat) (v : Val) (t : Ty) (f f' : Fact) : Prop where
  mid : ∃ f1 A, Got1 y A f1 f' ∧ A.has = .full ∧ Said g ρ st v t A ∧
    ((f.vs.getD y {}).has = .none ∧ f1 = f ∨ Acted c { loc := .var y } (turns c.D t) f f1 ∧ Free c { loc := .var y } (turns c.D t) A.loans)
theorem tri_gets_f (hD : g.S.D = c.D) (hf : Fits g.S false g.T v (c.f.types.getD y .void)) (h : Said g ρ st v (c.f.types.getD y .void) G.v) (hh : G.v.has = .full) :
    Tri c (fun w => w.f = f) (gets y G) fun _ w => Got2 c g ρ st y v (c.f.types.getD y .void) f w.f := by
  unfold gets
  refine by_ty (tri_bind (fit_said hD hf h) fun G' => ?_)
  let P : W → Prop := fun w => (Said g ρ st v (c.f.types.getD y .void) G'.v ∧ G'.v.has = .full) ∧ ((f.vs.getD y {}).has = .none ∧ w.f = f ∨ Acted c { loc := .var y } (turns c.D (c.f.types.getD y .void)) f w.f ∧ Free c { loc := .var y } (turns c.D (c.f.types.getD y .void)) G'.v.loans)
  have m1 : ∀ f' m, Got2 c g ρ st y v (c.f.types.getD y .void) f f' → Got2 c g ρ st y v (c.f.types.getD y .void) f { f' with marks := m } := fun f' m ⟨f1, A, h1, h2⟩ => ⟨f1, A, h1.marks m, h2⟩
  have m2 : ∀ f' m, Got2 c g ρ st y v (c.f.types.getD y .void) f f' → Got2 c g ρ st y v (c.f.types.getD y .void) f { f' with nums := m } := fun f' m ⟨f1, A, h1, h2⟩ => ⟨f1, A, h1.nums m, h2⟩
  refine tri_bind (Q := fun _ w => P w) ?_ fun _ => ?_
  · unfold clears
    refine by_vf fun was => ?_
    refine tri_ite (fun hw => ?_) fun hw => tri_pure fun w hp => ⟨⟨hp.2.2.1, hp.2.2.2.1.trans hh⟩, .inl ⟨?_, hp.2.1⟩⟩
    · have wr : Tri c (fun w => w.f = f ∧ Said g ρ st v (c.f.types.getD y .void) G'.v ∧ G'.v.has = .full) (over y (c.f.types.getD y .void) G') fun _ w => P w := by
        unfold over
        refine by_look' (turns c.D (c.f.types.getD y .void)) (fun _ => rfl) ?_
        refine tri_bringing (Q := P) (fun _ _ h => h) (fun _ _ h => h) fun H => ?_
        exact (tri_pull (P := fun w => w.f = f ∧ w.held = H ++ [G'.v]) (Q0 := fun _ _ => True) (tri_write.post fun _ _ _ => trivial) fun hs => (tri_write (H := H ++ [G'.v])).post fun _ w h => ⟨hs, .inr ⟨h.1, h.2.2.2 _ (by simp)⟩⟩).pre fun w h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩
      refine tri_bind (Q := fun _ w => w.f = f ∧ Said g ρ st v (c.f.types.getD y .void) G'.v ∧ G'.v.has = .full) ?_ fun _ => wr
      unfold lostIn
      refine by_look ⟨_, fun _ => rfl⟩ fun own => by_vf fun v1 => tri_ite (fun _ => tri_err) fun _ => tri_pure fun w hp => ⟨hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1.trans hh⟩
    · have := hp.1; rw [hp.2.1] at this; rw [← this]; simpa using hw
  · refine tri_bind (Q := fun _ w => Got2 c g ρ st y v (c.f.types.getD y .void) f w.f) (tri_upd fun w hp => ?_) fun _ => ?_
    · obtain ⟨⟨h1, hhas⟩, h2⟩ := hp
      refine ⟨w.f, _, ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, fun p hp => ?_, ?_⟩, rfl, ⟨⟨fun e => by simp at e, fun _ => hf.some, fun _ => h1.val.loans (fun w e => by rw [hhas] at e; cases e), fun k hk => ⟨(h1.val.codes k hk).1, fun _ => (h1.val.codes k hk).2 (fun w e => by rw [hhas] at e; cases e)⟩, fun _ => h1.val.good (.inl hhas)⟩, h1.node⟩, h2⟩
      · have := List.mem_filter.mp hp; exact ⟨this.1, by simpa using this.2⟩
      · dsimp only
        cases e : w.f.asked with
        | none => exact .inl rfl
        | some z =>
          obtain ⟨p, l, v'⟩ := z; dsimp only
          by_cases hc : v'.contains (.var y) = true
          · left; rw [ite_eq_left hc]
          · right; rw [ite_eq_right hc]; exact ⟨rfl, fun _ _ _ e' => by cases e'; simpa using hc⟩
    · refine tri_bind (tri_loses m2) fun _ => tri_bind (Q := fun _ w => Got2 c g ρ st y v (c.f.types.getD y .void) f w.f) ?_ fun _ => ?_
      · refine (tri_forM (Z := fun _ => True) fun m _ => ?_).post fun _ _ h => h.1
        refine tri_bind (Q := fun _ w => Got2 c g ρ st y v (c.f.types.getD y .void) f w.f) ?_ fun _ => (tri_renames m1).post fun _ _ h => ⟨h, trivial⟩
        unfold marked
        exact by_get fun w0 => tri_ite (fun _ => tri_err) fun _ => tri_pure fun _ h => h.2
      · refine by_look ⟨_, fun _ => rfl⟩ fun k => tri_ite (fun _ => tri_aged m1) fun _ => tri_pure fun _ h => h
/-- **What is known behind it is so.** -/
theorem gets_cov {W1 : Ty} (hD : g.S.D = c.D) (hc : Cov g ρ st f) (hy : ρ.lookup y = some o) (hW : W1 = c.f.types.getD y .void) (W : Wr c g ρ st { o := o } v st' { loc := .var y } W1)
    {f' : Fact} (h : Got2 c g ρ st y v W1 f f') (ha : Aside g ρ st' f') : Cov g ρ st' f' := by
  obtain ⟨f1, A, h1, h2, h3, h4⟩ := h.mid
  have hyf : From g ρ (.var y) ⟨o, [], false, none, 0, false⟩ := ⟨hy, rfl, rfl⟩
  obtain ⟨b, hb, hbl⟩ : ∃ b, st.objs[o]? = some b ∧ b.live = true := by
    have := W.ok; simp only [St.write, bind] at this; obtain ⟨b, h5, _⟩ := Got.bind_ok this
    unfold St.obj at h5; split at h5
    · split at h5
      · rename_i e e2; cases h5; exact ⟨_, e, e2⟩
      · simp at h5
    · simp at h5
  -- Another variable is another object.
  have only : ∀ z, ρ.lookup z = some o → z = y := fun z hz => by
    have := W.apart.vars z ⟨o, [], false, none, 0, false⟩ ⟨hz, rfl, rfl⟩ _ hyf rfl; cases this; rfl
  have alone : ∀ l k, g.hot l ∨ Still l → From g ρ l k → k.o = o → l = .var y := fun l k => W.apart.alone y _ rfl hyf l k
  have F : (∀ z, LessV (f.vs.getD z {}) (f1.vs.getD z {}) ∧ ((f1.vs.getD z {}).has = .full ∨ (f1.vs.getD z {}).has = .maybe → Fre c st { o := o } { loc := .var y } (turns g.S.D W1) (f1.vs.getD z {}).loans)) ∧
      f1.vs.size = f.vs.size ∧ (∀ l u, (l, u) ∈ f.outs → ∃ u', (l, u') ∈ f1.outs ∧ (∀ a ∈ u.loans, a ∈ u'.loans) ∧ ((∀ w, u'.has ≠ .bad w) → (∀ w, u.has ≠ .bad w) ∧ Fre c st { o := o } { loc := .var y } (turns g.S.D W1) u.loans)) ∧
      (f1.stale = f.stale ∧ f1.old = f.old ∧ f1.renew = f.renew ∧ f1.fresh = f.fresh) ∧ (∀ p ∈ f1.flags, p ∈ f.flags) ∧ (f1.asked = none ∨ f1.asked = f.asked) ∧
      Fre c st { o := o } { loc := .var y } (turns g.S.D W1) A.loans := by
    rw [hD]
    rcases h4 with ⟨h4, rfl⟩ | ⟨h4, h5⟩
    · have hn : ∀ b, st.objs[o]? = some b → b.val = .none := fun b' hb' => by rw [hb] at hb'; cases hb'; exact (hc.vars y o b hy hb hbl).empty h4
      exact ⟨fun z => ⟨LessV.refl, fun _ => .inl hn⟩, rfl, fun l u hu => ⟨u, hu, fun _ h => h, fun h => ⟨h, .inl hn⟩⟩, ⟨rfl, rfl, rfl, rfl⟩, fun _ h => h, .inr rfl, .inl hn⟩
    · refine ⟨fun z => ⟨(h4.vs z).1, fun e => .inr ((h4.vs z).2 e)⟩, h4.size, fun l u hu => ?_, ⟨h4.rest.1, h4.rest.2.1, h4.rest.2.2.1, h4.rest.2.2.2.1⟩, fun p hp => (h4.flags p hp).1, h4.asked.imp id fun h => h.1, .inr h5⟩
      obtain ⟨u', h6, h7, h8⟩ := h4.outs l u hu
      refine ⟨u', h6, by rw [h7.1]; exact fun _ h => h, fun e => ⟨fun w hw => ?_, .inr (by rw [← h7.1]; exact h8 e)⟩⟩
      rcases h7.2.2 with e1 | ⟨w', e1⟩
      · exact e w (e1.trans hw)
      · exact e w' e1
  obtain ⟨F1, F2, F3, ⟨r1, r2, r3, r4⟩, F5, F6, F7⟩ := F
  have hlt : y < f1.vs.size := by rw [F2]; exact hc.size y o hy
  have getz : ∀ z, f'.vs.getD z {} = if y = z then A else f1.vs.getD z {} := fun z => by rw [h1.vs, getD_set]; simp [hlt]
  refine W.cov hc ⟨fun z o' hz => ?_, fun z hz => ?_, fun z o' hz ho => ?_, fun z b' hz hb' => ?_, fun z d => .inr ⟨fun u hu => ?_, ?_, ?_⟩, fun z d _ => ⟨?_, ?_⟩, fun n => .inr ⟨?_, ?_, ?_⟩, fun z d k hot hk ho => ?_, fun hg => ?_, ?_, fun p hp => ?_, ?_, ha.2, ha.1,
    W.since hc.since (fun l u hu => .inl (by rw [h1.outs]; exact F3 l u hu)) fun lt hk _ => absurd rfl ((W.apart.hits { o := o } W.way lt hk).2 y)⟩
  · rw [h1.vs, Array.size_setIfInBounds, F2]; exact hc.size z o' hz
  · rw [getz] at hz; split at hz
    · rename_i e; subst e; exact ⟨o, b, hy, hb, hbl⟩
    · refine hc.there z ?_
      rcases (F1 z).1.2.2 with e | ⟨w, e⟩
      · rw [← e]; exact hz
      · rw [hz] at e; simp at e
  · have : y ≠ z := by rintro rfl; rw [hy] at hz; cases hz; exact ho rfl
    rw [getz, ite_eq_right this]; exact ⟨fun v h => (F1 z).1.val h, (F1 z).2⟩
  · have := only z hz; subst this
    rw [getz, ite_eq_left rfl]
    obtain ⟨b0, _, _, _, g3⟩ := W.back hb'
    rcases g3 with ⟨g3, _⟩ | ⟨_, _, g3⟩
    · exact absurd rfl g3
    · cases g3; exact W.val_else h3.val (fun r hr => reft_of (refs_sees W.new hr)) fun _ => F7
  · rw [h1.outs]; exact F3 _ u hu
  · rw [h1.rest.1, r1]; exact id
  · rw [h1.rest.2.2.1, r3]; exact id
  · rw [h1.rest.1, r1]; exact id
  · rw [h1.rest.2.2.1, r3]; exact id
  · rw [h1.rest.1, r1]; exact id
  · rw [h1.rest.2.2.1, r3]; exact id
  · rw [h1.rest.2.2.2, r4]; exact id
  · have := alone _ k (.inl hot) (.inl hk) ho; cases this
  · have := alone (.glob o) ⟨o, [], false, none, 0, false⟩ (.inr trivial) ⟨rfl, hg, rfl, rfl⟩ rfl; cases this
  · exact h1.rest.2.1.trans r2
  · obtain ⟨h5, h6⟩ := h1.flags p hp
    exact ⟨F5 p h5, fun o' ho' e => h6 (only _ (by rw [ho', e]))⟩
  · rcases h1.asked with e | ⟨e, h5⟩
    · exact .inl e
    rcases F6 with e' | e'
    · exact .inl (e.trans e')
    · refine .inr ⟨e.trans e', fun hn p b1 hb1 eo => ?_⟩
      have := hc.asked
      cases hz : f.asked with
      | none => exact hn hz
      | some z =>
        obtain ⟨p', l, V⟩ := z
        rw [hz] at this
        obtain ⟨b2, g1, ⟨l1, g2, g3, k, _, _, g4, g5, _⟩, _⟩ := this
        rw [hb1] at g1; cases g1
        have := alone l1.loc k (.inl g3) g4 (g5.trans eo)
        exact h5 _ l V (e'.trans hz) (this ▸ g2)
end Ku.Cover
