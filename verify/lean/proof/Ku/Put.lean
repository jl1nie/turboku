import Ku.Stores
/-! # What the judge knows is so behind a write by a reference -/
namespace Ku.Cover
set_option autoImplicit true
open Ku.Base Ku.Judge
variable {c : Cx} {g : Call} {ρ : Env} {st st' : St} {a : Base.At} {x : Val} {q : Loan} {L : List Loan} {f f1 f2 : Fact} {tw : Ty} {A : VF} {strong : Bool}
/-- What the caller, and the tables, promise for what is put somewhere. -/
structure Rely (c : Cx) (g : Call) (ρ : Env) : Prop where
  /-- what is put where somebody else looks is told to the caller, and leads to what was there before or to where nothing turns into something else -/
  puts : ∀ l m, (l, m) ∈ c.said.stores → g.puts l m
  wrote : ∀ (q : Loan) (a : Base.At), Listed c q → (∃ x d, q.loc = .out x d) → a.o < g.start → Way g ρ q false a.o a.way → g.wrote q.loc a.o a.way
  before : ∀ x d m, (.out x d, m) ∈ c.said.stores → ∀ r, Tells g ρ m r → Firm g r ∨ r.o < g.start
  /-- if by another name somebody here looks at what is put there, then it is where nothing turns into something else -/
  over : ∀ l m, (l, m) ∈ c.said.stores → ∀ (q : Loan) (a : Base.At), q.loc = l → Listed c q → Way g ρ q false a.o a.way → ∀ y d k, g.hot (.out y d) → g.outs y d k → k.o = a.o → Over a.way k.way → l ≠ .out y d →
    ∀ r, Tells g ρ m r → Firm g r ∧ 1 ≤ d ∧ ∃ l, ByOther g y (min (d + 1) 3) l r ∧ Spot g l r
  tabs : ∀ l m, (l, m) ∈ c.said.stores → ∀ (q : Loan) (a : Base.At), q.loc = l → Way g ρ q false a.o a.way → ∀ r, Tells g ρ m r →
    (a.o < g.globs → ∃ l' ∈ (c.t.globs.getD a.o {}).loans, Tells g ρ l' r) ∧ ((g.T a.o).node = true → ∃ l' ∈ c.t.nodes.loans, Tells g ρ l' r)
  /-- and where somebody here looks at a global variable or a node, there is what the tables say -/
  shown : ∀ y d k, g.outs y d k → k.o < g.globs ∨ (g.T k.o).node = true → 1 ≤ d ∧
    ∀ a, (k.o < g.globs ∧ InT c (.glob k.o) a) ∨ ((g.T k.o).node = true ∧ InT c .node a) → g.near y (min (d + 1) 3) a
  locals : ∀ x o, ρ.lookup x = some o → g.globs ≤ o ∧ (g.T o).node = false
  kinds : ∀ o, o < g.globs → (g.T o).node = false
theorem Free.fit {D : Defs} {t : Ty} {G : Got} (h : Free c q es G.v.loans) : Free c q es (fitG D t G).v.loans := by
  intro l hl h1 h2 h3
  unfold fitG at hl
  rcases mem_un.mp hl with hl | hl
  · simp at hl
  obtain ⟨l0, h4, h5⟩ := List.mem_filterMap.mp hl
  split at h5
  · cases h5; exact h l0 h4 h1 h2 h3
  · split at h5
    · rename_i e; cases h5
      have : l0.loc = .node := by simp at e; exact e.2
      exact absurd (by show Still l0.loc; rw [this]; trivial) h2
    · split at h5
      · rename_i e; cases h5; simp at e; exact absurd e.2 h3
      · simp at h5
/-- What lies there now is `x`. -/
theorem get_same {v v' u : Val} (hs : v.set w x = .ok v') (hg : v'.get w = .ok u) (hr : r ∈ refs u) : r ∈ refs x := by
  induction w generalizing v v' with
  | nil => cases hs; cases hg; exact hr
  | cons s w ih =>
    obtain ⟨y, h1, h2⟩ := Got.bind_ok hg
    rcases set_kids hs with ⟨y0, y', g1, g2, g3, g4, g5, _, _⟩ | ⟨t, l, rfl, rfl⟩
    · rcases g5 s y rfl h1 with ⟨rfl, _⟩ | ⟨j, rfl⟩
      · exact ih g2 h2
      · have := coll_refs.get h2 hr; rw [coll_refs.junk] at this; simp at this
    · have self : ∀ {n : Nat} {y1 u' : Val} {b b' : Why}, nth l n b = .ok y1 → nth (l.set n u') n b' = .ok y → y = u' := fun h h' => by
        have hl := (List.getElem?_eq_some_iff.mp (nth_ok h)).1
        unfold nth at h'; rw [List.getElem?_set_self hl] at h'; cases h'; rfl
      cases s <;> simp only [Val.set] at hs <;> try simp at hs
      · obtain ⟨u0, g1, hs⟩ := Got.bind_ok hs; obtain ⟨u', g2, e⟩ := Got.bind_ok hs
        simp only [Got.ok.injEq] at e; rw [← e] at h1
        cases self g1 h1; exact ih g2 h2
      · split at hs
        · rename_i et
          obtain ⟨u0, g1, hs⟩ := Got.bind_ok hs; obtain ⟨u', g2, e⟩ := Got.bind_ok hs
          simp only [Got.ok.injEq] at e; rw [← e] at h1
          simp only [Val.sel, et, ite_true] at g1 h1
          cases self g1 h1; exact ih g2 h2
        · rename_i et
          simp only [Val.sel, et, ite_false] at h1
          split at h1
          · cases h1; have := coll_refs.get h2 hr; rw [coll_refs.junk] at this; simp at this
          · simp at h1
/-- The place that is written is no variable by another name. -/
theorem Wr.isVar (W : Wr c g ρ st a x st' q tw) (h : ρ.lookup y = some a.o) : q.loc = .var y := by
  obtain ⟨k, _, _, h1, h2, _⟩ := W.way
  exact W.apart.vars y ⟨a.o, [], false, none, 0, false⟩ ⟨h, rfl, rfl⟩ k h1 h2
theorem has_self {h : Judge.Has} : h.join h = h := by cases h <;> rfl
/-- What is put there, and where it is told. -/
structure Lay (c : Cx) (g : Call) (ρ : Env) (st : St) (a : Base.At) (x : Val) (q : Loan) (A : VF) : Prop where
  good : ∀ r ∈ refs x, ∃ l ∈ A.loans, Good g ρ st r l
  told : ∀ r ∈ refs x, (a.o < g.globs → ∃ l' ∈ (c.t.globs.getD a.o {}).loans, Tells g ρ l' r) ∧ ((g.T a.o).node = true → ∃ l' ∈ c.t.nodes.loans, Tells g ρ l' r)
theorem lay (R : Rely c g ρ) (hw : Way g ρ q false a.o a.way) (hx : ∀ r ∈ refs x, ∃ l ∈ A.loans, Good g ρ st r l) (hK : Kept c q A) : Lay c g ρ st a x q A := by
  refine ⟨hx, fun r hr => ?_⟩
  obtain ⟨m, hm, hg, _⟩ := hx r hr
  obtain ⟨k, _, _, h1, h2, _⟩ := id hw
  have sto : ∀ l, q.loc = l → (l, m) ∈ c.said.stores → _ := fun l e h => R.tabs l m h q a e hw r hg
  unfold Kept at hK
  cases e : q.loc with
  | var z =>
    rw [e] at h1; have := R.locals z _ h1.1; rw [h2] at this
    exact ⟨fun h => absurd h (by omega), fun h => by rw [this.2] at h; simp at h⟩
  | glob n =>
    rw [e] at h1 hK
    have e2 : a.o = n := h2.symm.trans h1.1
    rcases hK m hm with h | h
    · exact sto _ e h
    · exact ⟨fun _ => ⟨m, by rw [e2]; exact h, hg⟩, fun h => by rw [R.kinds _ (by rw [e2]; exact h1.2.1)] at h; simp at h⟩
  | node =>
    rw [e] at h1 hK
    rcases hK m hm with h | h
    · exact sto _ e h
    · exact ⟨fun h' => by have := R.kinds _ h'; rw [← h2, h1.1] at this; simp at this, fun _ => ⟨m, h, hg⟩⟩
  | out y d => rw [e] at hK; exact sto _ e (hK m hm)
  | text => rw [e] at hK; exact hK.elim
  | raw => rw [e] at h1; exact h1.elim
theorem Lay.firm (h : Lay c g ρ st a x q A) (hb : Tab c g ρ st) (ha : a.o < g.globs ∨ (g.T a.o).node = true) (hr : r ∈ refs x) : Firm g r := by
  rcases ha with ha | ha
  · obtain ⟨l, h1, h2⟩ := (h.told r hr).1 ha; exact firm_of_still h2 (hb.only _ l h1)
  · obtain ⟨l, h1, h2⟩ := (h.told r hr).2 ha; exact firm_of_still h2 (hb.onlyN l h1)
theorem Lay.led (h : Lay c g ρ st a x q A) (hb : Tab c g ρ st) (ha : a.o < g.globs ∨ (g.T a.o).node = true) (hr : r ∈ refs x) :
    ∃ l, ((a.o < g.globs ∧ InT c (.glob a.o) l) ∨ ((g.T a.o).node = true ∧ InT c .node l)) ∧ Tells g ρ l r ∧ Still l.loc := by
  rcases ha with ha | ha
  · obtain ⟨l, h1, h2⟩ := (h.told r hr).1 ha; exact ⟨l, .inl ⟨ha, h1⟩, h2, hb.only _ l h1⟩
  · obtain ⟨l, h1, h2⟩ := (h.told r hr).2 ha; exact ⟨l, .inr ⟨ha, h1⟩, h2, hb.onlyN l h1⟩
/-- **What is put into a node leads to where nothing turns into something else.** -/
theorem Lay.node (h : Lay c g ρ st a x q A) (hb : Tab c g ρ st) (hn : (g.T a.o).node = true) : ∀ r ∈ refs x, There st r ∧ Firm g r := fun r hr => by
  have hf := h.firm hb (.inr hn) hr
  obtain ⟨_, _, _, h2⟩ := h.good r hr; exact ⟨h2 (.inr hf), hf⟩
/-- **The tables tell what lies there behind it too.** -/
theorem Wr.tabs (W : Wr c g ρ st a x st' q tw) (h : Lay c g ρ st a x q A) : Tab c g ρ st' := by
  refine ⟨fun n v hl r hr => ?_, fun v hl r hr => ?_, W.tab.only, W.tab.onlyN, W.tab.far⟩
  · obtain ⟨o, b', h1, h2, h3, rfl⟩ := hl
    obtain ⟨b, g1, _, g2, g3⟩ := W.back h2
    have old := W.tab.globs n b.val ⟨o, b, h1, g1, by rw [← g2]; exact h3, rfl⟩ r
    rcases g3 with ⟨_, g4⟩ | ⟨g3, _, g4⟩
    · exact old (by rw [← g4]; exact hr)
    · rcases refs_set g4 hr with h4 | h4
      · exact old h4
      · have := (h.told r h4).1 (by rw [← g3, h1.1]; exact h1.2); rw [← g3, h1.1] at this; exact this
  · obtain ⟨o, b', h1, h2, h3, rfl⟩ := hl
    obtain ⟨b, g1, _, g2, g3⟩ := W.back h2
    have h1' := (W.is (l := .node)).mp h1
    have old := W.tab.nodes b.val ⟨o, b, h1', g1, by rw [← g2]; exact h3, rfl⟩ r
    rcases g3 with ⟨_, g4⟩ | ⟨g3, _, g4⟩
    · exact old (by rw [← g4]; exact hr)
    · rcases refs_set g4 hr with h4 | h4
      · exact old h4
      · obtain ⟨b0, g5, g6⟩ := h1'; rw [g1] at g5; cases g5
        exact (h.told r h4).2 (by rw [← g3]; exact (W.mem.node _ _ g1).mpr g6)
theorem text_step {D : Defs} : ∀ {w : List Sel} {n : Nat}, tyAt D (.arr n .u8) w = some t → t = .arr n .u8 ∨ t = .u8
  | [], _, h => by cases h; exact .inl rfl
  | s :: w, n, h => by
    cases s <;> simp only [tyAt, tySel, Option.bind] at h <;> try (simp at h; done)
    cases w with
    | nil => cases h; exact .inr rfl
    | cons s w => cases s <;> simp [tyAt, tySel] at h
/-- **What the caller is promised is so behind it.** -/
theorem put_since (hc : Since g ρ st f.outs) (W : Wr c g ρ st a x st' q tw) (R : Rely c g ρ) (hq : q ∈ L) (hs : strong = true → L = [q] ∧ q.way = [])
    (h1 : Acts c L (turns g.S.D tw) f f1) (h2 : Sto c L A strong f1 f2) (hK : Kept c q A) (good : ∀ r ∈ refs x, ∃ l ∈ A.loans, Good g ρ st' r l) (Y : Lay c g ρ st a x q A) : Since g ρ st' f2.outs := by
  obtain ⟨k0, _, r0, w1, w2, w3, _, _, w6⟩ := id W.way
  refine W.since hc (fun l u hu => ?_) fun lt hk nn r hr p hp => ?_
  · obtain ⟨u1, e1, e2, e3⟩ := h1.outs _ u hu
    rcases h2.outs _ u1 e1 with ⟨e, hx, b, hb, e4, _⟩ | ⟨u2, e4, e5, e6⟩
    · right
      obtain ⟨rfl, e7⟩ := hs e
      cases List.mem_singleton.mp hb
      subst e4
      rw [e7] at w6; have := along_len w6
      have e0 : r0 = [] := List.length_eq_zero_iff.mp this.symm
      rw [e0, List.append_nil] at w3
      intro o p hp
      cases e5 : q.loc <;> rw [e5] at hp w1 hx <;> try exact hp.elim
      rename_i y d
      obtain ⟨⟨k, p1, p2, p3⟩, _⟩ := hp
      have ek : k0 = k := by
        rcases w1 with w1 | ⟨_, _, w1, _⟩
        · exact (W.apart.one y d k0 k hx w1 p1).1
        · unfold Cx.exact at hx; split at hx <;> simp_all
      subst ek
      exact ⟨p2.symm.trans w2, by rw [w3]; exact p3⟩
    · left
      refine ⟨u2, e4, fun a ha => e5 a (by rw [e2.1]; exact ha), fun e => ⟨fun w hw => ?_, .inr (e3 (e6 e) q hq)⟩⟩
      rcases e2.2.2 with e7 | ⟨w', e7⟩
      · exact e6 e w (e7.trans hw)
      · exact e6 e w' e7
  · obtain ⟨m, g4, g5⟩ := good r hr
    unfold Kept at hK
    have glob : a.o < g.globs → PutIn g ρ st' f2.outs a.o p r := fun h => .inl ⟨h, .inr ⟨Y.firm W.tab (.inl h) hr, g5.2 (.inr (Y.firm W.tab (.inl h) hr)) r .here⟩⟩
    cases e : q.loc with
    | var z => exact absurd e ((W.apart.hits a W.way lt hk).2 z)
    | glob n => rw [e] at w1; exact glob (by rw [← w2, w1.1]; exact w1.2.1)
    | node => rw [e] at w1; rw [← w2, w1.1] at nn; cases nn
    | text => rw [e] at hK; exact hK.elim
    | raw => rw [e] at w1; exact w1.elim
    | out y d =>
      rw [e] at hK w1
      rcases w1 with w1 | ⟨l, w1, _, w4, _⟩
      · obtain ⟨u, g6, g7⟩ := h2.out q hq y d e
        exact .inr ⟨.out y d, m, R.puts _ m (hK m g4), ⟨⟨k0, w1, w2, covers_app (by rw [← w3]; exact hp)⟩, a.way, e ▸ R.wrote q a (h1.told q hq) ⟨y, d, e⟩ lt W.way, hp⟩, g5.1, ⟨u, e ▸ g6, g7 m g4⟩,
          (R.before _ _ m (hK m g4) r g5.1).imp (fun h => .inr ⟨h, g5.2 (.inr h) r .here⟩) fun h => ⟨h, fun _ h => g5.2 h r .here⟩⟩
      · cases l with
        | glob n => exact glob (by rw [← w2, w4.1]; exact w4.2)
        | node => rw [← w2] at nn; rw [show (g.T k0.o).node = true from w4] at nn; cases nn
        | text =>
          exfalso
          have ht : (g.T a.o).text = true := by rw [← w2]; exact w4
          obtain ⟨b, _, h3, _⟩ : ∃ b, st.obj a.o = .ok b ∧ st.objs[a.o]? = some b ∧ True := by
            have := W.ok; simp only [St.write, bind] at this
            obtain ⟨b, h5, _⟩ := Got.bind_ok this
            refine ⟨b, h5, ?_, trivial⟩
            unfold St.obj at h5; split at h5
            · split at h5
              · rename_i e _; cases h5; exact e
              · cases h5
            · cases h5
          obtain ⟨⟨n, h4⟩, _⟩ := W.mem.text _ _ h3 ht
          have h5 := W.ty; rw [h4] at h5
          have h6 := W.new
          have h7 : refs x = [] := by
            rcases text_step h5 with e | e <;> rw [e] at h6
            · exact text_refs h6
            · cases h6 <;> first | rfl | (rename_i h; simp at h) | (rename_i h; rcases h with h | h <;> cases h)
          rw [h7] at hr; cases hr
        | var _ | out _ _ | raw => exact w4.elim
/-- **What is known behind it is so.** -/
theorem put_cov (hc : Cov g ρ st f) (W : Wr c g ρ st a x st' q tw) (R : Rely c g ρ) (hq : q ∈ L) (hs : strong = true → L = [q] ∧ q.way = [])
    (hx : Said g ρ st x tw A) (hh : A.has = .full) (h1 : Acts c L (turns g.S.D tw) f f1) (hF : Free c q (turns g.S.D tw) A.loans) (h2 : Sto c L A strong f1 f2) (hK : Kept c q A)
    (was : ∃ v, st.read a = .ok v ∧ v ≠ .none) (ha : Aside g ρ st' f2) : Cov g ρ st' f2 := by
  have hx0 := hx.val.good (.inl hh)
  have Y : Lay c g ρ st a x q A := lay R W.way hx0 hK
  have good : ∀ r ∈ refs x, ∃ l ∈ A.loans, Good g ρ st' r l := fun r hr => by
    obtain ⟨l, h3, h4⟩ := hx0 r hr; exact ⟨l, h3, W.good h4 (reft_of (refs_sees W.new hr)) (.inr (hF l h3))⟩
  obtain ⟨k0, _, r0, w1, w2, w3, _, _, w6⟩ := id W.way
  -- of each variable
  have vv : ∀ y, (∀ v, Val' g ρ st v (f.vs.getD y {}) → Val' g ρ st v (f2.vs.getD y {})) ∧ ((f2.vs.getD y {}).has = .full ∨ (f2.vs.getD y {}).has = .maybe → Free c q (turns g.S.D tw) (f2.vs.getD y {}).loans) := by
    intro y
    obtain ⟨s1, s2, s3, s4⟩ := h2.vs y
    refine ⟨fun v h => val_has (by rw [s1]; exact has_self) s2 s3 ((h1.vs y).1.val h), fun e l hl => ?_⟩
    rcases s4 l hl with h | h
    · rw [(h1.vs y).1.1] at h; exact (h1.vs y).2 (by rw [← s1]; exact e) q hq l h
    · exact hF l h
  have only : ∀ {l}, Whole c strong L l → q.loc = l ∧ a.way = k0.way := by
    rintro l ⟨e, _, b, hb, e2, _⟩
    obtain ⟨rfl, e3⟩ := hs e
    cases List.mem_singleton.mp hb
    refine ⟨e2, ?_⟩
    rw [e3] at w6; have := along_len w6
    have : r0 = [] := List.length_eq_zero_iff.mp this.symm
    rw [w3, this, List.append_nil]
  have one : ∀ {y d}, Whole c strong L (.out y d) → d = 1 := by
    rintro y d ⟨_, e, _⟩
    unfold Cx.exact at e; split at e <;> simp_all
  refine W.cov hc ⟨fun y o h => by rw [h2.size, h1.size]; exact hc.size y o h, fun y h => ?_, fun y o hy _ => ⟨(vv y).1, fun e => .inr ((vv y).2 e)⟩, fun y b' hy hb' => ?_, fun y d => ?_, fun y d hd => ?_, fun n => ?_,
    fun y d k hot hk ho hov r hr => ?_, fun hg r hr => ?_, h2.old.trans h1.rest.2.1, fun p hp => ?_, ?_, ha.2, ha.1, put_since hc.since W R hq hs h1 h2 hK good Y⟩
  · refine hc.there y ?_
    rcases (h1.vs y).1.2.2 with e | ⟨w, e⟩
    · rw [← e, ← (h2.vs y).1]; exact h
    · rw [(h2.vs y).1, e] at h; simp at h
  · have hv := W.isVar hy
    obtain ⟨b, g1, _, _, g3⟩ := W.back hb'
    rcases g3 with ⟨g3, _⟩ | ⟨_, hli, g3⟩
    · exact absurd rfl g3
    have hvar := h2.var q hq y hv (by rw [h1.size]; exact hc.size y _ hy)
    refine W.val_here ((vv y).1 _ (hc.vars y _ b hy g1 hli)) (fun r hr => mem_reft W.mem g1 hr) g3 (fun e => ?_) (fun e => .inr ((vv y).2 e)) (fun r hr => ?_) fun k hk => ?_
    · obtain ⟨v, g4, g5⟩ := was
      obtain ⟨b1, g6, _, g7⟩ := read_get g4
      rw [g1] at g6; cases g6
      have : b.val = .none := (hc.vars y _ b hy g1 hli).empty (by
        rcases (h1.vs y).1.2.2 with e' | ⟨w, e'⟩
        · rw [← e', ← (h2.vs y).1]; exact e
        · rw [(h2.vs y).1, e'] at e; simp at e)
      rw [this] at g7
      cases hw : a.way with
      | nil => rw [hw] at g7; cases g7; exact g5 rfl
      | cons s w => rw [hw] at g7; cases s <;> simp [Val.get, Val.sel, Got.bind] at g7
    · obtain ⟨l, g4, g5⟩ := good r hr; exact ⟨l, hvar.1 l g4, g5⟩
    · obtain ⟨g4, g5⟩ := hx.val.codes k hk
      exact ⟨hvar.2 _ g4, fun p hp => by obtain ⟨l, g6, g7⟩ := g5 (fun w e => by rw [hh] at e; cases e) p hp; exact ⟨l, hvar.1 l g6, g7⟩⟩
  · by_cases hw : Whole c strong L (.out y d)
    · left
      rintro hot v' ⟨k, b', e1, e2, e3, e4⟩ r hr
      obtain ⟨o1, o2⟩ := only hw
      have ek : k0 = k := by
        rw [o1] at w1
        rcases w1 with w1 | ⟨_, w1, _⟩
        · exact (W.apart.one y d k0 k hw.2.1 w1 e1).1
        · have := one hw; omega
      subst ek
      obtain ⟨b, g1, _, _, g3⟩ := W.back e2
      rcases g3 with ⟨g3, _⟩ | ⟨_, _, g3⟩
      · exact absurd w2 g3
      rw [o2] at g3
      have hr := get_same g3 e4 hr
      obtain ⟨l, g4, g5⟩ := good r hr
      obtain ⟨u, g6, g7⟩ := h2.out q hq y d o1
      exact ⟨l, .inr ⟨u, by rw [← o1]; exact g6, g7 l g4⟩, g5⟩
    · right
      refine ⟨fun u hu => ?_, fun h => ?_, fun h => ?_⟩
      · obtain ⟨u1, e1, e2, e3⟩ := h1.outs _ u hu
        rcases h2.outs _ u1 e1 with e4 | ⟨u2, e4, e5, e6⟩
        · exact absurd e4 hw
        · refine ⟨u2, e4, fun a ha => e5 a (by rw [e2.1]; exact ha), fun e => ⟨fun w hw => ?_, .inr (e3 (e6 e) q hq)⟩⟩
          rcases e2.2.2 with e7 | ⟨w', e7⟩
          · exact e6 e w (e7.trans hw)
          · exact e6 e w' e7
      · rw [← h1.rest.1] at h; exact (h2.stale _ h).resolve_left hw
      · rw [← h1.rest.2.2.1]; exact (h2.renew _ h).resolve_left hw
  · have hw : ¬ Whole c strong L (.out y d) := fun h => by have := one h; omega
    exact ⟨fun h => by rw [← h1.rest.1] at h; exact (h2.stale _ h).resolve_left hw, fun h => by rw [← h1.rest.2.2.1]; exact (h2.renew _ h).resolve_left hw⟩
  · by_cases hw : Whole c strong L (.glob n)
    · left
      obtain ⟨o1, o2⟩ := only hw
      rw [o1] at w1; exact ⟨by rw [← w2, w1.1], by rw [o2, w1.2.2.1]⟩
    · right
      exact ⟨fun h => by rw [← h1.rest.1] at h; exact (h2.stale _ h).resolve_left hw, fun h => by rw [← h1.rest.2.2.1]; exact (h2.renew _ h).resolve_left hw, fun h => by rw [← h1.rest.2.2.2]; exact (h2.fresh _ h).resolve_left hw⟩
  · obtain ⟨m, g4, g5⟩ := good r hr
    have far : Firm g r ∧ 1 ≤ d ∧ (∃ l, ByOther g y (min (d + 1) 3) l r ∧ Spot g l r) → ∃ l, (l = loan (.out y (min (d + 1) 3)) true ∨ ∃ u, (Loc.out y d, u) ∈ f2.outs ∧ l ∈ u.loans) ∧ Good g ρ st' r l := by
      rintro ⟨e1, e3, n, e2, e4⟩
      obtain ⟨u, hu⟩ := refs_sees W.new hr
      exact ⟨_, .inl rfl, tells_out (l := loan (.out y (min (d + 1) 3)) true) (.inr ⟨n, e2, by omega, e4, e1⟩) hu rfl (fun h => h), fun _ => g5.2 (.inr e1)⟩
    have still : a.o < g.globs ∨ (g.T a.o).node = true → Firm g r ∧ 1 ≤ d ∧ (∃ l, ByOther g y (min (d + 1) 3) l r ∧ Spot g l r) := fun h => by
      have ⟨n, i1, i2, i3⟩ := Y.led W.tab h hr; have ⟨j1, j2⟩ := R.shown y d k hk (by rw [ho]; exact h)
      exact ⟨Y.firm W.tab h hr, j1, n.loc, byOther_of (j2 n (by rw [ho]; exact i1)) i2 i3, here_of_still i2 i3⟩
    unfold Kept at hK
    cases e : q.loc with
    | var z =>
      rw [e] at w1
      have := W.apart.alone z k0 e w1 (.out y d) k (.inl hot) (.inl hk) (ho.trans w2.symm); cases this
    | glob n => rw [e] at w1; exact far (still (.inl (by rw [← w2, w1.1]; exact w1.2.1)))
    | node => rw [e] at w1; exact far (still (.inr (by rw [← w2]; exact w1.1)))
    | out y' d' =>
      rw [e] at hK
      by_cases hsame : Loc.out y' d' = .out y d
      · obtain ⟨u, g6, g7⟩ := h2.out q hq y' d' e
        exact ⟨m, .inr ⟨u, by rw [← hsame, ← e]; exact g6, g7 m g4⟩, g5⟩
      · exact far (R.over _ m (hK m g4) q a e (h1.told q hq) W.way y d k hot hk ho hov hsame r g5.1)
    | text => rw [e] at hK; exact hK.elim
    | raw => rw [e] at w1; exact w1.elim
  · obtain ⟨m, _, g5⟩ := good r hr; exact g5.2 (.inr (Y.firm W.tab (.inl hg) hr))
  · rw [h2.flags] at hp
    obtain ⟨e1, e2⟩ := h1.flags p hp
    exact ⟨e1, fun o ho e => e2 q hq p.1 (W.isVar (by rw [ho, e])) rfl⟩
  · rcases h1.asked with e | ⟨e, h5⟩
    · exact .inl (h2.asked.trans e)
    refine .inr ⟨h2.asked.trans e, fun hn p b1 hb1 eo => ?_⟩
    have := hc.asked
    cases hz : f.asked with
    | none => exact hn hz
    | some z =>
      obtain ⟨p', l, V⟩ := z
      rw [hz] at this
      obtain ⟨b2, g1, ⟨l1, g2, g3, k, _, _, g4, g5, _⟩, _⟩ := this
      rw [hb1] at g1; cases g1
      obtain ⟨z, e1, e2⟩ := h5 q hq
      have w1' := w1; rw [e1] at w1'
      have := W.apart.alone z k0 e1 w1' l1.loc k (.inl g3) g4 (g5.trans (eo.trans w2.symm))
      exact e2 _ l V hz (this ▸ g2)
end Ku.Cover
