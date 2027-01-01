import Ku.GNoin
/-! # G 13: where a place of the callee leads, when more is known

After the writes of a call, the judge puts what the callee has stored where it belongs, and looks up places once more. It knows of more loans then, and
of none less (`Wide`). So all that a place led to when the call began is still told (`tri_seenAs_wide`). That something is there is not said again. -/
namespace Ku.G
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def WideV (v v' : VF) : Prop := (∀ a ∈ v.loans, a ∈ v'.loans) ∧ ((∃ w, v.has = .bad w) → ∃ w, v'.has = .bad w)
/-- At least these loans are known. -/
structure Wide (f f' : Fact) : Prop where
  vs : ∀ x, WideV (f.vs.getD x {}) (f'.vs.getD x {})
  outs : ∀ l u, (l, u) ∈ f.outs → ∃ u', (l, u') ∈ f'.outs ∧ ∀ a ∈ u.loans, a ∈ u'.loans
theorem WideV.refl : WideV v v := ⟨fun _ h => h, fun h => h⟩
theorem Wide.refl : Wide f f := ⟨fun _ => .refl, fun _ u h => ⟨u, h, fun _ h => h⟩⟩
theorem Wide.trans (h : Wide f f1) (k : Wide f1 f2) : Wide f f2 := by
  refine ⟨fun x => ⟨fun a ha => (k.vs x).1 a ((h.vs x).1 a ha), fun e => (k.vs x).2 ((h.vs x).2 e)⟩, fun l u hu => ?_⟩
  obtain ⟨u1, h1, h2⟩ := h.outs l u hu
  obtain ⟨u2, h3, h4⟩ := k.outs l u1 h1
  exact ⟨u2, h3, fun a ha => h4 a (h2 a ha)⟩
theorem Less.wide (h : Less f f') : Wide f f' := by
  refine ⟨fun x => ⟨fun a ha => by rw [(h.vs x).1]; exact ha, fun ⟨w, e⟩ => ?_⟩, fun l u hu => ?_⟩
  · rcases (h.vs x).2.2 with h1 | ⟨w', h1⟩
    · exact ⟨w, h1.trans e⟩
    · exact ⟨w', h1⟩
  · obtain ⟨u', h1, h2⟩ := h.outs l u hu; exact ⟨u', h1, fun a ha => by rw [h2.1]; exact ha⟩

/-- Each of these references is told by one of these loans. -/
def Names (g : Call) (ρ : Env) (P : Ref → Prop) (l : List Loan) : Prop := ∀ r, P r → ∃ a ∈ l, Tells g ρ a r
theorem Told.names (h : Told g ρ st P l) : Names g ρ P l := fun r hr => have ⟨a, h1, h2, _⟩ := h r hr; ⟨a, h1, h2⟩
theorem Names.mono (h : Names g ρ P l) (hs : ∀ a ∈ l, a ∈ k) : Names g ρ P k := fun r hr => have ⟨a, ha, hi⟩ := h r hr; ⟨a, hs a ha, hi⟩

section
variable {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact} {P : Ref → Prop} {F : Loan → Prop} {l : List Loan}
theorem tri_inLoc_wide (ht : TypCore c g ρ st) (hb : Tab c g ρ st) (hc : Cov g ρ st f) {a : Loan} :
    Tri c (fun w => Wide f w.f) (inLoc a.loc) fun r w => Wide f w.f ∧ ∀ k, Tells g ρ a k → ∀ q, Next st k q → ∃ m ∈ r.1, Tells g ρ m q := by
  have sees : ∀ {o : Nat} {b : Obj}, st.objs[o]? = some b → ∀ k ∈ refs b.val, ∃ u, Sees g.S.D (g.T k.o).ty k u := by
    intro o b ho k hk
    rcases ht.typed.fits o b ho with e | e
    · rw [e] at hk; simp [refs] at hk
    · exact refs_sees e hk
  have text : ∀ {o : Nat} {b : Obj}, st.objs[o]? = some b → (g.T o).text = true → refs b.val = [] := by
    intro o b ho hi
    rcases ht.typed.fits o b ho with e | e
    · rw [e]; rfl
    · obtain ⟨_, h9⟩ := ht.typed.text o b ho hi; rw [h9] at e; exact text_refs e
  have lw : ∀ {l : Loc}, Tri c (fun w => Wide f w.f) (looks l) fun _ w => Wide f w.f := fun {l} =>
    tri_fix (F := fun f' => Wide f f') (Q := fun _ w => Wide f w.f) ((tri_looks (f := f)).post fun _ _ _ => trivial) fun f' h => tri_looks.post fun _ w h1 => h1.1 ▸ h
  unfold inLoc
  cases e : a.loc with
  | var x =>
    refine by_seq (tri_touch' (fun f' => Wide f f')) fun _ => by_seq lw fun _ => ?_
    refine tri_bind tri_usable fun _ => by_vf fun v => tri_pure fun w hw => ⟨hw.2.1, fun k hk q hn => ?_⟩
    obtain ⟨rfl, hw, hu⟩ := hw
    obtain ⟨b, u, ho, hl, hg, hq⟩ := hn
    obtain ⟨⟨k0, _, r0, h1, h2, _⟩, _⟩ := hk
    rw [e] at h1
    have nb : ∀ w, (f.vs.getD x {}).has ≠ .bad w := fun w0 e => by obtain ⟨w1, h⟩ := (hw.vs x).2 ⟨w0, e⟩; rw [hu] at h; cases h
    obtain ⟨m, hm, ht1⟩ := (hc.vars x _ b (show ρ.lookup x = some k.o from h2 ▸ h1.1) ho hl).loans nb q (refs_of hg q hq)
    exact ⟨m, (hw.vs x).1 m hm, ht1⟩
  | out x d =>
    refine tri_bind (tri_touch (fun f' => Wide f f')) fun _ => tri_bind (Q := fun _ w => Wide f w.f ∧ Seen c (.out x d)) (Tri.frame lw) fun _ => ?_
    refine by_get fun k0 => by_seq ((tri_forM (Z := fun _ => True) fun a _ => ?_).post fun _ _ h => h.1) fun _ => by_behind (tri_pure fun w hw => ⟨hw.2.1, fun k hk q hn => ?_⟩)
    · split
      · exact tri_err
      · exact tri_pure fun _ h => ⟨h, trivial⟩
    obtain ⟨rfl, hw, hs⟩ := hw
    obtain ⟨b, u, ho, hl, hg, hq⟩ := hn
    obtain ⟨⟨r0, _, r, h1, h2, h3, _⟩, _⟩ := hk
    rw [e] at h1
    have hk := refs_of hg q hq
    rcases h1 with h1 | ⟨hp, hf, hd, hh, hfirm⟩
    · have : ∃ v0, b.val.get r0.way = .ok v0 ∧ v0.get r = .ok u := by rw [h3, get_app] at hg; exact Got.bind_ok hg
      obtain ⟨v0, g1, g2⟩ := this
      obtain ⟨a', i1, i2, _⟩ := hc.outs x d _ (ht.hot _ hs) ⟨r0, b, h1, h2 ▸ ho, hl, g1⟩ q (refs_of g2 q hq)
      refine ⟨a', ?_, i2⟩
      rcases i1 with rfl | ⟨u0, hu, ha⟩
      · exact loans_un.mpr (.inl (List.mem_singleton.mpr rfl))
      · obtain ⟨u1, i3, i4⟩ := hw.outs _ _ hu
        exact loans_un.mpr (.inr ⟨u1, List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨i3, by simp⟩, rfl⟩, i4 a' ha⟩)
    · have fin : (∃ a : Loan, Still a.loc ∧ InT c hp a ∧ Tells g ρ a q) → ∃ m ∈ ((w.f.outs.filter (·.1 == Loc.out x d)).map (·.2)).foldl (fun l v => un l v.loans) [loan (.out x (min (d + 1) 3)) true], Tells g ρ m q := by
        rintro ⟨a, h4, hon, h5⟩
        obtain ⟨u, hu⟩ := sees ho q hk
        exact ⟨_, loans_un.mpr (.inl (List.mem_singleton.mpr rfl)), tells_out (l := loan (.out x (min (d + 1) 3)) true) (.inr ⟨a.loc, byOther_of (hb.far _ _ _ _ hf.firm hon) h5 h4, by omega, here_of_still h5 h4, firm_of_still h5 h4⟩) hu rfl (fun h => h)⟩
      rw [← h2] at ho
      rcases here_cases hh with ⟨e, h4⟩ | ⟨e, h4⟩ | ⟨e, h4⟩
      · obtain ⟨a, ha, ht1⟩ := hb.globs _ _ ⟨r0.o, b, ⟨rfl, h4⟩, ho, hl, rfl⟩ q hk
        exact fin ⟨a, hb.only _ a ha, by rw [e]; exact ha, ht1⟩
      · rw [text ho h4] at hk; simp at hk
      · obtain ⟨a, ha, ht1⟩ := hb.nodes _ ⟨r0.o, b, ⟨b, ho, (ht.typed.node _ _ ho).mp h4⟩, ho, hl, rfl⟩ q hk
        exact fin ⟨a, hb.onlyN a ha, by rw [e]; exact ha, ht1⟩
  | glob n =>
    refine by_seq (tri_touch' (fun f' => Wide f f')) fun _ => by_seq lw fun _ => by_read (tri_pure fun w hw => ⟨hw, fun k hk q hn => ?_⟩)
    obtain ⟨b, u, ho, hl, hg, hq⟩ := hn
    obtain ⟨⟨r0, _, r, h1, h2, _⟩, _⟩ := hk
    rw [e] at h1
    obtain ⟨a, ha, ht1⟩ := hb.globs n _ ⟨k.o, b, ⟨h2 ▸ h1.1, h1.2.1⟩, ho, hl, rfl⟩ q (refs_of hg q hq)
    exact ⟨_, List.mem_map_of_mem ha, tells_far ht1⟩
  | node =>
    refine by_seq (tri_touch' (fun f' => Wide f f')) fun _ => by_seq lw fun _ => by_read (tri_pure fun w hw => ⟨hw, fun k hk q hn => ?_⟩)
    obtain ⟨b, u, ho, hl, hg, hq⟩ := hn
    obtain ⟨⟨r0, _, r, h1, h2, _⟩, _⟩ := hk
    rw [e] at h1
    obtain ⟨a, ha, ht1⟩ := hb.nodes _ ⟨k.o, b, ⟨b, ho, (ht.typed.node _ _ ho).mp (h2 ▸ h1.1)⟩, ho, hl, rfl⟩ q (refs_of hg q hq)
    exact ⟨_, List.mem_map_of_mem ha, tells_far ht1⟩
  | text =>
    refine by_seq (tri_touch' (fun f' => Wide f f')) fun _ => by_seq lw fun _ => tri_pure fun w hw => ⟨hw, fun k hk q hn => ?_⟩
    obtain ⟨b, u, ho, hl, hg, hq⟩ := hn
    obtain ⟨⟨r0, _, r, h1, h2, _⟩, _⟩ := hk
    rw [e] at h1
    have := refs_of hg q hq
    rw [text ho (h2 ▸ h1.1)] at this; simp at this
  | raw =>
    refine by_seq (tri_touch' (fun f' => Wide f f')) fun _ => by_seq lw fun _ => tri_pure fun w hw => ⟨hw, fun k hk q hn => ?_⟩
    obtain ⟨⟨r0, _, r, h1, h2, _⟩, _⟩ := hk
    rw [e] at h1; exact h1.elim
/-- **One reference on.** -/
theorem tri_ahead_wide (ht : TypCore c g ρ st) (hb : Tab c g ρ st) (hc : Cov g ρ st f) :
    Tri c (fun w => Wide f w.f) (ahead l) fun r w => Wide f w.f ∧ (∀ a ∈ l, ∀ k, Tells g ρ a k → ∀ q, Next st k q → ∃ m ∈ r, Tells g ρ m q) ∧ ∀ a ∈ l, Onto c a.loc r := by
  have onto : Tri c (fun w => Wide f w.f) (ahead l) fun r _ => ∀ a ∈ l, Onto c a.loc r :=
    tri_fix (F := fun f' => Wide f f') ((tri_ahead_onto (f := f)).post fun _ _ _ => trivial) fun f' _ => tri_ahead_onto.post fun _ _ h => h.2
  refine (both (Q := fun r w => Wide f w.f ∧ ∀ a ∈ l, ∀ k, Tells g ρ a k → ∀ q, Next st k q → ∃ m ∈ r, Tells g ρ m q) ?_ onto).post fun r w h => ⟨h.1.1, h.1.2, h.2⟩
  unfold ahead
  refine tri_bind (tri_mapM (Z := fun a r => ∀ k, Tells g ρ a k → ∀ q, Next st k q → ∃ m ∈ r, Tells g ρ m q) fun a _ => ?_) fun r => tri_pure fun w hw => ⟨hw.1, fun a ha k hk q hn => ?_⟩
  · by_cases e : a.loc = .text
    · rw [e]
      refine tri_pure fun w hw => ⟨hw, fun k hk q hn => ?_⟩
      exfalso
      obtain ⟨b, u, ho, hl, hu, hq⟩ := hn
      obtain ⟨k0, _, r0, h1, h2, _⟩ := hk.1
      rw [e] at h1
      have hT : (g.T k.o).text = true := by rw [← h2]; exact h1.1
      have hq := refs_of hu q hq
      rcases ht.typed.fits k.o b ho with e | e
      · rw [e] at hq; simp [refs] at hq
      · obtain ⟨_, h9⟩ := ht.typed.text k.o b ho hT; rw [h9] at e; rw [text_refs e] at hq; simp at hq
    · rw [show (a.loc == Loc.text) = false by simpa using e]
      refine tri_bind (Q := fun r w => Wide f w.f ∧ ∀ k, Tells g ρ a k → ∀ q, Next st k q → ∃ m ∈ r.1, Tells g ρ m q) (tri_inLoc_wide ht hb hc) fun r => tri_pure fun w hw => ⟨hw.1, fun k h1 q h3 => ?_⟩
      obtain ⟨m, hm, t1⟩ := hw.2 k h1 q h3
      split
      · exact ⟨_, List.mem_map_of_mem hm, t1⟩
      · exact ⟨m, hm, t1⟩
  · obtain ⟨m, hm, hz⟩ := hw.2 a ha
    obtain ⟨n, hn, h3⟩ := hz k hk q hn
    exact ⟨n, mem_uns.mpr (.inr ⟨m, hm, hn⟩), h3⟩
theorem wide_hits (own : Own c g ρ) (hb : Tab c g ρ st) (h : Names g ρ P b) (hF : ∀ l, F l → Hits g b l) (hr : ∀ a ∈ b, Onto c a.loc r) : ∀ l, Further c g P F l → Hits g r l := by
  rintro l (⟨q, h1, h2⟩ | ⟨k, h1, h2⟩)
  · obtain ⟨a, ha, h3⟩ := h q h1; exact hits_tbl own hb ha h3 h2 hr
  · exact hits_on hb (hF k h1) h2 hr
theorem tri_aheadBy_wide (own : Own c g ρ) (ht : TypCore c g ρ st) (hb : Tab c g ρ st) (hc : Cov g ρ st f) : ∀ {n l} {P : Ref → Prop} {F : Loan → Prop},
    Names g ρ P l → (∀ k, F k → Hits g l k) → Tri c (fun w => Wide f w.f) (aheadBy n l) fun r w => Wide f w.f ∧ Names g ρ (By st P n) r ∧ ∀ k, Led c g st P F n k → Hits g r k
  | 0, _, _, _, h, hF => tri_pure fun _ hw => ⟨hw, h, hF⟩
  | n + 1, l, P, F, h, hF => by
    unfold aheadBy
    have one := tri_ahead_wide (l := l) ht hb hc
    have no := fun l => tri_aheadBy_wide own ht hb hc (n := n) (l := l) (P := fun _ => False) (F := fun _ => False) (fun _ h => h.elim) fun _ h => h.elim
    refine ⟨fun w he => one.mono w ((no ((ahead l c) w).1).mono _ he), fun w hw he => ?_⟩
    have h0 := (no ((ahead l c) w).1).mono _ he
    have h1 := one.spec w hw h0
    have h2 := (tri_aheadBy_wide own ht hb hc (n := n) (P := fun r => ∃ k, P k ∧ Next st k r) (fun r ⟨k, hk, hn⟩ => let ⟨a, ha, t⟩ := h k hk; h1.2.1 a ha k t r hn) (wide_hits own hb h hF h1.2.2)).spec _ h1.1 he
    exact ⟨h2.1, fun o ho => h2.2.1 o (by_flip.mpr ho), fun k hk => h2.2.2 k (led_flip.mpr hk)⟩
theorem tri_aheadAll_wide (ht : TypCore c g ρ st) (hb : Tab c g ρ st) (hc : Cov g ρ st f) : ∀ {n l}, Tri c (fun w => Wide f w.f) (aheadAll n l) fun r w => Wide f w.f ∧
    (∀ a ∈ r, ∀ k, Tells g ρ a k → ∀ q, Next st k q → ∃ m ∈ r, Tells g ρ m q) ∧ (∀ a ∈ r, Onto c a.loc r) ∧ ∀ a ∈ l, a ∈ r
  | 0, _ => tri_bind (Q := fun _ _ => False) tri_err fun _ => tri_pure fun _ h => h.elim
  | n + 1, l => by
    unfold aheadAll
    refine tri_bind (tri_ahead_wide ht hb hc) fun r => tri_ite (fun e => tri_pure fun w hw => ⟨hw.1, fun a ha k hk q hn => ?_, fun a ha => (hw.2.2 a ha).mono fun m hm => ⟨m, sub_mem e m (mem_un.mpr (.inr hm)), rfl, rfl⟩, fun _ h => h⟩) fun _ =>
      ((tri_aheadAll_wide ht hb hc (n := n) (l := un l r)).pre fun _ h => h.1).post fun _ w h => ⟨h.1, h.2.1, h.2.2.1, fun a ha => h.2.2.2 a (mem_un.mpr (.inl ha))⟩
    obtain ⟨m, hm, t⟩ := hw.2.1 a ha k hk q hn
    exact ⟨m, sub_mem e m (mem_un.mpr (.inr hm)), t⟩
theorem tri_aheadFrom_wide (own : Own c g ρ) (ht : TypCore c g ρ st) (hb : Tab c g ρ st) (hc : Cov g ρ st f) (h : Names g ρ P l) :
    Tri c (fun w => Wide f w.f) (aheadFrom n d l) fun r w => Wide f w.f ∧ Names g ρ (fun o => if d ≥ 3 then Any st (By st P n) o else By st P n o) r ∧
      ∀ k, (if d ≥ 3 then LedAny c g st (By st P n) (Led c g st P None' n) k else Led c g st P None' n k) → Hits g r k := by
  unfold aheadFrom
  have pl : Tri c (fun w : W => Wide f w.f) places fun _ w => Wide f w.f := ⟨fun _ h => h, fun _ h _ => h⟩
  refine tri_bind (Q := fun r w => Wide f w.f ∧ Names g ρ (By st P n) r ∧ ∀ k, Led c g st P None' n k → Hits g r k) (tri_aheadBy_wide own ht hb hc h fun _ h => h.elim) fun r => tri_pull' ?_ fun hr => ?_
  · refine tri_ite (fun _ => ?_) fun _ => tri_pure fun _ h => h
    exact tri_bind (Q := fun _ _ => False) ⟨fun _ h => h, fun _ h _ => h⟩ fun n => (tri_aheadAll_wide ht hb hc).no
  · refine tri_ite (fun e => ?_) fun e => tri_pure fun w hw => ⟨hw, by simpa only [ite_eq_right e] using hr⟩
    refine tri_bind pl fun m => ?_
    simp only [ite_eq_left e]
    refine (tri_aheadAll_wide ht hb hc).post fun r' w hw => ?_
    have names : Names g ρ (Any st (By st P n)) r' := fun q hq => by
      induction hq with
      | here hp => obtain ⟨a, ha, t⟩ := hr.1 _ hp; exact ⟨a, hw.2.2.2 a ha, t⟩
      | on _ h1 ih => obtain ⟨a, ha, t⟩ := ih; exact hw.2.1 a ha _ t _ h1
    refine ⟨hw.1, names, fun k hk => ?_⟩
    induction hk with
    | here h => exact (hr.2 _ h).mono hw.2.2.2
    | tab h1 h2 => obtain ⟨a, ha, h3⟩ := names _ h1; exact hits_tbl own hb ha h3 h2 hw.2.2.1
    | on _ h1 ih => exact hits_on hb ih h1 hw.2.2.1
/-- What a place of the callee stands for, without a word of what is there. -/
def Covers (c : Cx) (g : Call) (ρ : Env) (st : St) (first : Nat → Ref → Prop) (l : Loan) (b : List Loan) : Prop := match l.loc with
  | .out x d => ∃ m : List Loan, b = m.map (fun a => { a.then_ l with w := a.w && l.w }) ∧ Names g ρ (outsAt st first x d) m ∧ ∀ k, nearAt c g st first x d k → Hits g m k
  | .var _ => True
  | _ => b = [l]
/-- **All that a place of the callee led to when the call began is told, when more is known.** -/
theorem tri_seenAs_wide (own : Own c g ρ) (ht : TypCore c g ρ st) (hb : Tab c g ρ st) (hc : Cov g ρ st f) {as_ : List (Nat × Judge.Got)} {via : List Loan}
    {ρ' : Env} {first : Nat → Ref → Prop} (hh : Handed g ρ st as_ via ρ' first) {fn : FunI} {a : Loan} :
    Tri c (fun w => Wide f w.f) (callAs as_ via true fn a) fun r w => Wide f w.f ∧ Covers c g ρ st first a r := by
  have no : callLost true fn a.loc = false := rfl
  unfold callAs Covers seenAs
  rw [no]
  simp only [Bool.false_eq_true, ite_false]
  cases e : a.loc with
  | out x d =>
    obtain ⟨P, h1, h2, h3⟩ := places_key (c := c) hh x d
    exact tri_bind (tri_aheadFrom_wide own ht hb hc h1.names) fun r => tri_pure fun w hw => ⟨hw.1, r, rfl, fun q hq => hw.2.1 q (h2 q hq), fun k hk => hw.2.2 k (h3 k hk)⟩
  | var x => exact tri_pure fun _ h => ⟨h, trivial⟩
  | _ => exact tri_pure fun _ h => ⟨h, rfl⟩
#print axioms tri_seenAs_wide
end
end Ku.G
