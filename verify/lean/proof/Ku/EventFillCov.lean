import Ku.EventFill

/-! F: E's put_cov with the single weakened premise required by fill.
For a nested destination, successful Val.set itself demonstrates that
the containing variable was not none, even if the target slot was none.
The remainder of the E proof is unchanged; shared files are left intact. -/
namespace Ku.Cover
open Ku.Base Ku.Judge
set_option autoImplicit true
variable {c : Cx} {g : Call} {ρ : Env} {st st' : St} {a : Base.At} {x : Val} {q : Loan} {L : List Loan} {f f1 f2 : Fact} {tw : Ty} {A : VF} {strong : Bool}
theorem put_cov_nested (hc : Cov g ρ st f) (W : Wr c g ρ st a x st' q tw) (R : Rely c g ρ) (hq : q ∈ L) (hs : strong = true → L = [q] ∧ q.way = [])
    (hx : Said g ρ st x tw A) (hh : A.has = .full) (h1 : Acts c L (turns g.S.D tw) f f1) (hF : Free c q (turns g.S.D tw) A.loans) (h2 : Sto c L A strong f1 f2) (hK : Kept c q A)
    (nested : a.way ≠ [] ∨ ∃ v, st.read a = .ok v ∧ v ≠ .none) (ha : Aside g ρ st' f2) : Cov g ρ st' f2 := by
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
    fun y d k hot hk ho hov r hr => ?_, fun hg r hr => ?_, h2.old.trans h1.rest.2.1, fun p hp => ?_, ?_, ha.2, ha.1⟩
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
    · have hn : b.val = .none := (hc.vars y _ b hy g1 hli).empty (by
        rcases (h1.vs y).1.2.2 with e' | ⟨w, e'⟩
        · rw [← e', ← (h2.vs y).1]; exact e
        · rw [(h2.vs y).1, e'] at e; simp at e)
      rcases nested with hw | ⟨v,g4,g5⟩
      · rw [hn] at g3
        cases hway : a.way with
        | nil => exact hw hway
        | cons sel way => rw [hway] at g3; cases sel <;> simp [Val.set] at g3
      · obtain ⟨b1, g6, _, g7⟩ := read_get g4
        rw [g1] at g6; cases g6
        rw [hn] at g7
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
    have far : Firm g r ∧ g.firm y ∧ 1 ≤ d → ∃ l, (l = loan (.out y (min (d + 1) 3)) true ∨ ∃ u, (Loc.out y d, u) ∈ f2.outs ∧ l ∈ u.loans) ∧ Good g ρ st' r l := by
      rintro ⟨e1, e2, e3⟩
      obtain ⟨u, hu⟩ := refs_sees W.new hr
      exact ⟨_, .inl rfl, tells_out (l := loan (.out y (min (d + 1) 3)) true) (.inr ⟨e2, by omega, e1⟩) hu rfl (fun h => h), fun _ => g5.2 (.inr e1)⟩
    have still : a.o < g.globs ∨ (g.T a.o).node = true → Firm g r ∧ g.firm y ∧ 1 ≤ d := fun h => ⟨Y.firm W.tab h hr, R.shown y d k hk (by rw [ho]; exact h)⟩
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
      · exact far (R.over _ m (hK m g4) q a e W.way y d k hot hk ho hov hsame r g5.1)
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

#print axioms put_cov_nested
end Ku.Cover

namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem fill_judge {node : Ku.Mean.Node} {p : Place} {x : Nat}
    (h : node.what = .fill p x) (gone : List (Nat × Bool)) :
    Ku.Judge.does node (some gone) = (do
      let G ← Ku.Judge.hand x
      let r ← find p
      fillStores r G p
      cleanJ gone) := by
  unfold Ku.Judge.does fillStores cleanJ
  rw [h]
  simp only [bind_assoc]
  cases p with
  | mk root way => cases root <;> rfl

/-- I/G: a fill is into a slot which admits writing without invalidating
other useful facts. The obligations below are about disjoint loans and
flags, not correctness of the event or of its resulting Cov. -/
structure FillFree (c : Cx) (L : List Loan) (es : List Nat) (f : Fact) : Prop where
  vars : ∀ y, (f.vs.getD y {}).has = .full ∨ (f.vs.getD y {}).has = .maybe →
    ∀ q ∈ L, Free c q es (f.vs.getD y {}).loans
  outs : ∀ l u, (l,u) ∈ f.outs → (∀ w, u.has ≠ .bad w) →
    ∀ q ∈ L, Free c q es u.loans
  flags : ∀ p ∈ f.flags, ∀ q ∈ L, ∀ x, q.loc = .var x → p.1 ≠ x
  asked : f.asked = none ∨ ∀ q ∈ L, ∃ x, q.loc = .var x ∧
    ∀ p l v, f.asked = some (p,l,v) → .var x ∉ v

theorem fill_acts {c : Cx} {L : List Loan} {es : List Nat} {f : Fact}
    (h : FillFree c L es f) : Acts c L es f f := by
  refine ⟨rfl, fun y => ⟨LessV.refl,h.vars y⟩,
    fun l u hu => ⟨u,hu,LessV.refl,h.outs l u hu⟩,
    fun p hp => ⟨hp,h.flags p hp⟩,⟨rfl,rfl,rfl,rfl⟩,?_⟩
  rcases h.asked with h | h
  · exact .inl h
  · exact .inr ⟨rfl,h⟩

/-- The actual judge stores loop and an actual successful nested write
combine via E, including a previously empty slot. There is no assumption
of a Cov after the write; H/I provide only the Aside fields. -/
theorem fill_write_cov {c : Cx} {g : Call} {ρ : Env} {st st' : St}
    {w : W} {r : Found} {p : Place} {G : Ku.Judge.Got}
    {a : Base.At} {v : Val} {q : Loan} (hc : Cov g ρ st w.f)
    (hD : g.S.D = c.D) (wr : Wr c g ρ st a v st' q r.ty)
    (rely : Rely c g ρ) (hq : q ∈ r.at_) (hs : Said g ρ st v r.ty G.v)
    (hfull : G.v.has = .full)
    (free : FillFree c r.at_ (turns g.S.D r.ty) w.f)
    (freeV : Free c q (turns g.S.D r.ty) G.v.loans)
    (nested : a.way ≠ [])
    (ok : Ok c ((fillStores r G p c) w).2)
    (aside : Aside g ρ st' ((fillStores r G p c) w).2.f) :
    Cov g ρ st' ((fillStores r G p c) w).2.f := by
  obtain ⟨store,kept⟩ := (fill_store_tri (c := c) (r := r) (got := G) (p := p) (f := w.f)).spec w rfl ok
  obtain ⟨val,hhas⟩ := said_fit hD wr.new hs
  exact put_cov_nested hc wr rely hq (by intro h; cases h)
    val (hhas.trans hfull) (fill_acts free) (Free.fit freeV) store (kept q hq) (.inl nested) aside

#print axioms fill_judge
#print axioms fill_acts
#print axioms fill_write_cov
end Ku.Event
