import Ku.GParams
/-! # G 7: what lies behind a parameter is there

`tri_inLoc_next` says it of what the judge looks up. Here: without a look, of references that lead to a global variable, a node or a text. -/
namespace Ku.G
open Ku.Base Ku.Judge Ku.Cover Ku.Event Ku.Event.Revised
set_option autoImplicit true
variable {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact}

theorem node_next (hk : There st k) (ho : st.objs[k.o]? = some b) (ha : b.arena.isSome = true) : ∀ q ∈ refs b.val, There st q := fun q hq k2 hk2 => by
  refine hk k2 ?_
  have : ∀ {r1 r2}, Reach st r1 r2 → r1 ∈ refs b.val → Reach st k r2 := by
    intro r1 r2 h1 h2
    induction h1 with
    | here => exact .on .here ho ha h2
    | on _ h4 h5 h6 ih => exact .on ih h4 h5 h6
  exact this hk2 hq

theorem next_there (ht : TypCore c g ρ st) (hb : Tab c g ρ st) (hc : Cov g ρ st f) (late : Renewed c g ρ st f) {a : Loan} {k q : Ref}
    (h : Tells g ρ a k) (hk : There st k) (hn : Next st k q) (seen : Seen c a.loc) (whole : Whole' f a.loc) (rdy : Ready c f a.loc) (hf : Firm g q) : There st q := by
  obtain ⟨b, u, ho, hl, hu, hq⟩ := id hn
  obtain ⟨k0, _, r0, h1, h2, h3, _⟩ := h.1
  have hq := refs_of hu q hq
  have sees : ∀ {k}, k ∈ refs b.val → (g.T k.o).node = (g.T k.o).node := fun _ => rfl
  cases e : a.loc with
  | var x =>
    rw [e] at h1
    have h4 := hc.vars x k.o b (by rw [← h2]; exact h1.1) ho hl
    have : (f.vs.getD x {}).has = .full ∨ (f.vs.getD x {}).has = .maybe := by
      cases hh : (f.vs.getD x {}).has with
      | none => rw [h4.empty hh] at hq; simp [refs] at hq
      | full => exact .inl rfl
      | maybe => exact .inr rfl
      | bad w => exact absurd hh (whole x e w)
    obtain ⟨_, _, _, h5⟩ := h4.good this q hq
    exact h5 (.inr hf)
  | glob n =>
    rw [e] at h1
    have hlies : Lies g ρ st (.glob n) b.val := ⟨k.o, b, ⟨h2 ▸ h1.1, h1.2.1⟩, ho, hl, rfl⟩
    have h4 := rdy.clean (by simp [e]) (by simp [e]) (by simp [e])
    rw [e] at h4
    refine hc.stale (.glob n) _ n (.inl ⟨rfl, (rdy.asks n e).imp id (ht.asks n)⟩) hlies (ht.hot _ (e ▸ seen)) h4.1 q hq fun hold hnode => ?_
    rcases h4.2 hold with h5 | h5
    · exfalso
      obtain ⟨a', ha, ht1⟩ := hb.globs n _ hlies q hq
      obtain ⟨b', hb1, hb2⟩ := hnode
      have hN : (g.T q.o).node = true := (ht.typed.node _ _ hb1).mpr hb2
      have hs := hb.only n a' ha
      obtain ⟨r1, _, _, g1, g2, _⟩ := ht1.1
      cases e : a'.loc <;> rw [e] at hs g1 <;> try exact hs.elim
      · obtain ⟨g3, g4, _⟩ := g1; rw [← g2, g3, ht.globs _ g4] at hN; simp at hN
      · exact h5 a' ha e
      · rw [← g2, ht.text _ g1.1] at hN; simp at hN
    · exact .inl ⟨rfl, h5⟩
  | node =>
    rw [e] at h1
    exact node_next hk ho ((ht.typed.node _ _ ho).mp (h2 ▸ h1.1)) q hq
  | text =>
    rw [e] at h1
    have hT : (g.T k.o).text = true := h2 ▸ h1.1
    rcases ht.typed.fits k.o b ho with e | e
    · rw [e] at hq; simp [refs] at hq
    · obtain ⟨_, h9⟩ := ht.typed.text k.o b ho hT; rw [h9] at e; rw [text_refs e] at hq; simp at hq
  | raw => rw [e] at h1; exact h1.elim
  | out x d =>
    rw [e] at h1
    have h4 := rdy.clean (by simp [e]) (by simp [e]) (by simp [e])
    rw [e] at h4
    have hot := ht.hot _ (e ▸ seen)
    have renew : f.old = true → OfNode st q → .out x d ∈ f.renew := by
      intro hold hnode
      rw [h3, get_app] at hu
      obtain ⟨v0, g1, g2⟩ := Got.bind_ok hu
      have hq' : q ∈ refs v0 := by
        obtain ⟨_, u', ho', _, hu', hq'⟩ := hn
        rw [ho] at ho'; cases ho'
        rw [h3, get_app] at hu'
        obtain ⟨v1, g3, g4⟩ := Got.bind_ok hu'
        rw [g1] at g3; cases g3
        exact refs_of g4 q hq'
      exact late hold x d k0 q h1 ⟨b, v0, by rw [h2]; exact ho, hl, g1, hq'⟩ hnode (e ▸ seen) (e ▸ rdy.clean) (e ▸ rdy.past)
    rcases h1 with h1 | ⟨hp, hf1, hd, hh, hfirm⟩
    · rw [h3, get_app] at hu
      obtain ⟨v0, g1, g2⟩ := Got.bind_ok hu
      have hq' : q ∈ refs v0 := by
        obtain ⟨_, u', ho', _, hu', hq'⟩ := hn
        rw [ho] at ho'; cases ho'
        rw [h3, get_app] at hu'
        obtain ⟨v1, g3, g4⟩ := Got.bind_ok hu'
        rw [g1] at g3; cases g3
        exact refs_of g4 q hq'
      obtain ⟨_, _, _, h5⟩ := hc.outs x d v0 hot ⟨k0, b, h1, h2 ▸ ho, hl, g1⟩ q hq'
      exact h5 h4.1 renew (.inr hf)
    · rcases here_cases hh with ⟨e, h6⟩ | ⟨e, h6⟩ | ⟨e, h6⟩
      · exact hc.stale (.out x d) _ k0.o (.inr ⟨x, d, rfl, e ▸ hf1, hd⟩) ⟨k0.o, b, ⟨rfl, h6⟩, h2 ▸ ho, hl, rfl⟩ hot h4.1 q hq fun hold hnode => .inr (renew hold hnode)
      · have hT : (g.T k.o).text = true := h2 ▸ h6
        rcases ht.typed.fits k.o b ho with e | e
        · rw [e] at hq; simp [refs] at hq
        · obtain ⟨_, h9⟩ := ht.typed.text k.o b ho hT; rw [h9] at e; rw [text_refs e] at hq; simp at hq
      · exact node_next hk ho ((ht.typed.node _ _ ho).mp (h2 ▸ h6)) q hq
/-- The same of a global variable itself, that is looked at, or that others of us may look at from behind a parameter. -/
theorem stale_there (ht : TypCore c g ρ st) (hb : Tab c g ρ st) (hc : Cov g ρ st f) (late : Renewed c g ρ st f) {l : Loc} {n : Nat} {v : Val} {q : Ref} (hl : Lies g ρ st (.glob n) v) (hq : q ∈ refs v)
    (h : l = .glob n ∧ (n ∈ f.fresh ∨ g.asks n) ∨ ∃ x d, l = .out x d ∧ g.firm x d (.glob n) ∧ 2 ≤ d) (rdy : Ready c f l) (seen : Seen c l) : There st q := by
  have h4 := rdy.clean (by rcases h with ⟨rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> simp) (by rcases h with ⟨rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> simp) (by rcases h with ⟨rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> simp)
  refine hc.stale l v n h hl (ht.hot _ seen) h4.1 q hq fun hold hnode => ?_
  rcases h with ⟨rfl, _⟩ | ⟨x, d, rfl, h1, h2⟩
  · rcases h4.2 hold with h5 | h5
    · exfalso
      obtain ⟨a', ha, ht1⟩ := hb.globs n _ hl q hq
      obtain ⟨b', hb1, hb2⟩ := hnode
      have hN : (g.T q.o).node = true := (ht.typed.node _ _ hb1).mpr hb2
      have hs := hb.only n a' ha
      obtain ⟨r1, _, _, g1, g2, _⟩ := ht1.1
      cases e : a'.loc <;> rw [e] at hs g1 <;> try exact hs.elim
      · obtain ⟨g3, g4, _⟩ := g1; rw [← g2, g3, ht.globs _ g4] at hN; simp at hN
      · exact h5 a' ha e
      · rw [← g2, ht.text _ g1.1] at hN; simp at hN
    · exact .inl ⟨rfl, h5⟩
  · obtain ⟨o, b, ⟨rfl, hn⟩, hb1, hl1, rfl⟩ := hl
    exact .inr (late hold x d ⟨o, [], false, none, 0, false⟩ q (.inr ⟨_, h1, h2, ⟨rfl, hn⟩, ⟨.inl hn, plain_nil rfl rfl⟩⟩) ⟨b, b.val, hb1, hl1, rfl, hq⟩ hnode seen rdy.clean rdy.past)
#print axioms next_there
#print axioms stale_there
end Ku.G
