import Ku.GParts
import Ku.GPuts
/-! # G 20: what a call does not break

The judge has looked at every loan that is good behind the call: none of the writes that the callee tells makes something else of what it goes
through (`free`). So what it told leads somewhere still (`Enters.leads_after`), by the promise of the callee (`Call.safe`). -/
namespace Ku.G
open Ku.Base Ku.Judge Ku.Cover Ku.Event Ku.Event.Revised
set_option autoImplicit true

/-- What the callee writes is by no name of a variable of its own. To be looked up in what the judge says of a program. -/
def WritesNoVar (c : Cx) : Prop := ∀ p ∈ c.said.writes, ∀ x, p.1 ≠ .var x

section
variable {c c' : Cx} {g : Call} {k k' : Nat} {ρ ρ1 : Env} {st s : St} {f : Fact} {d : List Nat} {l : List Nat} {vs : List Val} {used : List (Loc × List Loan)} {B : Loan → List Loan} {U : Objs}
local notation "g'" => entryCall c c' g st l vs
/-- None of these loans goes through what the callee makes something else. -/
def FreeOf (c c' : Cx) (B : Loan → List Loan) (L : List Loan) : Prop := ∀ p ∈ c'.said.writes, ∀ z ∈ B { loc := p.1, way := p.2.1, w := true }, Free c z p.2.2 L

/-- What was promised to the caller of its own parameters, for what the callee writes. -/
theorem told_up (cl : Clear c g) (clo : ∀ x y, cloB c (.out x y) = false) (wro : Wrote c c'.said B) : ∀ p ∈ c'.said.writes, ∀ {z y : Loan} {way : List Sel} {k0 : Ref} {w k1 rb : List Sel} {tw : Ty} {m : Nat},
    z ∈ B { loc := p.1, way := p.2.1, w := true } → m ∈ p.2.2 → Reaches g ρ z k0.o way → Tells g ρ y k0 → g.hot y.loc → ¬ Hard g k0.o →
      (∃ v e, z.loc = .out v e) → (∃ v e, y.loc = .out v e) → ¬(z.loc = y.loc ∧ c.exact z.loc = true) → (w = [] ∨ k0.s.isSome = true ∧ ∃ i, w = [.idx i]) → Und way (k0.way ++ w) rb → k0.way ++ w = k1 ++ rb → tyAt g.S.D (g.T k0.o).ty k1 = some tw → m ∈ marksOf g.S.D tw rb →
      m ∈ insides y.way := by
  intro p hp z y way k0 w k1 rb tw m hz hes hr ht hoty hh zo ⟨v, e5, g1⟩ ne hw hu hk htw hm
  obtain ⟨k2, t2, r2, i1, i2, i3, i4, i5, i6⟩ := id ht.1
  rcases way_split (k0 := k2) i3 i4 i5 i6 hw hk htw hm with h1 | ⟨w1, rb1, h1, h2, h3⟩
  · exact h1
  · exfalso
    obtain ⟨v', e', g0⟩ := zo
    have tw_ := told_writes clo (wro p hp z hz) g0
    have hk2 : g.outs v e5 k2 := by
      rcases from_cases i1 with ⟨_, e, _⟩ | ⟨_, _, e, i⟩ | ⟨_, _, _, _, _, i⟩ | ⟨_, i, _⟩
      · rw [g1] at e; cases e
      · rw [g1] at e; cases e; exact i
      · exact absurd (i2 ▸ i.1) hh
      · exact absurd (i2 ▸ i) hh
    exact cl.base _ tw_ z ρ k0.o way rfl (fun e => by rw [if_pos e]) ⟨_, _, g0⟩ hh hr v e5 k2 (g1 ▸ hoty) hk2 i2 (fun h => ne ⟨h.1.trans g1.symm, h.2⟩) w1 k1 rb1 tw h1
      (by rw [h2]; exact und_cut (hk ▸ hu) (und_len hu hk)) h2 (by rw [i2]; exact htw) m h3 hes

/-- **What is told here, and what the judge found good still, the callee does not break.** -/
theorem Enters.spared (h : Enters c c' g k ρ st f d k' l vs used B) (cl : Clear c g) (solo : ∀ x o, ρ.lookup x = some o → g.mine x = true) (clo : ∀ x y, cloB c (.out x y) = false)
    (flat : Flat c') (wro : Wrote c c'.said B) (nov : WritesNoVar c') {y : Loan} {r : Ref} (ht : Tells g ρ y r) (hot : g.hot y.loc) (hh : ¬ Hard g r.o) (free : FreeOf c c' B [y]) :
    Spared c' (entryBase c c' g st l vs) r := by
  intro p hp q ρ0 o way tw e1 e2 hr eo e he k1 rb hu hk htw m hm hes
  subst eo
  by_cases old : r.o < st.objs.length
  rotate_left
  · -- Nothing of ours is there.
    obtain ⟨⟨k0, t, r0, h1, h2, _⟩, _⟩ := ht
    rcases from_cases h1 with ⟨x, _, g1, _⟩ | ⟨x, e, _, g1⟩ | ⟨_, _, _, _, _, g1⟩ | ⟨_, g1, _⟩
    · exact absurd (h2 ▸ h.live.var_bound g1) old
    · exact absurd (h2 ▸ h.live.out_bound g1) old
    · exact absurd (h2 ▸ g1.1) hh
    · exact absurd (h2 ▸ g1) hh
  have hg : ¬ Hard g' r.o := fun h1 => hh ((h.hard old).mp h1)
  have out : ∃ x e', q.loc = .out x e' := by
    obtain ⟨_, _, _, ⟨k1, _, _, h1, h2, _⟩, _⟩ := hr
    rcases from_cases h1 with ⟨x, e3, _⟩ | ⟨x, i, e3, _⟩ | ⟨x, i, _, e3, _⟩ | ⟨_, h1, _⟩
    · exact absurd (e1 ▸ e3) (nov p hp x)
    · exact ⟨x, i, e3⟩
    · exact ⟨x, i, e3⟩
    · exact absurd (h2 ▸ h1) hg
  obtain ⟨_, z, hz, hr'⟩ := h.writes flat p hp q ρ0 r.o way e1 e2 out hg hr
  rw [show (entryBase c c' g st l vs).T r.o = g.T r.o from h.ty_old old] at htw
  have he' : e = [] ∨ r.s.isSome = true ∧ ∃ i, e = [.idx i] := he.imp id fun ⟨i, n, j, h1, _, h2⟩ => ⟨by rw [h1]; rfl, _, h2⟩
  have up := told_up (ρ := ρ) cl clo wro
  have still : ∀ {a : Loan} {w : List Sel}, Reaches g ρ a r.o w → ¬ Still a.loc ∧ a.loc ≠ .raw := fun ⟨_, _, _, ⟨k1, _, _, h1, h2, _⟩, _⟩ => by
    rcases from_cases h1 with ⟨x, e3, _⟩ | ⟨x, i, e3, _⟩ | ⟨x, i, _, e3, _⟩ | ⟨_, h1, _⟩
    · rw [e3]; exact ⟨fun h => h, by simp⟩
    · rw [e3]; exact ⟨fun h => h, by simp⟩
    · rw [e3]; exact ⟨fun h => h, by simp⟩
    · exact absurd (h2 ▸ h1) hh
  by_cases el : z.loc = y.loc
  · have hn := free p hp z hz y (List.mem_singleton.mpr rfl) el.symm (el ▸ (still hr').1) (el ▸ (still hr').2) m hes
    by_cases ex : c.exact z.loc = true
    · obtain ⟨hmeet, hin⟩ := near_marks cl el ex hr' ht hh hu
      exact hn.1 (el ▸ ex) (by rw [meets_comm]; exact hmeet) (hin k1 tw he' hk htw m hm)
    · have ex : c.exact z.loc = false := by simpa using ex
      have out2 : ∃ v e, y.loc = .out v e := by
        cases e : y.loc with
        | var x => rw [el, e] at ex; simp [Cx.exact] at ex
        | out v i => exact ⟨v, i, rfl⟩
        | raw => exact absurd (el.trans e) (still hr').2
        | _ => exact absurd (by rw [el, e]; trivial) (still hr').1
      exact hn.2 (el ▸ ex) (up p hp hz hes hr' ht hot hh (el ▸ out2) out2 (fun h => by rw [h.2] at ex; cases ex) he' hu hk htw hm)
  · obtain ⟨o1, v, e5, g1⟩ := h.two solo hr' ht rfl hh el
    have h1 := up p hp hz hes hr' ht hot hh o1 ⟨v, e5, g1⟩ (fun h => el h.1) he' hu hk htw hm
    obtain ⟨v', e', g0⟩ := o1
    have tw_ := told_writes clo (wro p hp z hz) g0
    obtain ⟨⟨k2, t2, r2, i1, i2, i3, i4, i5, i6⟩, _, i7⟩ := ht
    have hk2 : g.outs v e5 k2 := by
      rcases from_cases i1 with ⟨_, e, _⟩ | ⟨_, _, e, i⟩ | ⟨_, _, _, _, _, i⟩ | ⟨_, i, _⟩
      · rw [g1] at e; cases e
      · rw [g1] at e; cases e; exact i
      · exact absurd (i2 ▸ i.1) hh
      · exact absurd (i2 ▸ i) hh
    exact cl.other _ tw_ z ρ r.o way rfl (fun e => by rw [if_pos e]) ⟨_, _, g0⟩ hh hr' v e5 k2 (g1 ▸ hot) hk2 i2 (fun e => el (e.trans g1.symm)) (r2 ++ e) rb
      (by rw [← List.append_assoc, ← i3]; exact hu) m (g1 ▸ i7 (by rw [g1]; rfl) m h1) hes
/-- And what whoever called this function wants kept, the callee does not break either. -/
theorem Enters.spared_up (h : Enters c c' g k ρ st f d k' l vs used B) (clo : ∀ x y, cloB c (.out x y) = false)
    (flat : Flat c') (wro : Wrote c c'.said B) (nov : WritesNoVar c') {r : Ref} (old : r.o < st.objs.length) (low : ∀ x, ρ.lookup x ≠ some r.o) (hh : ¬ Hard g r.o) (sp : Spared c g r) :
    Spared c' (entryBase c c' g st l vs) r := by
  intro p hp q ρ0 o way tw e1 e2 hr eo e he k1 rb hu hk htw m hm hes
  subst eo
  have hg : ¬ Hard g' r.o := fun h1 => hh ((h.hard old).mp h1)
  have out : ∃ x e', q.loc = .out x e' := by
    obtain ⟨_, _, _, ⟨k1, _, _, h1, h2, _⟩, _⟩ := hr
    rcases from_cases h1 with ⟨x, e3, _⟩ | ⟨x, i, e3, _⟩ | ⟨x, i, _, e3, _⟩ | ⟨_, h1, _⟩
    · exact absurd (e1 ▸ e3) (nov p hp x)
    · exact ⟨x, i, e3⟩
    · exact ⟨x, i, e3⟩
    · exact absurd (h2 ▸ h1) hg
  obtain ⟨_, z, hz, hr'⟩ := h.writes flat p hp q ρ0 r.o way e1 e2 out hg hr
  rw [show (entryBase c c' g st l vs).T r.o = g.T r.o from h.ty_old old] at htw
  have zo : ∃ x e', z.loc = .out x e' := by
    obtain ⟨_, _, _, ⟨k1, _, _, h1, h2, _⟩, _⟩ := hr'
    rcases from_cases h1 with ⟨x, _, g1, _⟩ | ⟨x, i, e3, _⟩ | ⟨x, i, _, e3, _⟩ | ⟨_, h1, _⟩
    · exact absurd (h2 ▸ g1) (low x)
    · exact ⟨x, i, e3⟩
    · exact ⟨x, i, e3⟩
    · exact absurd (h2 ▸ h1) hh
  obtain ⟨v', e', g0⟩ := zo
  exact sp _ (told_writes clo (wro p hp z hz) g0) z ρ r.o way tw rfl (fun e => by rw [if_pos e]) hr' rfl e he k1 rb hu hk htw m hm hes
end
#print axioms Enters.spared
#print axioms Enters.spared_up
end Ku.G
