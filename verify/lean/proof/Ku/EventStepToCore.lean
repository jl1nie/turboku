import Ku.EventInLocCore
import Ku.EventInLocDeferred
namespace Ku.Cover
open Ku.Base Ku.Judge
set_option autoImplicit true
set_option maxHeartbeats 1000000

/-- The real dereference with one actual source loan and its local
readiness evidence. The readiness at actual use remains to be derived
from the new G/H/entry provenance, not assumed in the final F theorem. -/
theorem step_to_core {names : Bool} (ht : TypCore c g ρ st) (hb : Tab c g ρ st) (hc : Cov g ρ st f) (h : Found' g ρ st a r t b) (hs : stepTy g.S.D (t, b) .to = some (u, b'))
    (ready : ∃ l ∈ r.at_, Way g ρ l b a.o a.way ∧
      ∀ v, st.read a = .ok v → ∀ rf ∈ refs v,
        (Clean c f l.loc → Seen c l.loc → PastRecorded c f l.loc → OutRenewReady st f l.loc rf) ∨ There st rf) :
    Tri c (fun w => w.f = f) (stepOn p names k r .to) fun r' w => w.f = f ∧ Both g ρ st a .to r' u b' := by
  unfold stepOn
  refine by_read ?_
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
    obtain ⟨l0,hl0,hi0,hready⟩ := ready
    refine tri_bind (tri_mapM (Z := fun l m => l = l0 → ∃ m' ∈ m, Tells g ρ m' rf ∧ (g.hot m'.loc ∨ Firm g rf → There st rf)) fun l _ => ?_) fun ms => ?_
    · by_cases hl : l = l0
      · subst l
        have looked : Tri c (fun w => w.f = f) (inLoc l0.loc) fun r w => (w.f = f ∧ ∀ k ∈ refs v, ∃ a ∈ r.1, Tells g ρ a k ∧ (OutRenewReady st f l0.loc k → g.hot a.loc ∨ Firm g k → There st k)) ∧
            Clean c f l0.loc ∧ Seen c l0.loc ∧ PastRecorded c f l0.loc :=
          have t := tri_inLoc_deferred ht hb hc ⟨l0, rfl, hi0⟩ h1 h2 h3 (h.good b0 h1)
          ⟨t.mono, fun w hw ok => ⟨t.spec w hw ok, (tri_inLoc_clean.spec w hw ok).2.1, (tri_inLoc_clean.spec w hw ok).2.2, (tri_inLoc_recorded.spec w hw ok).2⟩⟩
        refine tri_bind looked fun m => tri_pure fun w hw => ⟨hw.1.1, fun _ => ?_⟩
        have hrf : rf ∈ refs v := by rw [href]; simp
        obtain ⟨q,hq,hT,hLive⟩ := hw.1.2 rf hrf
        refine ⟨q,hq,hT,fun hh => ?_⟩
        rcases hready v hv rf hrf with hR | hL
        · exact hLive (hR hw.2.1 hw.2.2.1 hw.2.2.2) hh
        · exact hL
      · exact by_seq (tri_inLoc_f.post fun _ _ h => h.1) fun m => tri_pure fun w hw => ⟨hw, fun e => absurd e hl⟩
    · refine tri_pure fun w hw => ⟨hw.1, ?_⟩
      obtain ⟨m, hm, h4⟩ := hw.2 l0 hl0
      obtain ⟨m', hm', htl, hth⟩ := h4 rfl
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

end Ku.Cover
