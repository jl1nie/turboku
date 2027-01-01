import Ku.EventInLocDeferred
import Ku.EventFindCore
import Ku.EventPastReads
namespace Ku.Cover
open Ku.Base Ku.Judge
set_option autoImplicit true
set_option maxHeartbeats 1000000

/-- Dereference may use the record produced by the future actual read.
For non-Shared paths the selected loan survives (even after changing far).
Shared conversion to node stays explicit and needs its separate evidence. -/
theorem step_to_core_later {names : Bool} (ht : TypCore c g ρ st) (hb : Tab c g ρ st) (hc : Cov g ρ st f) (h : Found' g ρ st a r t b) (hs : stepTy g.S.D (t, b) .to = some (u, b'))
    (ready : ∃ l ∈ r.at_, Way g ρ l b a.o a.way ∧
      ∀ v, st.read a = .ok v → ∀ rf ∈ refs v, ∀ q,
        Tells g ρ q rf → (Ty.isRef t = false → PastRecorded c f q.loc) →
        OutRenewReady st f l.loc rf ∨ There st rf) :
    Tri c (fun w => w.f = f) (stepOn p names k r .to) fun r' w => w.f = f ∧ ((∀ q ∈ r'.at_, PastRecorded c f q.loc) → Both g ρ st a .to r' u b') := by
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
      exact ⟨q.mono,fun w h ok => ⟨(q.spec w h ok).1,fun _ => (q.spec w h ok).2⟩⟩
    have hd : deref r.ty = some (u, b') := by rw [h.ty]; revert hs; cases t <;> simp [stepTy, deref, tySel]
    rw [hd]
    dsimp only
    obtain ⟨l0,hl0,hi0,hready⟩ := ready
    refine tri_bind (tri_mapM (Z := fun l m => l = l0 → ∃ m' ∈ m, Tells g ρ m' rf ∧ (OutRenewReady st f l0.loc rf → g.hot m'.loc ∨ Firm g rf → There st rf)) fun l _ => ?_) fun ms => ?_
    · by_cases hl : l = l0
      · subst l
        refine tri_bind (tri_inLoc_deferred ht hb hc ⟨l0, rfl, hi0⟩ h1 h2 h3 (h.good b0 h1)) fun m => tri_pure fun w hw => ⟨hw.1, fun _ => ?_⟩
        have hrf : rf ∈ refs v := by rw [href]; simp
        obtain ⟨q,hq,hT,hLive⟩ := hw.2 rf hrf
        exact ⟨q,hq,hT,hLive⟩
      · exact by_seq (tri_inLoc_f.post fun _ _ h => h.1) fun m => tri_pure fun w hw => ⟨hw, fun e => absurd e hl⟩
    · refine tri_pure fun w hw => ⟨hw.1, fun future => ?_⟩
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
      have hrf : rf ∈ refs v := by rw [href]; simp
      have hfuture : Ty.isRef t = false → PastRecorded c f m'.loc := by
        intro hf
        cases e : m'.loc with
        | out x d =>
          have hnt : ∀ far, (({m' with far := far} : Loan).loc != .text || Ty.isU8 u && !Ty.mut_ t) = true := by
            intro far; simp [e]
          have hmPast : ∀ far, PastRecorded c f {m' with far := far}.loc → PastRecorded c f m'.loc := fun _ h => h
          rw [h.ty,hf] at future
          simp only [Bool.false_eq_true,ite_false] at future
          generalize cares c p k t = own at future
          cases own with
          | true => simpa only [e] using future m' (List.mem_filter.mpr ⟨hfold,hnt m'.far⟩)
          | false => simpa only [e] using hmPast true (future {m' with far := true} (List.mem_filter.mpr ⟨List.mem_map_of_mem hfold,hnt true⟩))
        | var | glob | node | text | raw =>
          intro old x d eq
          cases eq
      have hth : There st rf := by
        rcases hready v hv rf hrf m' htl hfuture with hR | hL
        · exact hth hR hhot
        · exact hL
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
/-- When the read continuation really executes, the future past
record is produced by its actual steps; the implication in
step_to_core_later is not left as a hypothesis. Only the local
provenance/renewal readiness, which remains to be connected in G/H,
is an input. -/
theorem step_to_then_read_core {names : Bool} (ht : TypCore c g ρ st)
    (hb : Tab c g ρ st) (hc : Cov g ρ st f)
    (h : Found' g ρ st a r t b) (hs : stepTy g.S.D (t,b) .to = some (u,b'))
    (ready : ∃ l ∈ r.at_, Way g ρ l b a.o a.way ∧
      ∀ v, st.read a = .ok v → ∀ rf ∈ refs v, ∀ q,
        Tells g ρ q rf → (Ty.isRef t = false → PastRecorded c f q.loc) →
        OutRenewReady st f l.loc rf ∨ There st rf)
    (tail : List Step) :
    Tri c (fun w => w.f = f) (do
      let r' ← stepOn p names k r .to
      let r'' ← stepsOn p names (k+1) r' tail
      r''.at_.forM fun a => touch a.loc
      r''.at_.forM fun a => do usableAt a.loc; act a .read r''.by_
      pure r') fun r' w => PastFrame f w.f ∧ Both g ρ st a .to r' u b' := by
  refine tri_bind (step_to_core_later ht hb hc h hs ready) fun r' => ?_
  -- The tail result is discarded here; the first step's actual result
  -- is what the local machine-path proof needs.
  have record := steps_then_read_records (c := c) (f := f) (p := p)
    (names := names) (k := k+1) (r := r') (l := tail)
  have record' : Tri c (fun w => w.f = f)
      (do
        let r'' ← stepsOn p names (k+1) r' tail
        r''.at_.forM fun a => touch a.loc
        r''.at_.forM fun a => do usableAt a.loc; act a .read r''.by_
        pure r') fun ans w => ans = r' ∧ PastFrame f w.f ∧ ∀ a ∈ r'.at_, PastRecorded c f a.loc := by
    have key := tri_bind record fun _ =>
      tri_pure (a := r') (P := fun w => PastFrame f w.f ∧ ∀ a ∈ r'.at_, PastRecorded c f a.loc)
        (Q := fun ans w => ans = r' ∧ PastFrame f w.f ∧ ∀ a ∈ r'.at_, PastRecorded c f a.loc)
        fun _ h => ⟨rfl,h⟩
    simpa only [bind_assoc,pure_bind] using key
  refine tri_pull record' fun cond => ?_
  exact record'.post fun ans w hw => ⟨hw.2.1,hw.1.symm ▸ cond hw.2.2⟩

/-- Exact direct-incoming branch of the post-reset dereference.
The remaining provenance statement is only about the actual reference
and source path (not all From witnesses). If the returned loan is the
next incoming out, the actual suffix record proves the necessary
renewal-or-non-node condition, including d=2. -/
theorem step_to_direct_next_read {names : Bool} (ht : TypCore c g ρ st)
    (hb : Tab c g ρ st) (hc : Cov g ρ st f)
    (h : Found' g ρ st a r t b) (hs : stepTy g.S.D (t,b) .to = some (u,b'))
    (notShared : Ty.isRef t = false)
    (origin : ∃ l ∈ r.at_, Way g ρ l b a.o a.way ∧
      ∃ x d, l.loc = .out x d ∧
        ∀ v, st.read a = .ok v → ∀ rf ∈ refs v, ∀ q,
          Tells g ρ q rf →
          DirectOutWay g ρ x (min (d+1) 3) q rf ∨
          OutRenewReady st f l.loc rf ∨ There st rf)
    (tail : List Step) :
    Tri c (fun w => w.f = f) (do
      let r' ← stepOn p names k r .to
      let r'' ← stepsOn p names (k+1) r' tail
      r''.at_.forM fun a => touch a.loc
      r''.at_.forM fun a => do usableAt a.loc; act a .read r''.by_
      pure r') fun r' w => PastFrame f w.f ∧ Both g ρ st a .to r' u b' := by
  obtain ⟨l,hl,hw,x,d,eq,provenance⟩ := origin
  apply step_to_then_read_core ht hb hc h hs
  · refine ⟨l,hl,hw,fun v hv rf hr q hq future => ?_⟩
    rcases provenance v hv rf hr q hq with direct | other
    · left
      rw [eq]
      exact out_ready_direct_next direct ht.entry ht.typed (future notShared)
    · exact other

#print axioms step_to_direct_next_read
#print axioms step_to_then_read_core
#print axioms step_to_core_later
end Ku.Cover
