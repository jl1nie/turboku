import Ku.EventDeep
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1500000

/-- A successful bounded onward traversal contains the initial list,
and is closed under every actual next-list computed at termination. -/
theorem tri_onward_closed {c : Cx} {f : Fact} {next : Loc → J (List Loc)} {N : Loc → List Loc → Prop}
    (hn : ∀ a, Tri c (fun w => w.f = f) (next a) fun r w => w.f = f ∧ N a r) : ∀ {n l},
    Tri c (fun w => w.f = f) (onward next n l) fun r w => w.f = f ∧ (∀ a ∈ l, a ∈ r) ∧ ∀ a ∈ r, ∃ m, N a m ∧ ∀ b ∈ m, b ∈ r
  | 0, _ => tri_bind (Q := fun _ _ => False) tri_err fun _ => tri_pure fun _ h => h.elim
  | n + 1, l => by
    unfold onward
    refine tri_bind (tri_mapM (Z := N) fun a _ => hn a) fun m => tri_ite (fun e => tri_pure fun w hw => ⟨hw.1, fun _ h => h, fun a ha => ?_⟩) fun _ => ?_
    · obtain ⟨r, hr, hz⟩ := hw.2 a ha
      exact ⟨r, hz, fun b hb => sub_mem e b (mem_uns.mpr (.inr ⟨r, hr, hb⟩))⟩
    · exact ((tri_onward_closed hn (n := n) (l := m.foldl un l)).pre fun _ h => h.1).post fun r w hw => ⟨hw.1, fun a ha => hw.2.1 a (mem_uns.mpr (.inl ha)), hw.2.2⟩

/-- Reachability in the actual `deep` loan graph (non-variable
locations are leaves in this first pass; the second pass is aheadAll). -/
inductive DeepLoc (f : Fact) (loans : List Loan) : Loc → Prop
  | root : a ∈ loans → DeepLoc f loans a.loc
  | afterVar : DeepLoc f loans (.var x) → a ∈ (f.vs.getD x {}).loans → DeepLoc f loans a.loc

theorem tri_deep_closed {c : Cx} {f : Fact} {ls : List Loan} :
    Tri c (fun w => w.f = f) (deep ls) fun r w => w.f = f ∧
      (∀ a, DeepLoc f ls a → a ∈ r) ∧
      (∀ x, .var x ∈ r → (f.vs.getD x {}).has = .full ∧ ∀ a ∈ (f.vs.getD x {}).loans, a.loc ∈ r) := by
  unfold deep
  refine tri_bind (show Tri c (fun w => w.f = f) places (fun _ w => w.f = f) from ⟨fun _ h => h,fun _ h _ => h⟩) fun n => ?_
  refine (tri_onward_closed (N := fun k m => ∀ x, k = .var x → (f.vs.getD x {}).has = .full ∧ ∀ a ∈ (f.vs.getD x {}).loans, a.loc ∈ m) fun a => ?_).post fun r w hw => ?_
  · cases a with
    | var y =>
      refine tri_bind tri_usable fun _ => by_vf fun v => tri_pure fun w hw => ?_
      obtain ⟨rfl,e,hu⟩ := hw
      rw [e] at hu ⊢
      refine ⟨rfl,fun x hx => ?_⟩
      cases hx
      exact ⟨hu,fun a ha => List.mem_map_of_mem ha⟩
    | glob | out | text | node | raw => exact tri_pure fun _ h => ⟨h,by simp⟩
  · obtain ⟨hf,roots,closed⟩ := hw
    have full : ∀ x, .var x ∈ r → (f.vs.getD x {}).has = .full ∧ ∀ a ∈ (f.vs.getD x {}).loans, a.loc ∈ r := by
      intro x hx
      obtain ⟨m,hm,inside⟩ := closed _ hx
      exact ⟨(hm x rfl).1,fun a ha => inside _ ((hm x rfl).2 a ha)⟩
    refine ⟨hf,?_,full⟩
    intro a ha
    induction ha with
    | root hm => exact roots _ (mem_un.mpr (.inr (List.mem_map_of_mem hm)))
    | afterVar h hm ih => exact (full _ ih).2 _ hm

def deepAndVisit (loans : List Loan) : J (List Loc) := do
  let ls ← deep loans
  for l in ls do match l with | .var _ => pure () | _ => touch l; looks l
  return ls

/-- Every reachable non-variable loan is actually visited by the new
Judge loop and its usage recorded in touch/past, not merely each loan
whose presence was independently assumed. -/
theorem tri_deep_closed_recorded {c : Cx} {f : Fact} {ls : List Loan} :
    Tri c (fun w => w.f = f) (deepAndVisit ls) fun r w => w.f = f ∧
      (∀ x, DeepLoc f ls (.var x) → (f.vs.getD x {}).has = .full) ∧
      ∀ l, DeepLoc f ls l → (∀ x, l ≠ .var x) → Seen c l ∧ PastRecorded c f l := by
  unfold deepAndVisit
  refine tri_bind tri_deep_closed fun r => ?_
  let p : Prop := (∀ a, DeepLoc f ls a → a ∈ r) ∧
    (∀ x, .var x ∈ r → (f.vs.getD x {}).has = .full ∧ ∀ a ∈ (f.vs.getD x {}).loans, a.loc ∈ r)
  have visit := (tri_deep_visits_actual (c := c) (f := f) (ls := r))
  have combined : Tri c (fun w => w.f = f)
      (do for l in r do match l with | .var _ => pure () | _ => touch l; looks l
          return r)
      fun _ w => w.f = f ∧ ∀ l ∈ r, (∀ x, l ≠ .var x) → Seen c l ∧ PastRecorded c f l :=
    tri_bind visit fun _ => tri_pure fun _ h => h
  exact tri_pull (p := p) combined fun h => combined.post fun r' w h' =>
    ⟨h'.1,fun x hx => (h.2 x (h.1 _ hx)).1,fun l hl hn => h'.2 l (h.1 _ hl) hn⟩

#print axioms tri_onward_closed
#print axioms tri_deep_closed
#print axioms tri_deep_closed_recorded
end Ku.Event.Revised
