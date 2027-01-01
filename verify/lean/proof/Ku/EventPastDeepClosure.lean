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

/-- Exact loan list returned by the first actual inLoc read. Summary
updates may vary, but this list depends only on the fixed Fact/context. -/
def deepStartLoans (c : Cx) (f : Fact) (l : Loc) : List Loan := match l with
  | .var x => (f.vs.getD x {}).loans
  | .glob g => (c.t.globs.getD g {}).loans.map ({ · with far := true })
  | .out x d => ((f.outs.filter (·.1 == l)).map (·.2)).foldl (fun l v => un l v.loans) [loan (.out x (min (d+1) 3)) true]
  | .node => c.t.nodes.loans.map ({ · with far := true })
  | .text => []
  | .raw => [loan .raw true]

theorem tri_inLoc_startLoans {c : Cx} {f : Fact} {l : Loc} :
    Tri c (fun w => w.f = f) (inLoc l) fun r w => w.f = f ∧ r.1 = deepStartLoans c f l := by
  unfold inLoc
  refine by_seq (tri_touch' (· = f)) fun _ => ?_
  refine by_seq ((tri_looks_recorded (c := c) (f := f) (l := l)).post fun _ _ h => h.1) fun _ => ?_
  cases l with
  | var x =>
    exact by_seq (tri_usable.post fun _ _ h => h.1) fun _ => by_vf fun _ => tri_pure fun _ h => ⟨h.2,by rw [h.1,h.2]; rfl⟩
  | glob g => exact by_read (tri_pure fun _ h => ⟨h,rfl⟩)
  | node => exact by_read (tri_pure fun _ h => ⟨h,rfl⟩)
  | text => exact tri_pure fun _ h => ⟨h,rfl⟩
  | raw => exact tri_pure fun _ h => ⟨h,rfl⟩
  | out x d =>
    refine by_get fun k0 => ?_
    refine by_seq ((tri_forM (Z := fun _ => True) fun a _ => ?_).post fun _ _ h => h.1) fun _ => ?_
    · split
      · exact tri_err
      · exact tri_pure fun _ h => ⟨h,trivial⟩
    · refine by_behind (tri_pure fun w h => ⟨h.2,?_⟩)
      have e : k0.f = f := by rw [← h.1]; exact h.2
      rw [e]; rfl

-- The complete deep visitation of one origin, using the actual loan list.
def deepOne (r : Found) (a : Loan) : J Unit := do
  if ← ofD fun D => views D r.ty then
    let (l,_) ← inLoc a.loc
    let ls ← deep l
    for l in ls do match l with | .var _ => pure () | _ => touch l; looks l
    if ← ofD fun D => onwards D r.ty then discard <| aheadAll (← places) l

def DeepRecorded (c : Cx) (f : Fact) (r : Found) (a : Loan) : Prop :=
  views c.D r.ty = true →
    (∀ x, DeepLoc f (deepStartLoans c f a.loc) (.var x) → (f.vs.getD x {}).has = .full) ∧
    ∀ l, DeepLoc f (deepStartLoans c f a.loc) l → (∀ x, l ≠ .var x) → Seen c l ∧ PastRecorded c f l

theorem tri_deepOne_recorded {c : Cx} {f : Fact} {r : Found} {a : Loan} :
    Tri c (fun w => w.f = f) (deepOne r a) fun _ w => w.f = f ∧ DeepRecorded c f r a := by
  unfold deepOne
  refine by_look' (views c.D r.ty) (fun _ => rfl) ?_
  refine tri_ite (fun hv => ?_) (fun hn => tri_pure fun _ h => ⟨h,fun h => (hn h).elim⟩)
  refine tri_bind tri_inLoc_startLoans fun pair => ?_
  obtain ⟨lo,codes⟩ := pair
  have tail : Tri c (fun w => w.f = f)
      (do if ← ofD fun D => onwards D r.ty then discard <| aheadAll (← places) lo : J Unit)
      fun _ w => w.f = f := by
    refine by_look' (onwards c.D r.ty) (fun _ => rfl) ?_
    refine tri_ite (fun _ => ?_) (fun _ => tri_pure fun _ h => h)
    refine tri_bind (show Tri c (fun w => w.f = f) places (fun _ w => w.f = f) from ⟨fun _ h => h,fun _ h _ => h⟩) fun n => ?_
    exact by_seq tri_aheadAll_f fun _ => tri_pure fun _ h => h
  let V : Prop := (∀ x, DeepLoc f lo (.var x) → (f.vs.getD x {}).has = .full) ∧
    ∀ l, DeepLoc f lo l → (∀ x, l ≠ .var x) → Seen c l ∧ PastRecorded c f l
  have both : Tri c (fun w => w.f = f) (deepAndVisit lo >>= fun _ => (do if ← ofD fun D => onwards D r.ty then discard <| aheadAll (← places) lo))
      fun _ w => w.f = f ∧ V := by
    refine tri_bind tri_deep_closed_recorded fun _ => ?_
    exact tri_pull (p := V) tail fun h => tail.post fun _ _ hw => ⟨hw,h⟩
  have full : Tri c (fun w => w.f = f) (deepAndVisit lo >>= fun _ => (do if ← ofD fun D => onwards D r.ty then discard <| aheadAll (← places) lo))
      fun _ w => w.f = f ∧ V := both
  have final : Tri c (fun w => w.f = f ∧ lo = deepStartLoans c f a.loc)
      (deepAndVisit lo >>= fun _ => (do if ← ofD fun D => onwards D r.ty then discard <| aheadAll (← places) lo))
      fun _ w => w.f = f ∧ DeepRecorded c f r a :=
    tri_pull (p := lo = deepStartLoans c f a.loc) full fun eq => full.post fun _ w h =>
    ⟨h.1,fun _ => by unfold V at h; rw [eq] at h; exact h.2⟩
  simpa only [deepAndVisit,bind_assoc,pure_bind] using final

theorem bind_ite_deep {α β : Type} {p : Prop} [Decidable p] (a b : J α) (k : α → J β) :
    ((if p then a else b) >>= k) = (if p then a >>= k else b >>= k) := by split <;> rfl

theorem deepTail_forM (r : Found) : deepTail r = r.at_.forM (deepOne r) := by
  rw [← forIn_unit_event]
  unfold deepTail deepOne
  simp only [bind_assoc,bind_ite_deep,pure_bind] <;> rfl

theorem tri_deepTail_recorded {c : Cx} {f : Fact} {r : Found} :
    Tri c (fun w => w.f = f) (deepTail r) fun _ w => w.f = f ∧ ∀ a ∈ r.at_, DeepRecorded c f r a := by
  rw [deepTail_forM]
  exact tri_forM fun a _ => tri_deepOne_recorded

#print axioms deepTail_forM
#print axioms tri_deepTail_recorded
#print axioms tri_deepOne_recorded
#print axioms tri_inLoc_startLoans
#print axioms tri_onward_closed
#print axioms tri_deep_closed
#print axioms tri_deep_closed_recorded
end Ku.Event.Revised
