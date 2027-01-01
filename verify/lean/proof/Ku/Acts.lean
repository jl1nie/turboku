import Ku.After
/-! # The judge's steps where something is written

`act` with what may be something else then (`es`): who leads into that is good for nothing, and nobody on the way does. -/
namespace Ku.Cover
set_option autoImplicit true
open Ku.Base Ku.Judge
variable {c : Cx} {q : Loan} {es : List Nat} {f f' f'' : Fact}
/-- What is known behind it. -/
structure Acted (c : Cx) (q : Loan) (es : List Nat) (f f' : Fact) : Prop where
  size : f'.vs.size = f.vs.size
  vs : ∀ y, LessV (f.vs.getD y {}) (f'.vs.getD y {}) ∧ ((f'.vs.getD y {}).has = .full ∨ (f'.vs.getD y {}).has = .maybe → Free c q es (f'.vs.getD y {}).loans)
  outs : ∀ l u, (l, u) ∈ f.outs → ∃ u', (l, u') ∈ f'.outs ∧ LessV u u' ∧ ((∀ w, u'.has ≠ .bad w) → Free c q es u'.loans)
  flags : ∀ p ∈ f'.flags, p ∈ f.flags ∧ ∀ x, q.loc = .var x → p.1 ≠ x
  marks : f'.marks = f.marks
  rest : f'.stale = f.stale ∧ f'.old = f.old ∧ f'.renew = f.renew ∧ f'.fresh = f.fresh ∧ f'.last = f.last
  nums : f'.nums = f.nums ∨ ∃ x, q.loc = .var x ∧ f'.nums = c.loses x f.nums
  asked : f'.asked = none ∨ f'.asked = f.asked ∧ ∃ x, q.loc = .var x ∧ ∀ p l v, f.asked = some (p, l, v) → .var x ∉ v
theorem of_not_read : (Hit.of es == .read) = false := by unfold Hit.of; cases es <;> rfl
theorem getD_set {vs : Array VF} {x y : Nat} {v : VF} : (vs.setIfInBounds x v).getD y {} = if x = y ∧ x < vs.size then v else vs.getD y {} := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : x = y
  · subst h; by_cases h2 : x < vs.size
    · simp [h2]
    · simp [h2]
  · simp [h]
theorem less_other {c : Cx} {l : Loc} (y : Nat) : LessV (f.vs.getD y {}) ((c.other l f).vs.getD y {}) ∧ ((c.other l f).vs.getD y {}).loans = (f.vs.getD y {}).loans := by
  cases l <;> try exact ⟨LessV.refl, rfl⟩
  rename_i x
  simp only [Cx.other]
  split
  · rw [getD_set]; split
    · rename_i h; rw [← h.1]; exact ⟨⟨rfl, rfl, .inl rfl⟩, rfl⟩
    · exact ⟨LessV.refl, rfl⟩
  · exact ⟨LessV.refl, rfl⟩
theorem LessV.trans (h : LessV a b) (k : LessV b d) : LessV a d := by
  refine ⟨k.1.trans h.1, k.2.1.trans h.2.1, ?_⟩
  rcases k.2.2 with e | e
  · rw [e]; exact h.2.2
  · exact .inr e
theorem getD_mapIdx_eq {vs : Array VF} {g : Nat → VF → VF} (y : Nat) : (vs.mapIdx g).getD y {} = if y < vs.size then g y (vs.getD y {}) else {} := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_mapIdx]
  by_cases h : y < vs.size
  · simp [h]
  · simp [h]
theorem acted (now : Nat) (by_ : List Nat) : Acted c q es f (c.actOn now q (.of es) by_ true f) := by
  have hv : ∀ y, (c.actOn now q (.of es) by_ true f).vs.getD y {} = if y < f.vs.size then c.left now q (.of es) by_ y ((c.other q.loc f).vs.getD y {}) else {} := by
    intro y
    have hs : (c.other q.loc f).vs.size = f.vs.size := by cases q.loc <;> simp only [Cx.other] <;> split <;> simp
    simp only [Cx.actOn, of_not_read, Bool.false_eq_true, ite_false, ite_true]
    rw [getD_mapIdx_eq, hs]
  refine ⟨?_, fun y => ?_, fun l u h => ?_, fun p h => ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Cx.actOn, of_not_read, Bool.false_eq_true, ite_false, ite_true, Array.size_mapIdx]
    cases q.loc <;> simp only [Cx.other] <;> split <;> simp
  · rw [hv]
    by_cases h : y < f.vs.size
    · rw [ite_eq_left h]
      refine ⟨(less_other y).1.trans less_left, fun h => ?_⟩
      have := free_left h
      rw [(less_left (c := c) (v := (c.other q.loc f).vs.getD y {})).1]; exact this
    · rw [ite_eq_right h]
      have : f.vs.getD y {} = {} := by simp [Array.getD_eq_getD_getElem?, h]
      rw [this]; exact ⟨LessV.refl, fun _ l hl => by simp at hl⟩
  · refine ⟨c.leftOut now q (.of es) u, ?_, less_leftOut, fun h => by rw [less_leftOut.1]; exact free_leftOut h⟩
    simp only [Cx.actOn, of_not_read, Bool.false_eq_true, ite_false, ite_true]
    have : (c.other q.loc f).outs = f.outs := by cases q.loc <;> rfl
    rw [this]; exact List.mem_map.mpr ⟨_, h, rfl⟩
  · simp only [Cx.actOn, of_not_read, Bool.false_eq_true, ite_false, ite_true] at h
    cases e : q.loc <;> rw [e] at h <;> simp only [Cx.other] at h
    · have := List.mem_filter.mp h
      exact ⟨this.1, fun x hx => by cases hx; simpa using this.2⟩
    all_goals exact ⟨h, fun x hx => by cases hx⟩
  · simp only [Cx.actOn, of_not_read, Bool.false_eq_true, ite_false, ite_true]; cases q.loc <;> rfl
  · simp only [Cx.actOn, of_not_read, Bool.false_eq_true, ite_false, ite_true]; cases q.loc <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · simp only [Cx.actOn, of_not_read, Bool.false_eq_true, ite_false, ite_true]
    cases e : q.loc
    · exact .inr ⟨_, rfl, rfl⟩
    all_goals exact .inl rfl
  · simp only [Cx.actOn, of_not_read, Bool.false_eq_true, ite_false, ite_true]
    have hf : (c.other q.loc f).asked = f.asked := by cases q.loc <;> rfl
    rw [hf]
    cases e1 : f.asked with
    | none => left; cases q.loc <;> rfl
    | some z =>
      obtain ⟨p, l, v⟩ := z
      cases e : q.loc <;> try exact .inl rfl
      rename_i x
      dsimp only
      by_cases h : v.contains (.var x) = true
      · left; rw [ite_eq_left h]
      · right; rw [ite_eq_right h]; exact ⟨rfl, x, rfl, fun p' l' v' e' => by cases e'; simpa using h⟩
/-- More of that is good for nothing: who still is good was looked at. -/
theorem Free.of_eq {L L' : List Loan} (h : Free c q es L) (e : L' = L) : Free c q es L' := by rw [e]; exact h
/-- **`act` where something is put**: also who is on the way leads nowhere there. -/
theorem tri_write {by_ : List Nat} {H : List VF} : Tri c (fun w => w.f = f ∧ w.held = H) (act q (.of es) by_) fun _ w => Acted c q es f w.f ∧ w.held = H ∧ Told c q (.of es) ∧ ∀ v ∈ H, Free c q es v.loans := by
  unfold act
  refine tri_bind (tri_told' (F := fun w => w.f = f ∧ w.held = H) fun _ _ h => h) fun _ => by_seq (tri_passed_frame fun _ _ h => h) fun _ => by_read (by_get fun w0 => ?_)
  refine tri_bind (Q := fun _ w => Acted c q es f w.f ∧ w.held = H ∧ Told c q (.of es)) (tri_upd fun w hw => ⟨by rw [hw.2.1.1]; exact acted _ _, hw.2.1.2, hw.2.2⟩) fun _ => ?_
  simp only [Option.all_none, ite_true]
  unfold holders
  refine by_read (by_get fun w1 => ?_)
  refine (tri_forM (Z := fun v => Free c q es v.loans) fun v _ => ?_).post fun _ w h => ⟨h.1.2.1, h.1.2.2.1, h.1.2.2.2, by have h2 := h.2; rw [← h.1.1, h.1.2.2.1] at h2; exact h2⟩
  refine (tri_forM (Z := fun l => c.hits q (.of es) false l = none) fun l _ => ?_).post fun _ _ h => ⟨h.1, free_hits fun l hl _ => h.2 l hl⟩
  split
  · exact tri_err
  · rename_i e; exact tri_pure fun _ h => ⟨h, e⟩
theorem tri_bringing {l : List VF} {m : J Unit} {P : W → Prop} {Q : W → Prop} (hP : ∀ w H, P w → P { w with held := H }) (hQ : ∀ w H, Q w → Q { w with held := H })
    (h : ∀ H, Tri c (fun w => P w ∧ w.held = H ++ l) m fun _ w => Q w) : Tri c P (bringing l m) fun _ w => Q w := by
  unfold bringing
  refine by_get fun w0 => tri_bind (tri_modify (Q := fun _ w => P w ∧ w.held = w0.held ++ l) (fun _ h => h) fun w hw => ⟨hP _ _ hw.2, rfl⟩) fun _ => ?_
  exact tri_bind (h _) fun _ => tri_modify (fun _ h => h) fun w hw => hQ _ _ hw
end Ku.Cover
