import Ku.EventReached
/-! # The moves: to read, to write, to lend, and to be good for nothing any more -/
namespace Ku.Cover
set_option autoImplicit true
open Ku.Base Ku.Judge
/-! ## To know less -/
/-- The same, but that it may be good for nothing any more. -/
def LessV (v v' : VF) : Prop := v'.loans = v.loans ∧ v'.codes = v.codes ∧ (v'.has = v.has ∨ ∃ w, v'.has = .bad w)
theorem LessV.refl : LessV v v := ⟨rfl, rfl, .inl rfl⟩
theorem LessV.val (h : LessV v v') (hv : Val' g ρ st x v) : Val' g ρ st x v' := by
  obtain ⟨h1, h2, h3⟩ := h
  have nb : (∀ w, v'.has ≠ .bad w) → ∀ w, v.has ≠ .bad w := fun n w e => h3.elim (fun q => n w (q.trans e)) fun ⟨u, q⟩ => n u q
  refine ⟨fun e => ?_, fun e => ?_, fun n => by rw [h1]; exact hv.loans (nb n), by rw [h1, h2]; exact fun k hk => ⟨(hv.codes k hk).1, fun n => (hv.codes k hk).2 (nb n)⟩, fun e => ?_⟩
  · rcases h3 with h3 | ⟨w, h3⟩ <;> rw [h3] at e
    · exact hv.empty e
    · cases e
  · rcases h3 with h3 | ⟨w, h3⟩ <;> rw [h3] at e
    · exact hv.full e
    · cases e
  · rcases h3 with h3 | ⟨w, h3⟩ <;> rw [h3] at e
    · rw [h1]; exact hv.good e
    · rcases e with e | e <;> cases e
structure Less (f f' : Fact) : Prop where
  size : f'.vs.size = f.vs.size
  vs : ∀ x, LessV (f.vs.getD x {}) (f'.vs.getD x {})
  outs : ∀ l u, (l, u) ∈ f.outs → ∃ u', (l, u') ∈ f'.outs ∧ LessV u u'
  marks : f'.marks = f.marks
  flags : ∀ p ∈ f'.flags, p ∈ f.flags
  rest : f'.stale = f.stale ∧ f'.old = f.old ∧ f'.renew = f.renew ∧ f'.fresh = f.fresh ∧ f'.nums = f.nums ∧ f'.last = f.last
  asked : f'.asked = f.asked ∨ f'.asked = none
theorem Less.cov (h : Less f f') (hc : Cov g ρ st f) : Cov g ρ st f' := by
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := h.rest
  refine ⟨by rw [h.size]; exact hc.size, fun x e => ?_, fun x o b h1 h2 h3 => (h.vs x).val (hc.vars x o b h1 h2 h3), fun x d v hot hl r hr => ?_, by rw [h.marks]; exact hc.marks, by rw [h.marks]; exact hc.made, by rw [h.marks]; exact hc.classes,
    fun x l e => hc.flags x l (h.flags _ e), by rw [r1, r2, r3, r4]; exact hc.stale, by rw [r5]; exact hc.nums, by rw [r6]; exact hc.last, ?_, hc.since.same fun l u hu => ?_⟩
  rotate_right
  · obtain ⟨u', h1, h2, _, h3⟩ := h.outs l u hu
    exact ⟨u', h1, by rw [h2]; exact fun _ h => h, fun w hw => h3.elim (fun e => ⟨w, e.trans hw⟩) id⟩
  · rcases (h.vs x).2.2 with h3 | ⟨w, h3⟩ <;> rw [h3] at e
    · exact hc.there x e
    · cases e
  · obtain ⟨a, h1, h2, h3⟩ := hc.outs x d v hot hl r hr
    have w1 : a = loan (.out x (min (d + 1) 3)) true ∨ ∃ u, (Loc.out x d, u) ∈ f'.outs ∧ a ∈ u.loans := by
      rcases h1 with h1 | ⟨u, hu, ha⟩
      · exact .inl h1
      · obtain ⟨u', hu', h3⟩ := h.outs _ _ hu
        exact .inr ⟨u', hu', by rw [h3.1]; exact ha⟩
    refine ⟨a, w1, h2, fun q2 q3 q4 => h3 (by rw [← r1]; exact q2) (by rw [← r2, ← r3]; exact q3) (q4.imp (fun ⟨q4,hq⟩ => ⟨fun u w hu hw => ?_,hq⟩) id)⟩
    obtain ⟨u', hu', h3⟩ := h.outs _ _ hu
    rcases h3.2.2 with e | ⟨w', e⟩
    · exact q4 u' w hu' (e.trans hw)
    · exact q4 u' w' hu' e
  · rcases h.asked with e | e <;> rw [e]
    · exact hc.asked
    · trivial
theorem less_spoilt : LessV v (v.spoilt now o) := by cases o <;> first | exact ⟨rfl, rfl, .inl rfl⟩ | exact ⟨rfl, rfl, .inr ⟨_, rfl⟩⟩
theorem less_left {c : Cx} : LessV v (c.left now a how by_ x v) := by
  unfold Cx.left; dsimp only
  split
  · exact LessV.refl
  · exact less_spoilt
theorem less_leftOut {c : Cx} : LessV v (c.leftOut now a how v) := by
  unfold Cx.leftOut; split
  · exact LessV.refl
  · exact less_spoilt
theorem less_refl : Less f f := ⟨rfl, fun _ => LessV.refl, fun _ u h => ⟨u, h, LessV.refl⟩, rfl, fun _ h => h, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, .inl rfl⟩
theorem getD_mapIdx {vs : Array VF} {g : Nat → VF → VF} (h : ∀ x, LessV {} (g x {})) (h' : ∀ x v, LessV v (g x v)) (x : Nat) : LessV (vs.getD x {}) ((vs.mapIdx g).getD x {}) := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_mapIdx]
  cases vs[x]? with
  | none => exact LessV.refl
  | some v => exact h' x v
theorem less_read {c : Cx} : Less f (c.actOn now a .read by_ busy f) := by
  unfold Cx.actOn
  simp only [beq_self_eq_true, if_true]
  cases busy
  · exact less_refl
  · refine ⟨by simp, fun x => ?_, fun l u h => ⟨u, h, LessV.refl⟩, rfl, fun _ h => h, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, .inl rfl⟩
    exact getD_mapIdx (fun _ => less_left) (fun _ _ => less_left) x
/-- What is changed is told, unless it is of this call alone. -/
def Told (c : Cx) (a : Loan) (how : Hit) : Prop := how = .read ∨ mineB c a.loc = true ∨ cloB c a.loc = true ∨
  (a.loc, if c.exact a.loc then a.way else [], match how with | .turn es => es | _ => []) ∈ c.said.writes
/-- This way is one of those that are told when something is put there, or it leads to where the tables tell all. -/
def Listed (c : Cx) (q : Loan) : Prop := (∃ es, Told c q (.of es)) ∨ q.loc = .node ∨ q.loc = .raw
theorem tri_told' {F : W → Prop} (hF : ∀ w s, F w → F { w with sum := s }) : Tri c F (told a how) fun _ w => F w ∧ Told c a how := by
  unfold told
  refine by_mineB (by_cloB (by_read (tri_ite (fun h => tri_pure fun _ hw => ⟨hw, ?_⟩) fun _ => ?_)))
  · simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (h | h) | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
  · exact tri_tell (fun s => ⟨fun _ h => h, fun _ h => h, fun _ h => mem_un.mpr (.inl h), fun _ h => h, fun _ h => h, fun _ h => by first | exact h | exact mem_un.mpr (.inl h) | cases h⟩) fun w h hu => ⟨hF _ _ h, .inr (.inr (.inr (hu.writes _ (mem_un.mpr (.inr (List.mem_singleton.mpr rfl))))))⟩
theorem tri_told {F : Fact → Prop} : Tri c (fun w => F w.f) (told a how) fun _ w => F w.f := (tri_told' (F := fun w => F w.f) fun _ _ h => h).post fun _ _ h => h.1
theorem tri_holders {P : W → Prop} : Tri c P (holders a how) fun _ w => P w :=
  tri_holders_checked.post fun _ _ h => h.1
/-- Something is done; `G`: what is known then. -/
theorem tri_act {F G : Fact → Prop} (hF : ∀ now f, F f → G (c.actOn now a how by_ (busy.all (·.contains a.loc)) f)) : Tri c (fun w => F w.f) (act a how by_ busy) fun _ w => G w.f := by
  unfold act
  refine by_seq tri_told fun _ => by_seq (tri_passed_f F) fun _ => ?_
  refine by_read ?_
  refine by_get fun w0 => ?_
  refine tri_bind (Q := fun _ w => G w.f) (tri_upd fun w hw => hF _ _ hw.2) fun _ => ?_
  exact tri_ite (fun _ => tri_holders) fun _ => tri_pure fun _ h => h
/-- Who only looks changes nothing that is known, but that some of it is good for nothing. -/
theorem tri_act_read {F : Fact → Prop} (hF : ∀ f f', Less f f' → F f → F f') : Tri c (fun w => F w.f) (act a .read by_ busy) fun _ w => F w.f :=
  tri_act fun _ _ h => hF _ _ less_read h
theorem usableAt_f {F : Fact → Prop} : Tri c (fun w => F w.f) (usableAt l) fun _ w => F w.f := by
  unfold usableAt; split
  · exact tri_usable.post fun _ _ h => h.1
  · exact tri_pure fun _ h => h
theorem reads_f {F : Fact → Prop} (hF : ∀ f f', Less f f' → F f → F f') {l : List Loan} {by_ : List Nat} :
    Tri c (fun w => F w.f) (l.forM fun a => do usableAt a.loc; act a .read by_) fun _ w => F w.f :=
  (tri_forM (Z := fun _ => True) fun a _ => by_seq usableAt_f fun _ => (tri_act_read hF).post fun _ _ h => ⟨h, trivial⟩).post fun _ _ h => h.1
/-- **What is there is read.** -/
theorem tri_there (hb : Tab c g ρ st) (ht : Typ c g ρ st) (hr : Rooted g ρ p.root) (hs : wayTy g.S.D (rootTy c p.root, false) p.way = some (t, b))
    (hi : ∀ i, .elem i ∈ p.way → okIdx c i) :
    Tri c (fun w => Cov g ρ st w.f) (there p) fun r w => Cov g ρ st w.f ∧ Finds g ρ st p r t b := by
  have hF : ∀ f f', Less f f' → Cov g ρ st f → Cov g ρ st f' := fun _ _ h => h.cov
  have rest : ∀ r : Found, Tri c (fun w => Cov g ρ st w.f) ((r.at_.forM fun a => do usableAt a.loc; act a .read r.by_) >>= fun _ => pure r) fun r' w => Cov g ρ st w.f ∧ r' = r :=
    fun r => by_seq (reads_f hF) fun _ => tri_pure fun _ h => ⟨h, rfl⟩
  unfold there
  refine tri_fix (P0 := fun _ => False) (Q0 := fun _ _ => False) (tri_bind (Q := fun _ _ => False) (find_f (f := default)).no fun r => (rest r).no) fun f hc => ?_
  by_cases hu : ∀ x, p.root = .var x → (f.vs.getD x {}).has = .full
  · refine tri_bind (tri_find hb ht hc hr hs hi hu) fun r => ?_
    refine (tri_pull (P := fun w => Cov g ρ st w.f) (rest r) fun h => (rest r).post fun r' w h' => ⟨h'.1, by rw [h'.2]; exact h⟩).pre fun w hw => ⟨by rw [hw.1]; exact hc, hw.2⟩
  · -- Without a value somebody says so.
    simp only [Classical.not_forall] at hu
    obtain ⟨x, hx, hn⟩ := hu
    obtain ⟨root, way⟩ := p
    dsimp only at hx; subst hx
    have no : ∀ {Z : Unit → W → Prop}, Tri c (fun w => w.f = f) (usable x) Z := ⟨tri_usable.mono (P := fun _ => True) (c := c), fun w hw he => absurd ((tri_usable (P := fun w => w.f = f)).spec w hw he).2 (by rw [((tri_usable (P := fun w => w.f = f)).spec w hw he).1]; exact hn)⟩
    cases way with
    | cons s way =>
      refine tri_bind (Q := fun _ _ => False) ?_ fun r => (rest r).no
      unfold find
      exact tri_bind (Q := fun _ _ => False) no fun _ => by_read (tri_bind (Q := fun _ _ => False) (steps_f (f := default)).no fun _ => tri_bind (Q := fun _ _ => False) (forM_touch (f := default)).no fun _ => tri_pure fun _ h => h)
    | nil =>
      refine tri_bind (Q := fun r w => w.f = f ∧ r.at_ = [{ loc := .var x, w := true }]) ?_ fun r => ?_
      · unfold find
        exact by_seq begun_f fun _ => by_read (by_pure (by_seq (forM_touch.post fun _ _ h => h.1) fun _ => tri_pure fun _ h => ⟨h, rfl⟩))
      · refine tri_pull' (P := fun w => w.f = f) (rest r).no fun e => ?_
        rw [e]
        exact tri_bind (Q := fun _ _ => False) (tri_bind (Q := fun _ _ => False) (tri_bind (Q := fun _ _ => False) no fun _ => (tri_act_read hF).no) fun _ => tri_pure fun _ h => h) fun _ => tri_pure fun _ h => h.elim
end Ku.Cover
