import Ku.EventInLocCore
import Ku.Moves
namespace Ku.Cover
open Ku.Base Ku.Judge
set_option autoImplicit true
set_option maxHeartbeats 800000

/-! The real selector and reader for paths with no dereference.
The .to case is kept separate until its actual-use contract is proved. -/
theorem tri_idx_core (ht : TypCore c g ρ st) (hc : Cov g ρ st f) (h : okIdx c i) : Tri c (fun w => w.f = f) (idx i) fun _ w => w.f = f ∧ IdxOk st ρ i := by
  unfold idx
  cases i with
  | var x s =>
    refine tri_bind tri_usable fun _ => tri_ite (fun _ => tri_err) fun hs => tri_pure fun w hw => ⟨hw.1, by simpa using hs, ?_⟩
    obtain ⟨rfl, hu⟩ := hw
    obtain ⟨o, b, h1, h2, h3⟩ := hc.there x hu
    refine ⟨b.val, by simp [St.var, Env.obj, h1, St.read, St.obj, h2, h3, bind, Got.bind, Val.get], ?_⟩
    have hv := (hc.vars x o b h1 h2 h3).full hu
    rcases ht.typed.fits o b h2 with e | e
    · exact absurd e hv
    · rw [(ht.vars x o h1).1] at e
      have h' : (c.f.types.getD x .void).int = true := h
      exact int_fits e h'
  | lit n s =>
    cases s with
    | true => exact tri_err
    | false => exact tri_pure fun w hw => ⟨hw, rfl⟩
  | last => exact h.elim
  | any => exact tri_pure fun w hw => ⟨hw, trivial⟩
  | near => exact tri_pure fun w hw => ⟨hw, trivial⟩
theorem step_on_no_to {names : Bool} (ht : TypCore c g ρ st) (hb : Tab c g ρ st) (hc : Cov g ρ st f) (h : Found' g ρ st a r t b) (hs : stepTy g.S.D (t, b) s = some (u, b'))
    (hi : ∀ i, s = .elem i → okIdx c i) (noTo : s ≠ .to) (hk : ∀ i n, s = .in_ i n none → names = true → ∃ l, st.read a = .ok (.alt i l)) :
    Tri c (fun w => w.f = f) (stepOn p names k r s) fun r' w => w.f = f ∧ Both g ρ st a s r' u b' := by
  unfold stepOn
  refine by_read ?_
  cases s with
  | part n =>
    cases b with
    | true => simp [stepTy] at hs
    | false =>
      refine tri_pure fun w hw => ⟨hw, .inr fun rest => ?_⟩
      have hs1 := hs
      simp only [stepTy, Option.map_eq_some_iff, Prod.mk.injEq] at hs1
      obtain ⟨u', hu, rfl, rfl⟩ := hs1
      have e : Ty.part_ c.D n r.ty = u' := by
        rw [h.ty, ← ht.D]
        cases t <;> simp only [tySel] at hu <;> try simp at hu
        · simp [Ty.part_, hu]
        · split at hu
          · rename_i e; split at hu
            · cases hu; simp [Ty.part_, e]
            · simp at hu
          · simp at hu
      rw [e]
      exact (goes_part h.here hs).mono fun a' st' h1 h2 => .inl <| found_on h h1 (by rw [h2.1]; exact ⟨rfl, rfl⟩) h2.2 (here_ty h.here) (by simp [OneStep, Stp]) hu
  | elem i =>
    have hn : i ≠ .near := by rintro rfl; cases b <;> simp [stepTy] at hs
    have fin : Tri c (fun w => w.f = f) (idx i >>= fun _ => pure (r.on (Ty.elem_ c.D r.bare r.ty).1 (Ty.elem_ c.D r.bare r.ty).2)) fun r' w => w.f = f ∧ Both g ρ st a (.elem i) r' u b' := by
      refine tri_bind (tri_idx_core ht hc (hi i rfl)) fun _ => tri_pure fun w hw => ⟨hw.1, .inr fun rest => ?_⟩
      refine (goes_elem h.here hs hw.2 hn).mono fun a' st' h1 h2 => ?_
      obtain ⟨⟨k, rfl⟩, h3⟩ := h2
      rw [h.ty, h.bare_, ← ht.D]
      cases b with
      | true =>
        have : u = t ∧ b' = false := by cases i <;> simp_all [stepTy]
        obtain ⟨rfl, rfl⟩ := this
        obtain ⟨v, n, hv, hv'⟩ := here_bare h.here
        exact .inl <| found_on h h1 ⟨rfl, rfl⟩ h3 hv ⟨rfl, ⟨k, rfl⟩, n, u, hv'⟩ (by rcases hv' with rfl | rfl <;> rfl)
      | false =>
        have : b' = false ∧ ∃ n, t = .arr n u ∨ t = .list n u := by cases t <;> cases i <;> simp_all [stepTy]
        obtain ⟨rfl, n, rfl | rfl⟩ := this
        · exact .inl <| found_on h h1 ⟨rfl, rfl⟩ h3 (here_ty h.here) (by simp [OneStep, Stp, Ty.elem_]) rfl
        · exact .inl <| found_on h h1 ⟨rfl, rfl⟩ h3 (here_ty h.here) (by simp [OneStep, Stp, Ty.elem_, cellOf]) rfl
    cases i <;> first | exact absurd rfl hn | exact fin
  | in_ i n raw =>
    cases b with
    | true => simp [stepTy] at hs
    | false =>
      have hs1 := hs
      simp only [stepTy, Option.map_eq_some_iff, Prod.mk.injEq] at hs1
      obtain ⟨u', hu, rfl, rfl⟩ := hs1
      obtain ⟨j, args, rfl⟩ : ∃ j args, t = .enum j args := by cases t <;> simp [tySel] at hu; exact ⟨_, _, rfl⟩
      have e : Ty.of_ c.D i n r.ty = u' := by
        rw [h.ty, ← ht.D]
        simp only [tySel] at hu
        split at hu
        · rename_i e1; split at hu
          · injection hu with hu; subst hu
            simp only [Option.bind_eq_some_iff] at e1
            obtain ⟨l, h1, h2⟩ := e1
            simp [Ty.of_, h1, h2]
          · simp at hu
        · simp at hu
      have fin : ∀ w : W, w.f = f → (raw = none → names = true) → w.f = f ∧ Both g ρ st a (.in_ i n raw) (r.on (.in_ (if raw.isSome then 0 else match r.ty with | .enum i _ => i + 1 | _ => 0) i n) (Ty.of_ c.D i n r.ty)) u' false := by
        refine fun w hw hr => ⟨hw, .inr fun rest => ?_⟩
        refine (goes_in h.here hs fun e => hk i n (by rw [e]) (hr e)).mono fun a' st' h1 h2 => ?_
        rw [e, h.ty]
        exact .inl <| found_on h h1 (by rw [h2.1]; exact ⟨rfl, rfl⟩) h2.2 (here_ty h.here) (by simp [OneStep, Stp]) hu
      refine by_get fun k => tri_ite (fun _ => tri_bind (Q := fun _ _ => False) tri_err fun _ => tri_pure fun w hw => hw.elim) fun hn => tri_pure fun w hw => fin w hw.2 fun hr => ?_
      · subst hr; revert hn; cases names <;> simp
  | to => exact (noTo rfl).elim
theorem step_zero_core {names : Bool} (ht : TypCore c g ρ st) (hc : Cov g ρ st f) (h : Zero a) (hs : stepTy g.S.D (t, true) s = some (u, b')) (hi : ∀ i, s = .elem i → okIdx c i) :
    Tri c (fun w => w.f = f) (stepOn p names k r s) fun r' w => w.f = f ∧ Both g ρ st a s r' u b' := by
  obtain ⟨i, rfl⟩ : ∃ i, s = .elem i := by cases s <;> first | exact ⟨_, rfl⟩ | simp [stepTy] at hs
  obtain ⟨b0, h1, h2⟩ := ht.first
  obtain ⟨o, w, s, since⟩ := a
  obtain ⟨rfl, rfl, rfl⟩ := h
  have hr : st.read ⟨0, [], some (0, 0), since⟩ = .ok b0.val := by simp [St.read, St.obj, h1, h2, bind, Got.bind, Val.get]
  have fin : ∀ r', IdxOk st ρ i → Both g ρ st ⟨0, [], some (0, 0), since⟩ (.elem i) r' u b' := by
    intro r' hi'; right; intro rest; left
    cases i with
    | near => simp [stepTy] at hs
    | last => simp [stepTy] at hs
    | any => simp [St.at_, hr, bind, Got.bind]
    | lit n s => cases hi'; simp [St.at_, hr, bind, Got.bind]; intro h3; omega
    | var x s =>
      obtain ⟨rfl, v, hv, hn⟩ := hi'
      rcases hn with rfl | ⟨m, rfl⟩ <;> simp [St.at_, hr, hv, St.num, bind, Got.bind] <;> intro h3 h4 <;> omega
  have hn : i ≠ .near := by rintro rfl; simp [stepTy] at hs
  unfold stepOn
  refine by_read ?_
  have : ∀ q : Found, Tri c (fun w => w.f = f) (idx i >>= fun _ => pure q) fun r' w => w.f = f ∧ Both g ρ st ⟨0, [], some (0, 0), since⟩ (.elem i) r' u b' :=
    fun q => tri_bind (tri_idx_core ht hc (hi i rfl)) fun _ => tri_pure fun w hw => ⟨hw.1, fin q hw.2⟩
  cases i <;> first | exact absurd rfl hn | exact this _
theorem step_onZ_no_to (ht : TypCore c g ρ st) (hb : Tab c g ρ st) (hc : Cov g ρ st f) (h : FoundZ g ρ st a r t b) (hs : stepTy g.S.D (t, b) s = some (u, b'))
    (noTo : s ≠ .to) (hi : ∀ i, s = .elem i → okIdx c i) (hk : ∀ i n, s = .in_ i n none → False → ∃ l, st.read a = .ok (.alt i l)) :
    Tri c (fun w => w.f = f) (stepOn p false k r s) fun r' w => w.f = f ∧ Both g ρ st a s r' u b' := by
  rcases h with h | ⟨rfl, h⟩
  · exact step_on_no_to ht hb hc h hs hi noTo (by simp)
  · exact step_zero_core ht hc h hs hi
theorem step_doom_core {names : Bool} (ht : TypCore c g ρ st) (h : Doomed g r) : Tri c (fun w => w.f = f) (stepOn p names k r s) fun r' w => w.f = f ∧ Doomed g r' := by
  obtain ⟨l, h1, h2⟩ := h
  have on : ∀ x t, Doomed g (r.on x t) := fun x t => ⟨_, List.mem_map_of_mem h1, h2⟩
  unfold stepOn
  refine by_read ?_
  cases s with
  | part n => exact tri_pure fun _ h => ⟨h, on _ _⟩
  | elem i =>
    cases i <;> first
      | exact by_seq idx_f fun _ => tri_pure fun _ h => ⟨h, on _ _⟩
      | (refine tri_pure fun _ h => ⟨h, _, List.mem_map_of_mem h1, ?_⟩; split <;> exact h2)
  | in_ i n raw => exact by_get fun k => tri_ite (fun _ => tri_bind (Q := fun _ _ => False) tri_err fun _ => tri_pure fun w hw => hw.elim) fun _ => tri_pure fun _ h => ⟨h.2, on _ _⟩
  | to =>
    dsimp only
    split
    · exact tri_bind (Q := fun _ _ => False) tri_err fun _ => tri_pure fun w hw => hw.elim
    · refine tri_bind (tri_mapM (Z := fun l _ => Seen c l.loc) fun l _ => tri_bind (tri_inLoc_f (f := f)) fun m => tri_pure fun w hw => hw) fun ms => tri_pure fun w hw => ?_
      obtain ⟨_, _, h3⟩ := hw.2 l h1
      exact absurd (ht.hot _ h3) h2
theorem steps_doom_core {names : Bool} (ht : TypCore c g ρ st) (h : Doomed g r) : Tri c (fun w => w.f = f) (stepsOn p names k r l) fun r' w => w.f = f ∧ Doomed g r' := by
  induction l generalizing k r with
  | nil => exact tri_pure fun _ hw => ⟨hw, h⟩
  | cons s l ih => exact tri_bind (step_doom_core ht h) fun r1 => tri_pull steps_f fun h => ih h
theorem steps_on_no_to (hb : Tab c g ρ st) (ht : TypCore c g ρ st) (hc : Cov g ρ st f) (h : FoundZ g ρ st a r t b) (hs : wayTy g.S.D (t, b) l = some (u, b'))
    (noTo : .to ∉ l) (hi : ∀ i, .elem i ∈ l → okIdx c i) :
    Tri c (fun w => w.f = f) (stepsOn p false k r l) fun r' w => w.f = f ∧ (Doomed g r' ∨ st.at_ ρ false a l = .stop ∨ ∃ a' st', Same st st' ∧ st.at_ ρ false a l = .ok (a', st') ∧ FoundZ g ρ st' a' r' u b') := by
  induction l generalizing k r t b a st with
  | nil =>
    simp only [wayTy, Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
    exact tri_pure fun w hw => ⟨hw, .inr (.inr ⟨a, st, Same.rfl_, rfl, h⟩)⟩
  | cons s l ih =>
    simp only [wayTy, Option.bind_eq_some_iff] at hs
    obtain ⟨⟨t1, b1⟩, h1, h2⟩ := hs
    refine tri_bind (step_onZ_no_to ht hb hc h h1 (fun e => noTo (e ▸ List.mem_cons_self ..)) (fun i e => hi i (by rw [e]; exact List.mem_cons_self ..)) (by simp)) fun r1 => tri_pull steps_f fun hg => ?_
    rcases hg with hg | hg
    · exact (steps_doom_core ht hg).post fun _ w hw => ⟨hw.1, .inl hw.2⟩
    rcases hg l with e | ⟨a1, st1, hst, e, h3⟩
    · exact steps_f.post fun _ w hw => ⟨hw, .inr (.inl e)⟩
    · refine (ih (hst.tab hb) (ht.same hst) (hst.cov hc) h3 h2 (fun e => noTo (List.mem_cons_of_mem _ e)) fun i e => hi i (List.mem_cons_of_mem _ e)).post fun r2 w hw => ⟨hw.1, ?_⟩
      rw [e]
      rcases hw.2 with e2 | e2 | ⟨a2, st2, h4, h5, h6⟩
      · exact .inl e2
      · exact .inr (.inl e2)
      · exact .inr (.inr ⟨a2, st2, hst.trans h4, h5, h6⟩)
theorem tri_find_no_to (hb : Tab c g ρ st) (ht : TypCore c g ρ st) (hc : Cov g ρ st f) (hr : Rooted g ρ p.root) (hs : wayTy g.S.D (rootTy c p.root, false) p.way = some (t, b))
    (noTo : .to ∉ p.way) (hi : ∀ i, .elem i ∈ p.way → okIdx c i) (hu : ∀ x, p.root = .var x → (f.vs.getD x {}).has = .full) :
    Tri c (fun w => w.f = f) (find p) fun r w => w.f = f ∧ Finds g ρ st p r t b := by
  have main : ∀ o, st.place ρ p = st.at_ ρ false { o := o } p.way → Is g ρ st (rootLoc p.root) o → (∃ b0, st.objs[o]? = some b0 ∧ b0.live = true ∧ b0.val ≠ .none) → (g.T o).ty = rootTy c p.root → (g.T o).node = false →
      Tri c (fun w => w.f = f) (stepsOn p false 0 { at_ := [{ loc := rootLoc p.root, w := true }], ty := rootTy c p.root, via := [rootLoc p.root] } p.way >>= fun r => (r.at_.forM fun a => touch a.loc) >>= fun _ => pure r) fun r w => w.f = f ∧ Finds g ρ st p r t b := by
    intro o h0 h1 ⟨b0, h2, h3, h4⟩ h5 h6
    have hh : Found' g ρ st { o := o } { at_ := [{ loc := rootLoc p.root, w := true }], ty := rootTy c p.root, via := [rootLoc p.root] } (rootTy c p.root) false := by
      refine ⟨⟨b0.val, by simp [St.read, St.obj, h2, h3, bind, Got.bind, Val.get], h4, congrArg some h5, ?_⟩, rfl, rfl, ⟨_, List.mem_singleton.mpr rfl, ⟨o, [], false, none, 0, false⟩, _, [], ?_, rfl, rfl, by simp, ⟨_, rfl, rfl⟩, ?_⟩, ?_⟩
      · rcases ht.typed.fits o b0 h2 with e | e
        · exact absurd e h4
        · rw [h5] at e; exact e
      · obtain ⟨root, way⟩ := p; cases root
        · exact ⟨h1, rfl, rfl⟩
        · exact ⟨h1.1, h1.2, rfl, rfl⟩
      · show ([] : List S) = endOf _ _ _; cases (g.T o).ty <;> simp [endOf]
      · intro b1 hb1 hn; have := (ht.typed.node _ _ hb1).mpr hn; rw [h6] at this; simp at this
    refine tri_bind (steps_on_no_to hb ht hc (.inl hh) hs noTo hi) fun r => tri_bind (Q := fun _ w => w.f = f ∧ _) (tri_pull (Q0 := fun _ w => w.f = f) (forM_touch.post fun _ _ h => h.1) fun h => forM_touch.post fun _ _ h' => ⟨h'.1, h.resolve_left fun ⟨l, h1, h2⟩ => h2 (ht.hot _ (h'.2 l h1))⟩) fun _ => tri_pure fun w hw => ⟨hw.1, ?_⟩
    unfold Finds; rw [h0]; exact hw.2
  refine by_seq begun_f fun _ => by_read ?_
  obtain ⟨root, way⟩ := p
  cases root with
  | var x =>
    obtain ⟨o, b0, h1, h2, h3⟩ := hc.there x (hu x rfl)
    exact main o (by simp [St.place, Env.obj, h1, bind, Got.bind]) h1 ⟨b0, h2, h3, (hc.vars x o b0 h1 h2 h3).full (hu x rfl)⟩ (ht.vars x o h1).1 (ht.vars x o h1).2
  | glob n =>
    obtain ⟨b0, h2, h3, h4⟩ := ht.full n hr.2
    exact main n rfl ⟨rfl, hr.2⟩ ⟨b0, h2, h3, h4⟩ (ht.globTy n hr.1 hr.2) (ht.globs n hr.2)
theorem tri_there_no_to (hb : Tab c g ρ st) (ht : TypCore c g ρ st) (hr : Rooted g ρ p.root) (hs : wayTy g.S.D (rootTy c p.root, false) p.way = some (t, b))
    (noTo : .to ∉ p.way) (hi : ∀ i, .elem i ∈ p.way → okIdx c i) :
    Tri c (fun w => Cov g ρ st w.f) (there p) fun r w => Cov g ρ st w.f ∧ Finds g ρ st p r t b := by
  have hF : ∀ f f', Less f f' → Cov g ρ st f → Cov g ρ st f' := fun _ _ h => h.cov
  have rest : ∀ r : Found, Tri c (fun w => Cov g ρ st w.f) ((r.at_.forM fun a => do usableAt a.loc; act a .read r.by_) >>= fun _ => pure r) fun r' w => Cov g ρ st w.f ∧ r' = r :=
    fun r => by_seq (reads_f hF) fun _ => tri_pure fun _ h => ⟨h, rfl⟩
  unfold there
  refine tri_fix (P0 := fun _ => False) (Q0 := fun _ _ => False) (tri_bind (Q := fun _ _ => False) (find_f (f := default)).no fun r => (rest r).no) fun f hc => ?_
  by_cases hu : ∀ x, p.root = .var x → (f.vs.getD x {}).has = .full
  · refine tri_bind (tri_find_no_to hb ht hc hr hs noTo hi hu) fun r => ?_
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
#print axioms tri_idx_core
#print axioms step_onZ_no_to
#print axioms step_on_no_to
#print axioms step_zero_core
#print axioms steps_doom_core
#print axioms step_doom_core
#print axioms steps_on_no_to
#print axioms tri_find_no_to
#print axioms tri_there_no_to
end Ku.Cover
