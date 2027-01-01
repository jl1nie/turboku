import Ku.EventFindCore
import Ku.EventRenewed
import Ku.EventStepToCore
namespace Ku.Cover
open Ku.Base Ku.Judge
set_option autoImplicit true
set_option maxHeartbeats 1000000

/-! Before the first reset there is nothing to ask (`renewed_before_reset`). After one, `Renewed` is asked for. -/

theorem step_onZ_renewed (ht : TypCore c g ρ st) (hb : Tab c g ρ st)
    (hc : Cov g ρ st f) (h : FoundZ g ρ st a r t b)
    (hs : stepTy g.S.D (t,b) s = some (u,b'))
    (late : Ku.G.Renewed c g ρ st f) (hi : ∀ i, s = .elem i → okIdx c i)
    (hk : ∀ i n, s = .in_ i n none → False → ∃ l, st.read a = .ok (.alt i l)) :
    Tri c (fun w => w.f = f) (stepOn p false k r s) fun r' w =>
      w.f = f ∧ Both g ρ st a s r' u b' := by
  by_cases e : s = .to
  · subst s
    rcases h with h | ⟨rfl,h⟩
    · obtain ⟨l,hl,hw⟩ := h.loan
      exact step_to_core ht hb hc h hs ⟨l,hl,hw,fun _ hv _ hr => .inl fun h1 h2 h3 => renewed_ready late hw hv hr h1 h2 h3⟩
    · exact step_zero_core ht hc h hs hi
  · exact step_onZ_no_to ht hb hc h hs e hi hk

theorem steps_on_renewed (hb : Tab c g ρ st) (ht : TypCore c g ρ st) (hc : Cov g ρ st f) (h : FoundZ g ρ st a r t b) (hs : wayTy g.S.D (t, b) l = some (u, b'))
    (late : Ku.G.Renewed c g ρ st f) (hi : ∀ i, .elem i ∈ l → okIdx c i) :
    Tri c (fun w => w.f = f) (stepsOn p false k r l) fun r' w => w.f = f ∧ (Doomed g r' ∨ st.at_ ρ false a l = .stop ∨ ∃ a' st', Same st st' ∧ st.at_ ρ false a l = .ok (a', st') ∧ FoundZ g ρ st' a' r' u b') := by
  induction l generalizing k r t b a st with
  | nil =>
    simp only [wayTy, Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
    exact tri_pure fun w hw => ⟨hw, .inr (.inr ⟨a, st, Same.rfl_, rfl, h⟩)⟩
  | cons s l ih =>
    simp only [wayTy, Option.bind_eq_some_iff] at hs
    obtain ⟨⟨t1, b1⟩, h1, h2⟩ := hs
    refine tri_bind (step_onZ_renewed ht hb hc h h1 late (fun i e => hi i (by rw [e]; exact List.mem_cons_self ..)) (by simp)) fun r1 => tri_pull steps_f fun hg => ?_
    rcases hg with hg | hg
    · exact (steps_doom_core ht hg).post fun _ w hw => ⟨hw.1, .inl hw.2⟩
    rcases hg l with e | ⟨a1, st1, hst, e, h3⟩
    · exact steps_f.post fun _ w hw => ⟨hw, .inr (.inl e)⟩
    · refine (ih (hst.tab hb) (ht.same hst) (hst.cov hc) h3 h2 (renewed_same hst late) fun i e => hi i (List.mem_cons_of_mem _ e)).post fun r2 w hw => ⟨hw.1, ?_⟩
      rw [e]
      rcases hw.2 with e2 | e2 | ⟨a2, st2, h4, h5, h6⟩
      · exact .inl e2
      · exact .inr (.inl e2)
      · exact .inr (.inr ⟨a2, st2, hst.trans h4, h5, h6⟩)

theorem tri_find_renewed (hb : Tab c g ρ st) (ht : TypCore c g ρ st) (hc : Cov g ρ st f) (hr : Rooted g ρ p.root) (hs : wayTy g.S.D (rootTy c p.root, false) p.way = some (t, b))
    (late : Ku.G.Renewed c g ρ st f) (hi : ∀ i, .elem i ∈ p.way → okIdx c i) (hu : ∀ x, p.root = .var x → (f.vs.getD x {}).has = .full) :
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
    refine tri_bind (steps_on_renewed hb ht hc (.inl hh) hs late hi) fun r => tri_bind (Q := fun _ w => w.f = f ∧ _) (tri_pull (Q0 := fun _ w => w.f = f) (forM_touch.post fun _ _ h => h.1) fun h => forM_touch.post fun _ _ h' => ⟨h'.1, h.resolve_left fun ⟨l, h1, h2⟩ => h2 (ht.hot _ (h'.2 l h1))⟩) fun _ => tri_pure fun w hw => ⟨hw.1, ?_⟩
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

theorem tri_there_renewed (hb : Tab c g ρ st) (ht : TypCore c g ρ st) (hr : Rooted g ρ p.root) (hs : wayTy g.S.D (rootTy c p.root, false) p.way = some (t, b))
    (hi : ∀ i, .elem i ∈ p.way → okIdx c i) :
    Tri c (fun w => Cov g ρ st w.f ∧ Ku.G.Renewed c g ρ st w.f) (there p) fun r w => Cov g ρ st w.f ∧ Finds g ρ st p r t b := by
  have hF : ∀ f f', Less f f' → Cov g ρ st f → Cov g ρ st f' := fun _ _ h => h.cov
  have rest : ∀ r : Found, Tri c (fun w => Cov g ρ st w.f) ((r.at_.forM fun a => do usableAt a.loc; act a .read r.by_) >>= fun _ => pure r) fun r' w => Cov g ρ st w.f ∧ r' = r :=
    fun r => by_seq (reads_f hF) fun _ => tri_pure fun _ h => ⟨h, rfl⟩
  unfold there
  refine tri_fix (F := fun f => Cov g ρ st f ∧ Ku.G.Renewed c g ρ st f) (P0 := fun _ => False) (Q0 := fun _ _ => False) (tri_bind (Q := fun _ _ => False) (find_f (f := default)).no fun r => (rest r).no) fun f h => ?_
  obtain ⟨hc,late⟩ := h
  by_cases hu : ∀ x, p.root = .var x → (f.vs.getD x {}).has = .full
  · refine tri_bind (tri_find_renewed hb ht hc hr hs late hi hu) fun r => ?_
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

theorem tri_find_before_reset (hb : Tab c g ρ st) (ht : TypCore c g ρ st) (hc : Cov g ρ st f) (hr : Rooted g ρ p.root) (hs : wayTy g.S.D (rootTy c p.root, false) p.way = some (t, b))
    (old : f.old = false) (hi : ∀ i, .elem i ∈ p.way → okIdx c i) (hu : ∀ x, p.root = .var x → (f.vs.getD x {}).has = .full) :
    Tri c (fun w => w.f = f) (find p) fun r w => w.f = f ∧ Finds g ρ st p r t b :=
  tri_find_renewed hb ht hc hr hs (renewed_before_reset old) hi hu

theorem tri_there_before_reset (hb : Tab c g ρ st) (ht : TypCore c g ρ st) (hr : Rooted g ρ p.root) (hs : wayTy g.S.D (rootTy c p.root, false) p.way = some (t, b))
    (hi : ∀ i, .elem i ∈ p.way → okIdx c i) :
    Tri c (fun w => Cov g ρ st w.f ∧ w.f.old = false) (there p) fun r w => Cov g ρ st w.f ∧ Finds g ρ st p r t b :=
  (tri_there_renewed hb ht hr hs hi).pre fun _ h => ⟨h.1, renewed_before_reset h.2⟩

end Ku.Cover
