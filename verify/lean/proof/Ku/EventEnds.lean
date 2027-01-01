import Ku.EventEnd
import Ku.EventBegin

namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem ends_fold_same {α : Type} {f : St → α → St}
    (h : ∀ s x, Same s (f s x)) (l : List α) (st : St) :
    Same st (l.foldl f st) := by
  induction l generalizing st with
  | nil => exact Same.rfl_
  | cons x xs ih => exact (h st x).trans (ih (f st x))

theorem ends_losses_same (st : St) (l : List Nat) :
    Same st (l.foldl (fun s o => match s.objs[o]? with
      | some b => if b.live then s.loses b.val else s
      | none => s) st) := by
  apply ends_fold_same
  intro s o
  split
  · split
    · exact same_loses
    · exact Same.rfl_
  · exact Same.rfl_

theorem same_kill {s s' : St} (h : Same s s') (p : Nat → Obj → Bool) :
    Same (s.kill p) (s'.kill p) :=
  ⟨by simp [St.kill,h.objs],h.now,h.last,h.asked,h.small⟩

def endKill (st : St) (ρ : Env) (l : List Nat) : St :=
  st.kill fun i _ => (l.filterMap fun x => ρ.lookup x).contains i

theorem ends_same_kill (st : St) (ρ : Env) (l : List Nat) :
    Same (endKill st ρ l) (ρ.ends st l) :=
  same_kill (ends_losses_same st (l.filterMap (fun x => ρ.lookup x))) _

theorem kill_union (st : St) (a b : Nat → Bool) :
    Same (st.kill fun i _ => a i || b i)
      ((st.kill fun i _ => a i).kill fun i _ => b i) := by
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  apply List.ext_getElem?
  intro n
  simp only [St.kill,List.getElem?_mapIdx]
  cases hn : st.objs[n]? with
  | none => rfl
  | some obj =>
    by_cases ha : a n = true <;> by_cases hb : b n = true <;> simp [ha,hb]

theorem endKill_append (st : St) (ρ : Env) (l r : List Nat) :
    Same (endKill st ρ (l ++ r)) (endKill (endKill st ρ l) ρ r) := by
  unfold endKill
  simp only [List.filterMap_append,List.contains_append]
  exact kill_union st _ _

theorem ends_cons_same (st : St) (ρ : Env) (x : Nat) (l : List Nat) :
    Same (ρ.ends st (x::l)) (ρ.ends (ρ.ends st [x]) l) := by
  have h1 := (ends_same_kill st ρ (x::l)).symm
  have h2 := endKill_append st ρ [x] l
  have h3 := same_kill (ends_same_kill st ρ [x]) (fun i _ => (l.filterMap (fun x => ρ.lookup x)).contains i)
  have h4 := ends_same_kill (ρ.ends st [x]) ρ l
  exact h1.trans (h2.trans (h3.trans h4))

theorem ends_absent_same {st : St} {ρ : Env} {x : Nat} (h : ρ.lookup x = none) :
    Same st (ρ.ends st [x]) := by
  have h1 : Same st (endKill st ρ [x]) := by
    refine ⟨?_,rfl,rfl,rfl,rfl⟩
    apply List.ext_getElem?
    intro i
    simp [endKill,St.kill,h,List.getElem?_mapIdx]
  exact h1.trans (ends_same_kill st ρ [x])

def endGuard (x : Nat) : J Unit := do
  if (← vf x).has != .none && !(← vf x).free then
    if ← isOwned (← ty x) then err s!"R2 {x} ends and is not cleaned up"

def endOneJ (x : Nat) : J Unit := do
  endGuard x
  setV x {}
  unsay x
  write {loc := .var x} .gone
  loses x
  upd fun f => { f with marks := f.marks.map fun m =>
    {m with young := m.young.filter (· != .var x), sure := m.sure.filter (· != x)} }

/-- Explicit guard sequencing. -/
theorem endGuard_then {α : Type} (x : Nat) (tail : J α) :
    (do
      if (← vf x).has != .none && !(← vf x).free then
        if ← isOwned (← ty x) then err s!"R2 {x} ends and is not cleaned up"
      tail) = (do endGuard x; tail) := by
  unfold endGuard vf isOwned ty ofD
  funext c w
  simp [bind,ReaderT.bind,StateT.bind,read,pure,ReaderT.pure,StateT.pure,
    readThe,MonadReaderOf.read,ReaderT.read,get,getThe,MonadStateOf.get,
    liftM,monadLift,MonadLift.monadLift,StateT.get]
  by_cases h : ¬(w.f.vs[x]?.getD {}).has = .none ∧ (w.f.vs[x]?.getD {}).free = false
  · simp [h,bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure]
    split <;> rfl
  · simp [h]; rfl

theorem forIn_unit_event {α : Type} (l : List α) (m : α → J Unit) :
    (do for x in l do m x : J Unit) = l.forM m := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forIn_cons,bind_assoc,pure_bind]
    have he := congrArg (fun n : J Unit => m x >>= fun _ => n) ih
    change _ = (do m x; xs.forM m)
    simpa only [bind_assoc] using he

theorem endsJ_loop (l : List Nat) (gone : List (Nat × Bool)) :
    endsJ l gone = (do cleanJ gone; l.forM endOneJ) := by
  have hbody : (fun x (_ : PUnit) => (do
      if (← vf x).has != .none && !(← vf x).free then
        if ← isOwned (← ty x) then err s!"R2 {x} ends and is not cleaned up"
      setV x {}
      unsay x
      write {loc := .var x} .gone
      loses x
      upd fun f => { f with marks := f.marks.map fun m =>
        {m with young := m.young.filter (· != .var x), sure := m.sure.filter (· != x)} }
      pure (ForInStep.yield PUnit.unit) : J (ForInStep PUnit))) =
    (fun x (_ : PUnit) => (do endOneJ x; pure (ForInStep.yield PUnit.unit) : J (ForInStep PUnit))) := by
    funext x u
    rw [endGuard_then]
    simp only [endOneJ,bind_assoc]
  unfold endsJ
  rw [← forIn_unit_event, hbody]

theorem endGuard_tri {c : Cx} {x : Nat} {P : W → Prop} :
    Tri c P (endGuard x) fun _ w => P w := by
  unfold endGuard
  refine by_vf fun _ => by_vf fun _ => tri_ite (fun _ => ?_) fun _ => tri_pure fun _ h => h.2.2
  refine by_ty ?_
  refine by_look ⟨_,fun _ => rfl⟩ fun b => tri_ite (fun _ => tri_err) fun _ => tri_pure fun _ h => h.2.2

theorem went_nums {f f' : Fact} {x : Nat} (h : Went x f f') (n : Num.State) :
    Went x f { f' with nums := n } :=
  ⟨h.size,h.vs,h.it,h.outs,h.flags,h.rest,h.asked⟩
theorem went_marks {f f' : Fact} {x : Nat} (h : Went x f f') (m : List MF) :
    Went x f { f' with marks := m } :=
  ⟨h.size,h.vs,h.it,h.outs,h.flags,h.rest,h.asked⟩

theorem endOne_tri {c : Cx} {f : Fact} {H : List VF} {x : Nat} :
    Tri c (fun w => w.f = f ∧ w.held = H) (endOneJ x) fun _ w =>
      Went x f w.f ∧ w.held = H := by
  unfold endOneJ
  refine by_seq endGuard_tri fun _ => ?_
  have he : (do
    setV x {}
    unsay x
    write {loc := .var x} .gone
    loses x
    upd fun f => { f with marks := f.marks.map fun m =>
      {m with young := m.young.filter (· != .var x), sure := m.sure.filter (· != x)} } : J Unit) =
    (do
    unsay x
    setV x {has := .none}
    act {loc := .var x} .gone
    loses x
    upd fun f => { f with marks := f.marks.map fun m =>
      {m with young := m.young.filter (· != .var x), sure := m.sure.filter (· != x)} } : J Unit) := by
    have h := congrArg (fun m : J Unit => m >>= fun _ => do
      act {loc := .var x} .gone
      loses x
      upd fun f => { f with marks := f.marks.map fun m =>
        {m with young := m.young.filter (· != .var x), sure := m.sure.filter (· != x)} }) (begin_reorder x)
    simpa only [write,bind_assoc] using h
  rw [he]
  have hpre : Tri c (fun w => w.f = f ∧ w.held = H)
      (do unsay x; setV x {has := .none}; act {loc := .var x} .gone)
      (fun _ w => Went x f w.f ∧ w.held = H) :=
    (tri_leaves (c := c) (f := f) (H := H) (y := x)).post fun _ _ h => ⟨h.1,h.2.1⟩
  have htail : Tri c (fun w => Went x f w.f ∧ w.held = H)
      (do loses x; upd fun f => { f with marks := f.marks.map fun m =>
        {m with young := m.young.filter (· != .var x), sure := m.sure.filter (· != x)} })
      (fun _ w => Went x f w.f ∧ w.held = H) := by
    refine by_seq ?_ fun _ => tri_upd fun w h => ⟨went_marks h.1 _,h.2⟩
    unfold loses
    refine by_read (tri_upd fun w h => ⟨went_nums h.1 _,h.2⟩)
  simpa only [bind_assoc] using (tri_bind hpre fun _ => htail)

/-- When the name was never allocated in this execution, the E fact
invalidation still applies. No object is changed. -/
theorem absent_went_cov {g : Call} {ρ : Env} {st : St} {x : Nat}
    {f f' : Fact} (hc : Cov g ρ st f) (fresh : ρ.lookup x = none)
    (hw : Went x f f') (aside : Aside g ρ st f') :
    Cov g ρ st f' := by
  obtain ⟨r1,r2,r3,r4⟩ := hw.rest
  refine ⟨by rw [hw.size]; exact hc.size,?_,?_,?_,aside.1.marks,aside.1.made,aside.1.classes,?_,?_,aside.2,aside.1.last,?_⟩
  · intro y hy
    have hn : y ≠ x := by rintro rfl; exact hw.it hy
    exact hc.there y (by rw [← has_of_less (hw.vs y hn).1 (.inl hy)]; exact hy)
  · intro y o b hy hb hl
    have hn : y ≠ x := by rintro rfl; rw [fresh] at hy; cases hy
    exact (hw.vs y hn).1.val (hc.vars y o b hy hb hl)
  · intro y d v hot hL r hr
    obtain ⟨a,h1,h2,h3⟩ := hc.outs y d v hot hL r hr
    refine ⟨a,?_,h2,?_⟩
    · rcases h1 with h | ⟨u,hu,ha⟩
      · exact .inl h
      · obtain ⟨u',hu',hLess,_⟩ := hw.outs _ _ hu
        exact .inr ⟨u',hu',by rw [hLess.1]; exact ha⟩
    · intro stale old safe
      refine h3 (by rw [← r1]; exact stale) (by rw [← r2,← r3]; exact old) ?_
      intro u w hu hbad
      obtain ⟨u',hu',hLess,_⟩ := hw.outs _ _ hu
      rcases hLess.2.2 with h | ⟨w',h⟩
      · exact safe u' w hu' (h.trans hbad)
      · exact safe u' w' hu' h
  · intro y l he
    obtain ⟨_,l',hl',h⟩ := hw.flags y l he
    have hf := hc.flags y l' hl'
    rcases h with ⟨rfl,rfl⟩ | ⟨k,k',rfl,rfl,hk⟩
    · exact hf
    · intro n hn hn0 z hz
      exact hf n hn hn0 z (hk z hz).1
  · rw [r1,r2,r3,r4]
    exact hc.stale
  · rcases hw.asked with e | ⟨e,_⟩
    · rw [e]; trivial
    · rw [e]; exact hc.asked

/-- Per-variable obligations of G/H/I: alias/table conditions and the
mark/number portion of Cov, not Cov or machine safety itself. -/
structure EndEvidence (c : Cx) (g : Call) (ρ : Env) (st : St)
    (w : W) (x : Nat) : Prop where
  present : ∀ o, ρ.lookup x = some o → Lone g ρ x o ∧ Tab c g ρ st
  aside : Aside g ρ (ρ.ends st [x]) ((endOneJ x c) w).2.f

theorem endOne_cov {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {x : Nat} (hc : Cov g ρ st w.f) (ok : Ok c ((endOneJ x c) w).2)
    (ev : EndEvidence c g ρ st w x) :
    Cov g ρ (ρ.ends st [x]) ((endOneJ x c) w).2.f := by
  have hj := (endOne_tri (c := c) (f := w.f) (H := w.held) (x := x)).spec w ⟨rfl,rfl⟩ ok
  cases he : ρ.lookup x with
  | none => exact absent_went_cov ((ends_absent_same he).cov hc) he hj.1 ev.aside
  | some o => exact ends_one_cov hc he (ev.present o he).1 (ev.present o he).2 hj.1 ev.aside

def endRun (c : Cx) (l : List Nat) (w : W) : W := ((l.forM endOneJ) c w).2
theorem endRun_cons (c : Cx) (x : Nat) (l : List Nat) (w : W) :
    endRun c (x::l) w = endRun c l ((endOneJ x c) w).2 := rfl

/-- Recursively require only the per-variable side conditions. -/
def EndRules (c : Cx) (g : Call) (ρ : Env) : List Nat → St → W → Prop
  | [], _, _ => True
  | x::l, st, w =>
    EndEvidence c g ρ st w x ∧ EndRules c g ρ l (ρ.ends st [x]) ((endOneJ x c) w).2

theorem endRun_ok {c : Cx} (l : List Nat) :
    ∀ w, Ok c (endRun c l w) → Ok c w := by
  induction l with
  | nil => intro w h; exact h
  | cons x l ih =>
    intro w h
    rw [endRun_cons] at h
    exact (endOne_tri (c := c) (f := w.f) (H := w.held) (x := x)).mono w (ih _ h)

theorem ends_loop_cov {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W} {l : List Nat}
    (hc : Cov g ρ st w.f) (ok : Ok c (endRun c l w))
    (rules : EndRules c g ρ l st w) :
    Cov g ρ (ρ.ends st l) (endRun c l w).f := by
  induction l generalizing st w with
  | nil =>
    have h : Same st (ρ.ends st []) := by
      refine ⟨?_,rfl,rfl,rfl,rfl⟩
      apply List.ext_getElem?
      intro i
      simp [Env.ends,St.kill,List.getElem?_mapIdx]
    exact h.cov hc
  | cons x l ih =>
    rw [endRun_cons] at ok ⊢
    obtain ⟨e,tail⟩ := rules
    have h1 := endOne_cov hc (endRun_ok l _ ok) e
    have h2 := ih h1 ok tail
    exact (ends_cons_same st ρ x l).symm.cov h2

theorem endsJ_fact (c : Cx) (w : W) (l : List Nat) (gone : List (Nat × Bool)) :
    ((endsJ l gone c) w).2 = endRun c l ((cleanJ gone c) w).2 := by
  rw [endsJ_loop]
  rfl

/-- All three end-like events share the actual machine and judge steps.
The per-variable G/H/I interfaces are EndRules, whose proof does not
assume the Cov of the entire list. -/
theorem event_ends {pr : Prog} {rest : Rest} {fuel k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {l : List Nat}
    {c : Cx} {g : Call} {w : W} {Q : Val × St → Prop}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .end_ l ∨ e.what = .turn l ∨ e.what = .fail l)
    (hc : Cov g ρ st w.f)
    (okClean : Ok c ((cleanJ e.gone c) w).2)
    (okEnds : Ok c ((endsJ l e.gone c) w).2)
    (clean : CleanRule c rest g ρ st w e.gone)
    (rules : ∀ g' s, EndRules c g' ρ l s ((cleanJ e.gone c) w).2)
    (guard : ∀ s, GuardRule ρ s e)
    (edge : ∀ g', EdgeRule rest k e g' ρ ((endsJ l e.gone c) w).2.f Q) :
    Safe (step pr rest fuel (.ev k i ρ) st) Q := by
  rw [end_machine hf he hw]
  refine Safe.bind (clean hc okClean) (fun (_,s) _ ⟨g',hcov⟩ => ?_)
  have ok : Ok c (endRun c l ((cleanJ e.gone c) w).2) := by rwa [← endsJ_fact]
  have hcov' := ends_loop_cov hcov ok (rules g' s)
  rw [← endsJ_fact] at hcov'
  exact on_cov hcov' (edge g') (guard (ρ.ends s l))
    (by intro p hp; rcases hw with hw | hw | hw <;> rw [hw] at hp <;> cases hp)

#print axioms endsJ_fact
#print axioms event_ends

#print axioms absent_went_cov
#print axioms endOne_cov
#print axioms endRun_cons
#print axioms endRun_ok
#print axioms ends_loop_cov
#print axioms endGuard_then
#print axioms forIn_unit_event

#print axioms endsJ_loop
#print axioms endGuard_tri
#print axioms went_nums
#print axioms went_marks
#print axioms endOne_tri

#print axioms ends_fold_same
#print axioms same_kill
#print axioms ends_same_kill
#print axioms kill_union
#print axioms endKill_append
#print axioms ends_cons_same
#print axioms ends_absent_same
end Ku.Event
