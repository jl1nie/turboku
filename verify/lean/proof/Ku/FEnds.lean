import Ku.EventBegin
import Ku.EventFInduction
import Ku.EventJoin
import Ku.EventLiveEnd

/-! # `end_`, `turn`, `fail`: names end -/

namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def endsJ (l : List Nat) (gone : List (Nat × Bool)) : J Unit := do
  cleanJ gone
  for x in l do
    if (← vf x).has != .none && !(← vf x).free then if ← isOwned (← ty x) then err s!"R2 {x} ends and is not cleaned up"
    setV x {}
    unsay x
    write { loc := .var x } .gone
    loses x
    upd fun f => { f with marks := f.marks.map fun m => { m with young := m.young.filter (· != .var x), sure := m.sure.filter (· != x) } }

theorem end_judge {node : Ku.Mean.Node} {l : List Nat}
    (h : node.what = .end_ l) (gone : List (Nat × Bool)) :
    Ku.Judge.does node (some gone) = endsJ l gone := by
  unfold Ku.Judge.does endsJ cleanJ
  rw [h]
  rfl

theorem turn_judge {node : Ku.Mean.Node} {l : List Nat}
    (h : node.what = .turn l) (gone : List (Nat × Bool)) :
    Ku.Judge.does node (some gone) = endsJ l gone := by
  unfold Ku.Judge.does endsJ cleanJ
  rw [h]
  rfl

theorem fail_judge {node : Ku.Mean.Node} {l : List Nat}
    (h : node.what = .fail l) (gone : List (Nat × Bool)) :
    Ku.Judge.does node (some gone) = endsJ l gone := by
  unfold Ku.Judge.does endsJ cleanJ
  rw [h]
  rfl

theorem end_machine {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {l : List Nat} {ρ : Env} {st : St}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .end_ l ∨ e.what = .turn l ∨ e.what = .fail l) :
    step pr rest n (.ev k i ρ) st = (do
      let (_, s) ← rest (.vars e.gone ρ) st
      onE rest k e (ρ.ends s l) ρ) := by
  rw [step_ev hf he]
  rcases hw with hw | hw | hw <;> simp only [evE, hw]

theorem left_same {o : Nat} {s s1 s2 : St} (hs : Same s s1)
    (hl : Left o s1 s2) : Left o s s2 := by
  exact ⟨fun i b hb => hl.objs i b (by rw [hs.objs]; exact hb),
    fun i b hb => by rw [← hs.objs]; exact hl.back i b hb,
    hl.asked.trans hs.asked⟩

/-- A single actual Env.ends is E's Left, including the bookkeeping of
lost owners before killing the object. Ownership absence is separate. -/
theorem ends_one_left {st : St} {ρ : Env} {x o : Nat}
    (h : ρ.lookup x = some o) : Left o st (ρ.ends st [x]) := by
  simp only [Env.ends, List.filterMap_cons, h, List.filterMap_nil,
    List.foldl_cons, List.foldl_nil]
  change Left o st ((match st.objs[o]? with
    | some b => if b.live then st.loses b.val else st
    | none => st).kill fun i _ => [o].contains i)
  cases hb : st.objs[o]? with
  | none => simpa only [List.contains_cons, List.contains_nil, Bool.or_false] using (kill_left (o := o) (st := st))
  | some b =>
    by_cases hl : b.live = true
    · simp only [hl, ite_true]
      exact left_same (same_loses (st := st) (v := b.val)) (by simpa only [List.contains_cons, List.contains_nil, Bool.or_false] using (kill_left (o := o) (st := st.loses b.val)))
    · simp only [hl, Bool.false_eq_true, ite_false]
      simpa only [List.contains_cons, List.contains_nil, Bool.or_false] using (kill_left (o := o) (st := st))

theorem ends_one_cov {c : Cx} {g : Call} {ρ : Env} {st : St}
    {x o : Nat} {f f' : Fact}
    (hc : Cov g ρ st f) (h : ρ.lookup x = some o) (lone : Lone g ρ x o)
    (tab : Tab c g ρ st) (went : Went x f f')
    (aside : Aside g ρ (ρ.ends st [x]) f') :
    Cov g ρ (ρ.ends st [x]) f' :=
  gone_cov hc (ends_one_left h) lone tab went aside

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
    · intro stale old hg
      refine h3 (by rw [← r1]; exact stale) (by rw [← r2,← r3]; exact old) (hg.imp (fun ⟨safe,hq⟩ => ⟨?_,hq⟩) id)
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

end Ku.Event
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem ends_is_back {g : Call} {ρ : Env} {st : St} {l : List Nat}
    {loc : Loc} {i : Nat} (h : Is g ρ (ρ.ends st l) loc i) : Is g ρ st loc i := by
  cases loc <;> try exact h
  obtain ⟨b,hb,ha⟩ := h
  obtain ⟨a,ha',hA,_,_⟩ := ends_back hb
  exact ⟨a,ha',by rw [← hA]; exact ha⟩

theorem ends_lies_back {g : Call} {ρ : Env} {st : St} {l : List Nat}
    {loc : Loc} {v : Val} (h : Lies g ρ (ρ.ends st l) loc v) : Lies g ρ st loc v := by
  cases loc with
  | out x d =>
    obtain ⟨r,b,hr,hb,hl,hv⟩ := h
    obtain ⟨a,ha,_,hv',hle⟩ := ends_back hb
    exact ⟨r,a,hr,ha,hle hl,by rw [← hv']; exact hv⟩
  | _ =>
    all_goals
      obtain ⟨o,b,hi,hb,hl,hv⟩ := h
      obtain ⟨a,ha,_,hv',hle⟩ := ends_back hb
      exact ⟨o,a,ends_is_back hi,ha,hle hl,hv.trans hv'⟩

/-- I: ending local names cannot end the globals or object zero. -/
def EndLocal (g : Call) (ρ : Env) (l : List Nat) : Prop :=
  ∀ x ∈ l, ∀ o, ρ.lookup x = some o → g.globs ≤ o ∧ o ≠ 0

theorem ends_tab {c : Cx} {g : Call} {ρ : Env} {st : St} {l : List Nat}
    (ht : Tab c g ρ st) : Tab c g ρ (ρ.ends st l) :=
  ⟨fun n v h r hr => ht.globs n v (ends_lies_back h) r hr,
    fun v h r hr => ht.nodes v (ends_lies_back h) r hr,ht.only,ht.onlyN, ht.far⟩

theorem end_after {c : Cx} {i : Nat} {w : W} {e : Ev} {l : List Nat}
    (hj : (c.f.evs.getD i default).what = .end_ l)
    (gone : c.f.gone.map (·.getD i []) = some e.gone) :
    judgeAfter c i w = ((endsJ l e.gone c) (reset w i)).2 := by
  unfold judgeAfter reset
  rw [gone,end_judge hj]
  rfl

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem turn_after {c : Cx} {i : Nat} {w : W} {e : Ev} {l : List Nat}
    (hj : (c.f.evs.getD i default).what = .turn l)
    (gone : c.f.gone.map (·.getD i []) = some e.gone) :
    judgeAfter c i w = ((endsJ l e.gone c) (reset w i)).2 := by
  unfold judgeAfter reset
  rw [gone,turn_judge hj]
  rfl

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem fail_after {c : Cx} {i : Nat} {w : W} {e : Ev} {l : List Nat}
    (hj : (c.f.evs.getD i default).what = .fail l)
    (gone : c.f.gone.map (·.getD i []) = some e.gone) :
    judgeAfter c i w = ((endsJ l e.gone c) (reset w i)).2 := by
  unfold judgeAfter reset
  rw [gone,fail_judge hj]
  rfl

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem endOne_more_none {c : Cx} {x : Nat} :
    Tri c (fun _ => True) (endOneJ x) fun _ w => w.f.more = none := by
  unfold endOneJ
  refine by_seq endGuard_tri fun _ => ?_
  refine by_seq (tri_upd (fun _ _ => trivial)) fun _ => ?_
  refine by_seq (tri_upd (fun _ _ => trivial)) fun _ => ?_
  have h : Tri c (fun _ => True) (act {loc := .var x} .gone) fun _ w => w.f.more = none :=
    tri_act (F := fun _ => True) (G := fun f => f.more = none)
      (fun _ _ _ => by simp [Cx.actOn])
  refine tri_bind h fun _ => ?_
  refine by_seq ?_ fun _ => tri_upd fun _ h => h
  unfold loses
  exact by_read (tri_upd fun _ h => h)

theorem endRun_more_none {c : Cx} {l : List Nat} {w : W}
    (h : l ≠ []) (ok : Ok c (endRun c l w)) :
    (endRun c l w).f.more = none := by
  induction l generalizing w with
  | nil => contradiction
  | cons x xs ih =>
    rw [endRun_cons] at ok ⊢
    cases xs with
    | nil => exact endOne_more_none.spec w trivial ok
    | cons y ys => exact ih (by simp) ok

theorem ends_typ_core {c : Cx} {g : Call} {ρ : Env} {st : St} {l : List Nat}
    (ht : TypCore c g ρ st) (local_ : EndLocal g ρ l) : TypCore c g ρ (ρ.ends st l) := by
  refine ⟨ht.mine,ht.inner,ht.hot,ht.asks,ht.D,?_,ht.vars,?_,?_,ht.globTy,ht.text,ht.globs,ht.entry⟩
  · refine ⟨?_,?_,?_⟩
    · intro o b hb
      obtain ⟨a,ha,_,hv,_⟩ := ends_back hb
      rw [hv]; exact ht.typed.fits o a ha
    · intro o b hb
      obtain ⟨a,ha,har,_,_⟩ := ends_back hb
      rw [har]; exact ht.typed.node o a ha
    · intro o b hb htext
      obtain ⟨a,ha,_,_,_⟩ := ends_back hb
      exact ht.typed.text o a ha htext
  · intro n hn
    obtain ⟨b,hb,hl,hv⟩ := ht.full n hn
    refine ⟨b,?_,hl,hv⟩
    rw [ends_keep]
    · exact hb
    · intro hm
      obtain ⟨x,hx,ho⟩ := List.mem_filterMap.mp hm
      have := (local_ x hx n ho).1
      omega
  · obtain ⟨b,hb,hl⟩ := ht.first
    refine ⟨b,?_,hl⟩
    rw [ends_keep]
    · exact hb
    · intro hm
      obtain ⟨x,hx,ho⟩ := List.mem_filterMap.mp hm
      exact (local_ x hx 0 ho).2 rfl

/-- The three end-like instructions share the same actual cleanup and
machine ends. The I condition is about the actual resulting fact,
not about an arbitrary successor state. -/
theorem event_ends_core {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {M : Form} {g : Call} {w : W} {l : List Nat}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (matching : (e.what = .end_ l ∧ ((M.cx k).f.evs.getD i default).what = .end_ l) ∨
      (e.what = .turn l ∧ ((M.cx k).f.evs.getD i default).what = .turn l) ∨
      (e.what = .fail l ∧ ((M.cx k).f.evs.getD i default).what = .fail l))
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (ok : Ok (M.cx k) ((cleanJ e.gone (M.cx k)) (reset w i)).2)
    (okEnd : Ok (M.cx k) (judgeAfter (M.cx k) i w))
    (clean : CoreCleanRule M.S (M.cx k) k rest g ρ st (reset w i) e.gone (M.dead k i))
    (rules : ∀ g' v s, Grown g g' → rest (.vars e.gone ρ) st = .ok (v,s) → AtCore (M.cx k) g' ρ s ((cleanJ e.gone (M.cx k)) (reset w i)).2.f → Live M.S g' k ρ s (M.dead k i) →
      EndRules (M.cx k) g' ρ l s ((cleanJ e.gone (M.cx k)) (reset w i)).2)
    (local_ : ∀ g', Grown g g' → EndLocal g' ρ l)
    (dead : DeadEdges M k e (M.dead k i ++ l))
    (guard : CoreGuardRule (M.cx k) ρ e (judgeAfter (M.cx k) i w).f)
    (selected : CoreSelectedRule (M.cx k) i w ρ e)
    (edge : CoreEdgeRule M rest k i w g ρ) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  have hw : e.what = .end_ l ∨ e.what = .turn l ∨ e.what = .fail l := by
    rcases matching with h | h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr h.1)
  have after : judgeAfter (M.cx k) i w = ((endsJ l e.gone (M.cx k)) (reset w i)).2 := by
    rcases matching with h | h | h
    · exact end_after h.2 gone
    · exact turn_after h.2 gone
    · exact fail_after h.2 gone
  rw [end_machine hf he hw]
  refine Safe.bind (clean h live ok) fun (v,s) actual ⟨g',hg,ha,hl⟩ => ?_
  have eq := after.trans (endsJ_fact (M.cx k) (reset w i) l e.gone)
  have hr := rules g' v s hg actual ha hl
  have hcov := ends_loop_cov ha.cov (eq ▸ okEnd) hr
  have htyp := ends_typ_core ha.typ (local_ g' hg)
  have htab := ends_tab (l := l) ha.tab
  have hm : More g' ρ (ρ.ends s l) (judgeAfter (M.cx k) i w).f := by
    cases l with
    | nil =>
      have same : (ρ.ends s []).objs = s.objs := by
        simp only [Env.ends,List.filterMap_nil,List.foldl_nil,St.kill,List.contains_nil,Bool.false_eq_true,ite_false]
        apply List.ext_getElem?
        intro i
        simp [List.getElem?_mapIdx]
      rw [eq]
      change More g' ρ (ρ.ends s []) ((cleanJ e.gone (M.cx k)) (reset w i)).2.f
      exact ha.more.same_objects same
    | cons x xs =>
      apply More.none
      rw [eq]
      exact endRun_more_none (by simp) (eq ▸ okEnd)
  exact on_core_live_dead hg ⟨congrArg W.f eq.symm ▸ hcov,htyp,htab,hm⟩
    (hl.ends (l := l)) dead guard selected edge
    (by intro p hp; rcases hw with hw | hw | hw <;> rw [hw] at hp <;> cases hp)

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000

def endName : Theorems.Name → Bool
  | .end_ | .turn | .fail => true
  | _ => false

structure EndSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  l : List Nat
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  matching : (e.what = .end_ l ∧ ((B.M.cx k).f.evs.getD i default).what = .end_ l) ∨
    (e.what = .turn l ∧ ((B.M.cx k).f.evs.getD i default).what = .turn l) ∨
    (e.what = .fail l ∧ ((B.M.cx k).f.evs.getD i default).what = .fail l)
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  ok : Ok (B.M.cx k) ((cleanJ e.gone (B.M.cx k)) (reset w i)).2
  okEnd : Ok (B.M.cx k) (judgeAfter (B.M.cx k) i w)
  clean : CoreCleanRule B.M.S (B.M.cx k) k rest g ρ st (reset w i) e.gone (B.M.dead k i)
  rules : ∀ g' v s, Grown g g' → rest (.vars e.gone ρ) st = .ok (v,s) → AtCore (B.M.cx k) g' ρ s ((cleanJ e.gone (B.M.cx k)) (reset w i)).2.f → Live B.M.S g' k ρ s (B.M.dead k i) →
    EndRules (B.M.cx k) g' ρ l s ((cleanJ e.gone (B.M.cx k)) (reset w i)).2
  local_ : ∀ g', Grown g g' → EndLocal g' ρ l
  dead : DeadEdges B.M.toForm k e (B.M.dead k i ++ l)
  guard : CoreGuardRule (B.M.cx k) ρ e (judgeAfter (B.M.cx k) i w).f
  selected : CoreSelectedRule (B.M.cx k) i w ρ e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem end_event_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : EndSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge := scoped_core_edge ih ent scope site.facts site.next (g := g) (ρ := ρ)
  exact event_ends_core site.hf site.he site.matching site.gone ha h.2.1 site.ok site.okEnd
    site.clean site.rules site.local_ site.dead site.guard site.selected edge

def EndSites (B : ScopedBoundary) (pr : Prog) : Prop :=
  ∀ rest, B.inv.does rest → B.also rest → ∀ k i ρ st g m,
    k ∈ B.scope → Theorems.what pr k i = some m → endName m = true →
    LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i) →
    B.entry k g ρ → B.Names k i ρ st →
    ∃ w, Nonempty (EndSite B pr rest k i ρ st g w)

theorem end_name_event {B : ScopedBoundary} {pr : Prog} (steady : Steady B pr)
    (sites : EndSites B pr) {m : Theorems.Name} (end_ : endName m = true) :
    B.Keeps pr m :=
  site_name_event steady (Site := EndSite B pr)
    (fun rest ih also k i ρ st g scope hm h ent names => sites rest ih also k i ρ st g m scope hm end_ h ent names)
    fun _ _ _ _ _ _ _ _ ih ent scope h site => end_event_induction ih ent scope h site

end Ku.Event.Revised
