import Ku.EventOpenCommute
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem tri_touch_fact_now {c : Cx} {l : Loc} {f : Fact} {now : Nat} :
    Tri c (fun w => w.f = f ∧ w.now = now) (touch l) fun _ w => w.f = f ∧ w.now = now := by
  unfold touch
  refine by_mineB (by_cloB (tri_ite (fun _ => ?_) fun _ => tri_pure fun _ h => h))
  exact tri_tell (fun s => ⟨fun _ h => mem_un.mpr (.inl h), fun _ h => h,
    fun _ h => h, fun _ h => h, fun _ h => h⟩) fun _ h _ => h

theorem tri_act_read_exact {c : Cx} {a : Loan} {by_ : List Nat} {f : Fact} {now : Nat} :
    Tri c (fun w => w.f = f ∧ w.now = now) (act a .read by_)
      fun _ w => w.f = c.actOn now a .read by_ true f ∧ w.now = now := by
  unfold act
  refine by_seq ((tri_told' (F := fun w => w.f = f ∧ w.now = now) fun _ _ h => h).post fun _ _ h => h.1) fun _ => ?_
  refine by_seq (tri_passed_frame fun _ _ h => h) fun _ => by_read (by_get fun w0 => ?_)
  refine tri_bind (Q := fun _ w => w.f = c.actOn now a .read by_ true f ∧ w.now = now)
    (tri_upd fun w hw => ?_) fun _ => ?_
  · obtain ⟨rfl,hf,hn⟩ := hw
    exact ⟨by simp [hf,hn],hn⟩
  · exact tri_ite (fun _ => tri_holders) fun _ => tri_pure fun _ h => h

/-- Explicit named variant field of a root. This is the actual Found
returned by the named field step; the root type fixes its semantic path. -/
def variantRootFound (c : Cx) (r : Root) (tag field : Nat) : Found :=
  (rootFound c r).on
    (.in_ (match (rootFound c r).ty with | .enum j _ => j+1 | _ => 0) tag field)
    (Ty.of_ c.D tag field (rootFound c r).ty)

theorem tri_find_variant_root_fact {c : Cx} {r : Root} {tag field : Nat} {f : Fact} {now : Nat} :
    Tri c (fun w => w.f = f ∧ w.now = now) (find ⟨r,[.in_ tag field none]⟩ true)
      fun r' w => w.f = f ∧ w.now = now ∧ r' = variantRootFound c r tag field := by
  unfold find begun
  have beg : Tri c (fun w => w.f = f ∧ w.now = now)
      (match r with | .var x => if ([Step.in_ tag field none]).isEmpty then pure () else usable x | _ => pure ())
      fun _ w => w.f = f ∧ w.now = now := by
    cases r
    · exact tri_usable.post fun _ _ h => h.1
    · exact tri_pure fun _ h => h
  refine by_seq beg fun _ => by_read ?_
  have stepJ : Tri c (fun w => w.f = f ∧ w.now = now)
      (stepsOn ⟨r,[.in_ tag field none]⟩ true 0 (rootFound c r) [.in_ tag field none])
      fun r' w => w.f = f ∧ w.now = now ∧ r' = variantRootFound c r tag field := by
    simp only [stepsOn]
    refine tri_bind (Q := fun r' w => w.f = f ∧ w.now = now ∧ r' = variantRootFound c r tag field) ?_
      fun r' => tri_pure fun _ h => h
    unfold stepOn
    refine by_read (by_get fun w0 => ?_)
    simp only [Option.isSome_none, Bool.false_eq_true,ite_false]
    split
    all_goals split
    all_goals first | exact tri_bind (Q := fun _ _ => False) tri_err fun _ => tri_pure fun _ h => h.elim | exact tri_pure fun w h => ⟨h.2.1,h.2.2,rfl⟩
  refine tri_bind stepJ fun r' => ?_
  have keep : Tri c (fun w => w.f = f ∧ w.now = now)
      (r'.at_.forM fun l => touch l.loc) fun _ w => w.f = f ∧ w.now = now :=
    (tri_forM (Z := fun _ => True) fun _ _ =>
      tri_touch_fact_now.post fun _ _ h => ⟨h,trivial⟩).post fun _ _ h => h.1
  have tail : Tri c (fun w => w.f = f ∧ w.now = now)
      ((r'.at_.forM fun l => touch l.loc) >>= fun _ => pure r')
      fun _ w => w.f = f ∧ w.now = now := by_seq keep fun _ => tri_pure fun _ h => h
  exact (tri_pull (P := fun w => w.f = f ∧ w.now = now) (p := r' = variantRootFound c r tag field) tail
    (fun hr => by_seq keep fun _ => tri_pure fun _ h => ⟨h.1,h.2,hr⟩)).pre
    fun _ h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩

def variantRootLoan (c : Cx) (r : Root) (tag field : Nat) : Loan :=
  {loc := rootLoc r, w := true, way := [.in_ (match rootTy c r with | .enum j _ => j+1 | _ => 0) tag field]}

theorem variantRootFound_loans (c : Cx) (r : Root) (tag field : Nat) :
    (variantRootFound c r tag field).at_ = [variantRootLoan c r tag field] ∧
    (variantRootFound c r tag field).by_ = [] := by
  simp [variantRootFound,rootFound,variantRootLoan,Found.on,S.join]

theorem tri_usableAt_any {c : Cx} {l : Loc} {P : W → Prop} :
    Tri c P (usableAt l) fun _ w => P w := by
  unfold usableAt
  split
  · exact tri_usable.post fun _ _ h => h.1
  · exact tri_pure fun _ h => h

theorem tri_there_root_variant_exact {c : Cx} {r : Root} {tag field : Nat}
    {f : Fact} {now : Nat} :
    Tri c (fun w => w.f = f ∧ w.now = now) (there ⟨r,[.in_ tag field none]⟩ true)
      fun r' w => w.f = c.actOn now (variantRootLoan c r tag field) .read [] true f ∧
        w.now = now ∧ r' = variantRootFound c r tag field := by
  unfold there
  refine tri_bind tri_find_variant_root_fact fun r' => ?_
  have tail : Tri c (fun _ => True)
      ((r'.at_.forM fun l => do usableAt l.loc; act l .read r'.by_) >>= fun _ => pure r')
      fun _ _ => True :=
    by_seq (reads_f (F := fun _ => True) fun _ _ _ _ => trivial) fun _ => tri_pure fun _ _ => trivial
  refine (tri_pull' (P := fun w => w.f = f ∧ w.now = now) (p := r' = variantRootFound c r tag field) tail.no (fun eq => ?_)).pre (fun _ h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩)
  subst r'
  rw [(variantRootFound_loans c r tag field).1,(variantRootFound_loans c r tag field).2]
  simp only [List.forM,bind_assoc,pure_bind]
  change Tri c (fun w => w.f = f ∧ w.now = now)
    ((do usableAt (variantRootLoan c r tag field).loc
         act (variantRootLoan c r tag field) .read []) >>= fun _ => pure (variantRootFound c r tag field)) _
  refine tri_bind (by_seq tri_usableAt_any fun _ => tri_act_read_exact) fun _ =>
    tri_pure fun _ h => ⟨h.1,h.2,rfl⟩

theorem there_root_variant_exact {c : Cx} {w : W} {r : Root} {tag field : Nat}
    (ok : Ok c (there ⟨r,[.in_ tag field none]⟩ true c w).2) :
    (there ⟨r,[.in_ tag field none]⟩ true c w).2.f =
      c.actOn w.now (variantRootLoan c r tag field) .read [] true w.f ∧
      (there ⟨r,[.in_ tag field none]⟩ true c w).2.now = w.now :=
  let h := tri_there_root_variant_exact.spec w ⟨rfl,rfl⟩ ok
  ⟨h.1,h.2.1⟩

theorem gets_empty_num_state {c : Cx} {w : W} {x : Nat}
    (empty : (w.f.vs.getD x {}).has = .none)
    (scalar : (shares c.D (handTy c x) || views c.D (handTy c x)) = false) :
    (gets x {} c w).2 = {w with f := plainNumGet c x w.f} := by
  have empty' : (w.f.vs[x]?.getD {}).has = .none := by simpa using empty
  have s1 : shares c.D (c.f.types[x]?.getD .void) = false := by
    have h := (Bool.or_eq_false_iff.mp scalar).1
    simpa [handTy] using h
  have s2 : views c.D (c.f.types[x]?.getD .void) = false := by
    have h := (Bool.or_eq_false_iff.mp scalar).2
    simpa [handTy] using h
  have hclear : (clears x (handTy c x) {} c w).2 = w := by
    unfold clears vf
    simp [bind,ReaderT.bind,StateT.bind,get,getThe,MonadStateOf.get,liftM,monadLift,MonadLift.monadLift,StateT.get,
      empty', pure,ReaderT.pure,StateT.pure]
  unfold gets
  simp only [ReaderT.run,StateT.run,bind,ReaderT.bind,StateT.bind,ty,fit,ofD,read,readThe,MonadReaderOf.read,ReaderT.read,
    pure,ReaderT.pure,StateT.pure]
  rw [fit_default_got]
  generalize hcl : clears x (handTy c x) {} c w = out
  obtain ⟨v,s⟩ := out
  have se : s = w := by rw [hcl] at hclear; exact hclear
  subst s
  unfold knows loses plainNumGet
  simp [upd,modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,liftM,monadLift,MonadLift.monadLift,ReaderT.run,StateT.run,bind,ReaderT.bind,StateT.bind,read,readThe,MonadReaderOf.read,ReaderT.read,
    pure,ReaderT.pure,StateT.pure,scalar,s1,s2,List.forM]
  cases w.f.asked <;> rfl

theorem read_keeps_empty {c : Cx} {f : Fact} {x now : Nat} {a : Loan} {by_ : List Nat}
    (empty : (f.vs.getD x {}).has = .none) :
    ((c.actOn now a .read by_ true f).vs.getD x {}).has = .none := by
  simp only [Cx.actOn,beq_self_eq_true,ite_true,getD_mapIdx_eq]
  by_cases hx : x < f.vs.size
  · rw [if_pos hx,left_empty_get empty]; exact empty
  · simp [hx]

/-- Actual root-variant read and empty numeric gets commute on Fact,
when the two read schedules are accepted. We use the real read loan
and real clock, not an arbitrary post-read state. -/
theorem actual_variant_get_read_commute {c : Cx} {w : W} {r : Root} {tag field x : Nat}
    (empty : (w.f.vs.getD x {}).has = .none)
    (scalar : (shares c.D (handTy c x) || views c.D (handTy c x)) = false)
    (late : Ok c (there ⟨r,[.in_ tag field none]⟩ true c w).2)
    (early : Ok c (there ⟨r,[.in_ tag field none]⟩ true c (gets x {} c w).2).2) :
    (there ⟨r,[.in_ tag field none]⟩ true c (gets x {} c w).2).2.f =
    (gets x {} c (there ⟨r,[.in_ tag field none]⟩ true c w).2).2.f := by
  have get := gets_empty_num_state empty scalar
  have rd := there_root_variant_exact late
  have rd' := there_root_variant_exact early
  have empty' : ((there ⟨r,[.in_ tag field none]⟩ true c w).2.f.vs.getD x {}).has = .none := by
    rw [rd.1]
    exact read_keeps_empty empty
  have get' := gets_empty_num_fact empty' scalar
  rw [rd'.1,get,get',rd.1]
  exact plain_get_read_commute c w.now x (variantRootLoan c r tag field) [] true w.f

#print axioms tri_touch_fact_now
#print axioms tri_act_read_exact
#print axioms tri_find_variant_root_fact
#print axioms variantRootFound_loans
#print axioms tri_there_root_variant_exact
#print axioms there_root_variant_exact
#print axioms gets_empty_num_state
#print axioms read_keeps_empty
#print axioms actual_variant_get_read_commute
end Ku.Event.Revised
