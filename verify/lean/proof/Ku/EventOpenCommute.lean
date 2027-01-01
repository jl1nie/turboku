import Ku.EventOpenFrame
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 500000

/-- The fact update for a plain default numeric value in a previously
empty destination. This is extracted from actual gets, not postulated. -/
def plainNumGet (c : Cx) (x : Nat) (f : Fact) : Fact :=
  { f with vs := f.vs.setIfInBounds x { has := .full }
           flags := f.flags.filter (·.1 != x)
           asked := match f.asked with | some (p,l,v) => if v.contains (.var x) then none else some (p,l,v) | none => none
           nums := c.loses x f.nums }

theorem fit_default_got (D : Defs) (t : Ty) :
    fitG D t {} = {} := by
  simp [fitG,un]

theorem gets_empty_num_fact {c : Cx} {w : W} {x : Nat}
    (empty : (w.f.vs.getD x {}).has = .none)
    (scalar : (shares c.D (handTy c x) || views c.D (handTy c x)) = false) :
    (gets x {} c w).2.f = plainNumGet c x w.f := by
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

/-- A read leaves an empty destination and a just-installed, loan-free
numeric destination unchanged. -/
theorem left_empty_get {c : Cx} {now x : Nat} {a : Loan} {by_ : List Nat} {v : VF}
    (h : v.has = .none) :
    c.left now a .read by_ x v = v := by
  simp [Cx.left,VF.has_,h]

theorem left_full_numeric {c : Cx} {now x : Nat} {a : Loan} {by_ : List Nat} :
    c.left now a .read by_ x {has := .full} = {has := .full} := by
  simp [Cx.left,VF.has_,VF.spoilt]

/-- At the Fact level, a read commutes with a plain numeric installation:
the new loan-free variable cannot be spoiled by that read. -/
theorem plain_get_read_commute (c : Cx) (now x : Nat) (a : Loan)
    (by_ : List Nat) (busy : Bool) (f : Fact) :
    c.actOn now a .read by_ busy (plainNumGet c x f) =
      plainNumGet c x (c.actOn now a .read by_ busy f) := by
  cases busy
  · rfl
  · have vs :
        (f.vs.setIfInBounds x {has := .full}).mapIdx (c.left now a .read by_) =
        (f.vs.mapIdx (c.left now a .read by_)).setIfInBounds x {has := .full} := by
      apply Array.ext
      · simp
      · intro y hy hz
        simp only [Array.size_mapIdx,Array.size_setIfInBounds] at hy hz
        have eq :
           ((f.vs.setIfInBounds x {has := .full}).mapIdx (c.left now a .read by_)).getD y {} =
           ((f.vs.mapIdx (c.left now a .read by_)).setIfInBounds x {has := .full}).getD y {} := by
          rw [getD_mapIdx_eq,Array.size_setIfInBounds,getD_set,getD_set,Array.size_mapIdx,getD_mapIdx_eq]
          by_cases hx : x = y ∧ x < f.vs.size
          · obtain ⟨rfl,hh⟩ := hx
            simp [hh,left_full_numeric]
          · simp [hx,hy]
        simpa [Array.getD_eq_getD_getElem?,hy,hz] using eq
    simp [Cx.actOn,plainNumGet,vs]

#print axioms fit_default_got
#print axioms gets_empty_num_fact
#print axioms left_empty_get
#print axioms left_full_numeric
#print axioms plain_get_read_commute
end Ku.Event.Revised
