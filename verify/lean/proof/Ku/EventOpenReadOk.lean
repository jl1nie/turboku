import Ku.EventOpenReadFact
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000

def variantReadSum (c : Cx) (r : Root) (s : Sum) : Sum :=
  if mineB c (rootLoc r) || cloB c (rootLoc r) then s
  else {s with touch := un s.touch [rootLoc r]}

def variantReadState (c : Cx) (r : Root) (tag field : Nat) (w : W) : W :=
  {w with f := c.actOn w.now (variantRootLoan c r tag field) .read [] true w.f,
          sum := variantReadSum c r w.sum}

def RootUsable (r : Root) (w : W) : Prop :=
  match r with | .var x => (w.f.vs.getD x {}).has = .full | .glob _ => True

/-- With a known singleton discriminator, a usable root, and nothing
held in transit, the actual named field read updates only Fact and
the touch summary. In particular no error is introduced. -/
theorem variant_read_state {c : Cx} {w : W} {r : Root} {tag field : Nat} {ls : List Loc}
    (usable : RootUsable r w)
    (asked : w.f.asked = some (⟨r,[]⟩,[tag],ls))
    (held : w.held = []) :
    (there ⟨r,[.in_ tag field none]⟩ true c w).2 = variantReadState c r tag field w := by
  unfold there find begun stepsOn
  have full : ∀ x, r = .var x → (w.f.vs[x]?.getD {}).has = .full := by
    intro x hx; subst r; simpa [RootUsable] using usable
  cases r with
  | var x =>
    have hx := full x rfl
    cases hm : c.f.mine[x]?.getD true <;> simp [stepsOn,stepOn,knownE,rootFound,variantRootFound,variantRootLoan,Found.on,S.join,rootLoc,rootTy,usableAt,
      Judge.usable,vf,act,told,passed,holders,touch,mine,ofClo,mineB,cloB,variantReadState,variantReadSum,
      bind,ReaderT.bind,StateT.bind,ReaderT.run,StateT.run,get,getThe,MonadStateOf.get,
      read,readThe,MonadReaderOf.read,ReaderT.read,pure,ReaderT.pure,StateT.pure,
      upd,tell,modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,StateT.get,liftM,monadLift,MonadLift.monadLift,
      List.forM,ForM.forM,-List.forM_eq_forM,asked,hx,held,hm] <;> try rfl
  | glob x =>
    simp [stepsOn,stepOn,knownE,rootFound,variantRootFound,variantRootLoan,Found.on,S.join,rootLoc,rootTy,usableAt,
      Judge.usable,vf,act,told,passed,holders,touch,mine,ofClo,mineB,cloB,variantReadState,variantReadSum,
      bind,ReaderT.bind,StateT.bind,ReaderT.run,StateT.run,get,getThe,MonadStateOf.get,
      read,readThe,MonadReaderOf.read,ReaderT.read,pure,ReaderT.pure,StateT.pure,
      upd,tell,modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,StateT.get,liftM,monadLift,MonadLift.monadLift,
      List.forM,ForM.forM,-List.forM_eq_forM,asked,held] <;> try rfl

/-- Installing an empty numeric name outside the read root and the
Asked loan set preserves the preconditions for the next named read. -/
theorem plainNumGet_root_usable {c : Cx} {w : W} {r : Root} {x : Nat}
    (hr : RootUsable r w) (distinct : r ≠ .var x) :
    RootUsable r {w with f := plainNumGet c x w.f} := by
  cases r with
  | glob g => trivial
  | var y =>
    change (w.f.vs.getD y {}).has = .full at hr
    change ((w.f.vs.setIfInBounds x {has := .full}).getD y {}).has = .full
    rw [getD_set]
    simp only [show x ≠ y by intro eq; subst y; exact distinct rfl, false_and, ite_false]; exact hr

theorem plainNumGet_asked_same {c : Cx} {w : W} {r : Root} {tag x : Nat} {ls : List Loc}
    (asked : w.f.asked = some (⟨r,[]⟩,[tag],ls))
    (off : .var x ∉ ls) :
    (plainNumGet c x w.f).asked = w.f.asked := by
  simp [plainNumGet,asked,off]

/-- For a numeric destination separate from the source, the early
read is accepted whenever the late read is accepted. The real read
state equations show the Ok components are unchanged by the exchange. -/
theorem actual_variant_early_ok {c : Cx} {w : W} {r : Root} {tag field x : Nat} {ls : List Loc}
    (empty : (w.f.vs.getD x {}).has = .none)
    (scalar : (shares c.D (handTy c x) || views c.D (handTy c x)) = false)
    (root : RootUsable r w)
    (asked : w.f.asked = some (⟨r,[]⟩,[tag],ls))
    (held : w.held = [])
    (distinct : r ≠ .var x) (off : .var x ∉ ls)
    (late : Ok c (there ⟨r,[.in_ tag field none]⟩ true c w).2) :
    Ok c (there ⟨r,[.in_ tag field none]⟩ true c (gets x {} c w).2).2 := by
  have get := gets_empty_num_state empty scalar
  rw [get]
  have root' := plainNumGet_root_usable (c := c) root distinct
  have asked' : (plainNumGet c x w.f).asked = some (⟨r,[]⟩,[tag],ls) :=
    (plainNumGet_asked_same (c := c) (x := x) asked off).trans asked
  rw [variant_read_state root' asked' held]
  rw [variant_read_state root asked held] at late
  exact late

/-- The entire judge W, not only its Fact, commutes for these numeric
names. This includes the sum, errors, held values, and clock. -/
theorem actual_variant_get_read_state_commute {c : Cx} {w : W} {r : Root} {tag field x : Nat} {ls : List Loc}
    (empty : (w.f.vs.getD x {}).has = .none)
    (scalar : (shares c.D (handTy c x) || views c.D (handTy c x)) = false)
    (root : RootUsable r w)
    (asked : w.f.asked = some (⟨r,[]⟩,[tag],ls))
    (held : w.held = [])
    (distinct : r ≠ .var x) (off : .var x ∉ ls) :
    (there ⟨r,[.in_ tag field none]⟩ true c (gets x {} c w).2).2 =
    (gets x {} c (there ⟨r,[.in_ tag field none]⟩ true c w).2).2 := by
  have get := gets_empty_num_state empty scalar
  have late := variant_read_state (c := c) (field := field) root asked held
  have root' := plainNumGet_root_usable (c := c) root distinct
  have asked' : (plainNumGet c x w.f).asked = some (⟨r,[]⟩,[tag],ls) :=
    (plainNumGet_asked_same (c := c) (x := x) asked off).trans asked
  have early := variant_read_state (c := c) (field := field) (w := {w with f := plainNumGet c x w.f}) root' asked' held
  have empty' : ((there ⟨r,[.in_ tag field none]⟩ true c w).2.f.vs.getD x {}).has = .none := by
    rw [late]
    exact read_keeps_empty empty
  have get' := gets_empty_num_state empty' scalar
  rw [get,early,get',late]
  unfold variantReadState
  simp only [plain_get_read_commute]

#print axioms variant_read_state
#print axioms plainNumGet_root_usable
#print axioms plainNumGet_asked_same
#print axioms actual_variant_early_ok
#print axioms actual_variant_get_read_state_commute
end Ku.Event.Revised
