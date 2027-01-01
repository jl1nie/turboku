import Ku.EventFillGeneral

namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- The allocation of a shared node is a two-stage machine operation.
Part.new returns an address while the object is still empty. -/
def pendingSt (st : St) : St :=
    {st with objs := st.objs ++ [{val := .none, arena := some st.last}]}
def pendingRef (st : St) : Ref :=
    ⟨st.objs.length, [], true, none, st.now, true⟩
def pendingVal (st : St) : Val :=
    .ref st.objs.length [] true none st.now true

theorem part_new_machine (st : St) (ρ : Env) (known : Option (Place × Base.At)) :
    Part.make st ρ known .new = .ok (pendingVal st,pendingSt st) := rfl

theorem pending_read (st : St) :
    (pendingSt st).read {o := st.objs.length} = .ok .none := by
  simp [pendingSt,St.read,St.obj,bind,Base.Got.bind,Val.get]

theorem pending_not_there (st : St) : ¬ There (pendingSt st) (pendingRef st) := by
  intro h
  obtain ⟨v,hv,hne,_⟩ := h _ .here
  change (pendingSt st).read {o := st.objs.length} = .ok v at hv
  rw [pending_read] at hv
  cases hv
  exact hne rfl

theorem pending_firm {g : Call} {st : St} (node : (g.T st.objs.length).node = true) :
    Firm g (pendingRef st) := by
  refine ⟨.inr (.inr node),?_⟩
  intro e he
  rcases he with rfl | ⟨h,_⟩
  · rfl
  · cases h

/-- Crucial invariant obstruction: the current Val' requires every full
value's Firm node reference to lead to a nonempty object. Part.new returns
a Firm reference to an empty, live node. No choice of abstract loan
witnesses repairs that contradiction. This is not an unsafety theorem;
the next fill is the initialization operation. -/
theorem pending_not_val {g : Call} {ρ : Env} {st : St} {A : VF}
    (node : (g.T st.objs.length).node = true) (full : A.has = .full) :
    ¬ Val' g ρ (pendingSt st) (pendingVal st) A := by
  intro h
  have hr : pendingRef st ∈ refs (pendingVal st) := by
    unfold pendingVal pendingRef
    rw [refs_ref (by simp)]
    simp
  obtain ⟨l,hl,ht,hgood⟩ := h.good (.inl full) _ hr
  exact pending_not_there st (hgood (.inr (pending_firm node)))

theorem pending_not_said {g : Call} {ρ : Env} {st : St} {A : VF} {t : Ty}
    (node : (g.T st.objs.length).node = true) (full : A.has = .full) :
    ¬ Said g ρ (pendingSt st) (pendingVal st) t A :=
  fun h => pending_not_val node full h.val

/-- Initialization itself is not a bad read: the actual empty object can
be written, after which the newly stored value is present. -/
theorem pending_fill_exists (st : St) (v : Val) :
    ∃ s, (pendingSt st).write {o := st.objs.length} v = .ok s :=
  read_write_exists (pending_read st) v

#print axioms part_new_machine
#print axioms pending_read
#print axioms pending_not_there
#print axioms pending_firm
#print axioms pending_not_val
#print axioms pending_not_said
#print axioms pending_fill_exists
end Ku.Event
