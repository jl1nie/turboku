import Ku.EventSwapOtherLive
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- A proof-only empty slot between taking the old value and putting the
new one. It does not perform a second concrete write, change the clock,
or add an extra log entry. -/
def swapGhost (st : St) (o : Nat) (b : Obj) : St :=
  {st with objs := st.objs.set o {b with val := .none}}

theorem swapGhost_slot {st : St} {o : Nat} {b : Obj}
    (hb : st.objs[o]? = some b) :
    (swapGhost st o b).objs[o]? = some {b with val := .none} := by
  unfold swapGhost
  have h := (List.getElem?_eq_some_iff.mp hb).1
  simp [List.getElem?_set,h]

theorem swapGhost_other {st : St} {o i : Nat} {b : Obj}
    (h : i ≠ o) : (swapGhost st o b).objs[i]? = st.objs[i]? := by
  simp [swapGhost,List.getElem?_set_ne,h.symm]

theorem swapGhost_read {st : St} {o : Nat} {b : Obj}
    (hb : st.objs[o]? = some b) (hl : b.live = true) :
    (swapGhost st o b).read {o := o} = .ok .none := by
  simp [St.read,St.obj,swapGhost_slot hb,hl,Val.get,bind,Got.bind]

theorem swapGhost_left {st : St} {o : Nat} {b : Obj}
    (hb : st.objs[o]? = some b) : Left o st (swapGhost st o b) := by
  refine ⟨?_,?_,rfl⟩
  · intro i z hz
    by_cases h : i = o
    · subst i
      rw [hb] at hz; cases hz
      exact ⟨_,swapGhost_slot hb,rfl,fun h => (h rfl).elim,fun _ _ => rfl⟩
    · exact ⟨z,(swapGhost_other h).trans hz,rfl,fun _ => rfl,fun he _ => (h he).elim⟩
  · intro i z hz
    by_cases h : i = o
    · subst i; exact ⟨b,hb⟩
    · exact ⟨z,(swapGhost_other h).symm.trans hz⟩

theorem swapGhost_lasts {st : St} {o : Nat} {b : Obj}
    (hb : st.objs[o]? = some b) : Lasts st (swapGhost st o b) := by
  intro i z z' hz hz'
  by_cases h : i = o
  · subst i
    rw [hb] at hz; cases hz
    rw [swapGhost_slot hb] at hz'; cases hz'; rfl
  · rw [swapGhost_other h,hz] at hz'; cases hz'; rfl

/-- The only concrete write is the final one. The ghost has the same
clock and object log, so the result is exactly, not approximately,
the actual machine result (including resetArena). -/
theorem swapGhost_write {st : St} {o : Nat} {b : Obj} {v : Val}
    (hb : st.objs[o]? = some b) (hl : b.live = true) :
    (swapGhost st o b).write {o := o} v = st.write {o := o} v := by
  unfold St.write
  simp only [St.obj,swapGhost_slot hb,hb,hl,ite_true,bind,Got.bind,Val.set,List.isEmpty_nil]
  simp [swapGhost,List.set_set]

#print axioms swapGhost_left
#print axioms swapGhost_lasts
#print axioms swapGhost_write
end Ku.Event.Revised
