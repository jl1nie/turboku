import Ku.EventArenaWrite
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- The actual root write is equal to first resetting the matching
arena nodes and then writing the root, provided the root itself is not
one of those nodes. The machine is unchanged. -/
theorem resetArena_write {st : St} {o : Nat} {b : Obj} {v : Val}
    (hb : st.objs[o]? = some b) (hl : b.live = true)
    (root : b.arena.any (· / 256 == o) = false) :
    st.write {o := o} v = (resetArena st o).write {o := o} v := by
  have bound := (List.getElem?_eq_some_iff.mp hb).1
  have hb' : (resetArena st o).objs[o]? = some b := by
    simp [resetArena,St.kill,List.getElem?_mapIdx,hb,root]
  have eq : ∀ (i : Nat), (resetArena st o).objs[i]? = (st.objs[i]?).map (fun (b : Obj) => if b.arena.any (· / 256 == o) then {b with live := false} else b) := by
    intro i
    simp only [resetArena,St.kill,List.getElem?_mapIdx]
  let b' : Obj := {b with val := v, live := true, log := ([],st.now + 1) :: b.log}
  have lists : (st.objs.set o b').map (fun (b : Obj) => if b.arena.any (· / 256 == o) then {b with live := false} else b) =
      ((resetArena st o).objs.set o b').map (fun (b : Obj) => if b.arena.any (· / 256 == o) then {b with live := false} else b) := by
    apply List.ext_getElem?
    intro j
    simp only [List.getElem?_map]
    by_cases h : j = o
    · subst j
      have bound' : o < (resetArena st o).objs.length := by simpa [resetArena,St.kill] using bound
      rw [List.getElem?_set_self bound,List.getElem?_set_self bound']
    · rw [List.getElem?_set_ne (Ne.symm h),List.getElem?_set_ne (Ne.symm h),eq]
      cases hi : st.objs[j]? with
      | none => rfl
      | some x =>
        by_cases e : x.arena.any (· / 256 == o) = true <;> simp [e]
  simp only [St.write,St.obj,hb,hb',hl,bind,Got.bind,Val.set,List.isEmpty_nil,ite_true]
  change Got.ok {st with objs := _,now := st.now + 1} = Got.ok {st with objs := _,now := st.now + 1}
  exact congrArg (fun objs => Got.ok {st with objs := objs, now := st.now + 1}) lists

#print axioms resetArena_write
end Ku.Event.Revised
