import Ku.EventLiveState
import Ku.EventLiveNew
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- A write that leaves live bits unchanged also preserves every required
live slot. Fine.env and Mem supply the actual object in the new memory. -/
theorem Live.grown_same_env {S : World} {g g' : Call} {k : Nat} {ρ : Env} {st s : St} {d : List Nat}
    (h : Live S g k ρ st d) (grow : Grown g g') (fine : Fine g'.S g'.T k ρ s)
    (asked : s.asked = st.asked) (small : s.small = st.small) (settled : Settled g' ρ s) (lasts : Lasts st s)
    (arenas : ArenasOk g'.S g'.T s) : Live S g' k ρ s d := by
  obtain ⟨U,rfl,le⟩ := grow
  refine ⟨h.toLiveBase.grown_same_env ⟨U,rfl,le⟩ fine asked small settled arenas,h.injective,?_⟩
  intro x o mine hx ho
  obtain ⟨b,hb,hl⟩ := h.alive x o mine hx ho
  have bound : o < s.objs.length := by rw [fine.mem.size]; exact (fine.env x o ho).1
  refine ⟨s.objs[o],List.getElem?_eq_some_iff.mpr ⟨bound,rfl⟩,?_⟩
  rw [lasts o b s.objs[o] hb (List.getElem?_eq_some_iff.mpr ⟨bound,rfl⟩),hl]

/-- New variable slots are actually live; all preceding slots are unchanged.
Removing the fresh/rebound name from the dead set needs no postulate. -/
theorem Live.new_env {S : World} {g g' : Call} {k x : Nat} {ρ : Env} {st : St} {d : List Nat} {v : Val}
    (h : Live S g k ρ st d) (grow : Grown g g')
    (fine : Fine g'.S g'.T k (newEnv ρ st x) (newSt st v))
    (mine : g.mine x = true) (ready : ScalarReady (g'.S.ty k x) v) : Live S g' k (newEnv ρ st x) (newSt st v) (d.filter (· != x)) := by
  obtain ⟨U,rfl,le⟩ := grow
  refine ⟨h.toLiveBase.grown_new_env ⟨U,rfl,le⟩ fine mine ready,?_,?_⟩
  · intro a b o ha hb
    by_cases ea : a = x
    · subst a
      rw [new_lookup_self] at ha; cases ha
      by_cases eb : b = x
      · exact eb.symm
      · rw [new_lookup_other eb] at hb
        have bound := h.toLiveBase.var_bound hb
        omega
    · rw [new_lookup_other ea] at ha
      by_cases eb : b = x
      · subst b
        rw [new_lookup_self] at hb; cases hb
        have bound := h.toLiveBase.var_bound ha
        omega
      · rw [new_lookup_other eb] at hb
        exact h.injective a b o ha hb
  · intro y o my hy ho
    by_cases eq : y = x
    · subst y
      rw [new_lookup_self] at ho; cases ho
      exact ⟨{val := v},new_obj_self st v,rfl⟩
    · rw [new_lookup_other eq] at ho
      have hn : y ∉ d := by
        intro hm; exact hy (List.mem_filter.mpr ⟨hm,by simpa using eq⟩)
      obtain ⟨b,hb,hl⟩ := h.alive y o my hn ho
      exact ⟨b,new_obj_forward hb,hl⟩

#print axioms Live.grown_same_env
#print axioms Live.new_env
end Ku.Event.Revised
