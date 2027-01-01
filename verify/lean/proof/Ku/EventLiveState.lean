import Ku.EventSetType
import Ku.EventSettled
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem LiveBase.boundary {S : World} {g : Call} {k : Nat} {ρ : Env} {st : St} (h : LiveBase S g k ρ st) :
    NewBoundary g ρ st :=
  ⟨fun _ _ e => h.var_bound e,fun _ _ _ e => h.out_bound e,h.glob_bound⟩

theorem LiveBase.var_disjoint {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St} {x o : Nat}
    (h : LiveBase S g k ρ st) (hx : ρ.lookup x = some o) (mine : g.mine x = true) :
    VarOutDisjoint c g o := by
  intro y d r hr eq _
  have h0 := h.outs_before y d r hr
  have h1 := h.mine_after hx mine
  omega

theorem LiveBase.grown_same_env {S : World} {g g' : Call} {k : Nat} {ρ : Env} {st s : St}
    (h : LiveBase S g k ρ st) (grow : Grown g g') (fine : Fine g'.S g'.T k ρ s)
    (asked : s.asked = st.asked) (small : s.small = st.small) (settled : Settled g' ρ s)
    (arenas : ArenasOk g'.S g'.T s) : LiveBase S g' k ρ s := by
  obtain ⟨U,rfl,le⟩ := grow
  exact ⟨fine,Nat.le_trans h.base_le le.1,h.globals_le,h.globals_pos,h.outs_before,h.locals,
    fun p a hp => h.asked_shape p a (by rwa [asked] at hp), small.trans h.real,settled,h.world,arenas⟩

theorem LiveBase.grown_new_env {S : World} {g g' : Call} {k x : Nat} {ρ : Env} {st : St} {v : Val}
    (h : LiveBase S g k ρ st) (grow : Grown g g')
    (fine : Fine g'.S g'.T k (newEnv ρ st x) (newSt st v))
    (mine : g.mine x = true) (ready : ScalarReady (g'.S.ty k x) v) :
    LiveBase S g' k (newEnv ρ st x) (newSt st v) := by
  have hs : Settled g' (newEnv ρ st x) (newSt st v) := by
    apply Settled.new_env h.settled grow (fun y o ho => (h.fine.env y o ho).1) h.fine.mem.size.symm
    rw [(fine.env x _ (new_lookup_self ρ st x)).2.1]
    exact ready
  obtain ⟨U,rfl,le⟩ := grow
  refine ⟨fine,Nat.le_trans h.base_le le.1,h.globals_le,h.globals_pos,h.outs_before,?_,
    h.asked_shape,h.real,hs,h.world,h.arenas.push le _ (.inl rfl)⟩
  intro y o ho
  by_cases e : y = x
  · subst y
    rw [new_lookup_self] at ho; cases ho
    change (if g.mine x then g.start ≤ st.objs.length else _)
    rw [mine,ite_eq_left rfl,h.fine.mem.size]; exact h.base_le
  · rw [new_lookup_other e] at ho
    exact h.locals y o ho

theorem set_asked_same {st s : St} {ρ r : Env} {x : Nat} {v : Val}
    (ok : Base.set st ρ x v = .ok (s,r)) : s.asked = st.asked := by
  unfold Base.set at ok
  split at ok
  · simp only [bind] at ok
    obtain ⟨u,_,ok⟩ := Got.bind_ok ok
    obtain ⟨s0,hs,ok⟩ := Got.bind_ok ok
    cases ok
    exact (write_asked hs).trans same_loses.asked
  · cases ok; rfl

end Ku.Event.Revised
