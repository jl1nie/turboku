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

theorem LiveBase.node_disjoint {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St} {o : Nat}
    (h : LiveBase S g k ρ st) (base : g.start ≤ o) : NodeOutDisjoint c g o := by
  intro y d r hr eq _
  have h0 := h.outs_before y d r hr
  omega

/-- Captured variables are not classified as own. The caller's type-link
must exclude only the out witnesses whose type contains no node; the
ordinary address inequality cannot establish this for captures. -/
def CapturedOutTypes (c : Cx) (g : Call) (ρ : Env) (x : Nat) : Prop :=
  g.mine x = false → ∀ o, ρ.lookup x = some o →
    ∀ y d r, g.outs y d r → r.o = o → toNode c.D 20 (c.f.types.getD y .void) ≠ false

theorem LiveBase.assignment_disjoint {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St} {x : Nat}
    (h : LiveBase S g k ρ st) (capture : CapturedOutTypes c g ρ x) :
    ∀ o, ρ.lookup x = some o → VarOutDisjoint c g o := by
  intro o ho
  cases e : g.mine x
  · exact fun y d r hr eq hn => capture e o ho y d r hr eq hn
  · exact h.var_disjoint ho e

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

theorem PendingFresh.same {g : Call} {ρ : Env} {st s : St} {x : Nat}
    (h : PendingFresh g ρ st x) (hs : Same st s) : PendingFresh g ρ s x := by
  obtain ⟨o,born,hv,ho⟩ := h
  exact ⟨o,born,by rw [hs.var]; exact hv,ho⟩

#print axioms LiveBase.boundary
#print axioms LiveBase.var_disjoint
#print axioms LiveBase.node_disjoint
#print axioms LiveBase.grown_same_env
#print axioms LiveBase.grown_new_env
end Ku.Event.Revised
