import Ku.EventNewExistingDead
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem gets_more_keep {c : Cx} {w : W} {x : Nat} {G : Judge.Got}
    (ok : Ok c (gets x G c w).2) :
    (gets x G c w).2.f.more = w.f.more ∨ (gets x G c w).2.f.more = none := by
  rw [gets_more_fact ok]; unfold getsMore; split <;> simp

/-- Scalar def may occur between put-last and change. Preserve the
exact pending slot by the proven scalar frame in both assignment cases,
rather than assuming that More is absent at this event. -/
theorem assign_dead_scalar_more {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {w : W} {x : Nat} {v : Val} {G : Judge.Got} {d : List Nat}
    (h : AtMore c g ρ st w.f) (live : Live S g k ρ st d)
    (fit : Fits g.S false g.T v (g.S.ty k x))
    (scalar : (g.S.ty k x).int = true ∨ g.S.ty k x = .bool)
    (ready : ScalarReady (g.S.ty k x) v) (world : g.S.ty k x = handTy c x)
    (said : Said g ρ st v (handTy c x) G.v) (full : G.v.has = .full)
    (rule : AssignDeadRule c g k ρ st w x v G d) (ok : Ok c (gets x G c w).2) :
    Safe (Base.set st ρ x v) fun (s,r) =>
      ∃ g', Grown g g' ∧ s.var r x = .ok v ∧
        AtMore c g' r s (gets x G c w).2.f ∧ Live S g' k r s d := by
  have keep := gets_more_keep ok
  rcases rule.dest with dest | ⟨fresh,hx⟩
  · have old := existing_set_at_dead h.toAt live fit ready world said full dest rule.mine ok rule.existingAside
    cases eq : Base.set st ρ x v with
    | stop => trivial
    | bad why => rw [eq] at old; exact old.elim
    | ok sr =>
      obtain ⟨s,r⟩ := sr
      rw [eq] at old
      obtain ⟨hr,hv,hl,ha⟩ := old
      subst r
      obtain ⟨o,ho⟩ := dest.bound
      have he := eq
      simp only [Base.set,ho,bind] at he
      obtain ⟨was,_,he⟩ := Got.bind_ok he
      obtain ⟨s',hw,he⟩ := Got.bind_ok he
      cases he
      have same : Same st (st.loses was) := same_loses
      have noA : NoArenaAt (st.loses was) o := by intro j b hb; rw [same.objs] at hb; exact dest.arena o ho j b hb
      have scalar' : (g.T o).ty.int = true ∨ (g.T o).ty = .bool := by rw [(live.fine.env x o ho).2.1]; exact scalar
      have hm := (h.more.same same).write_scalar (same.typ h.typ) (by rw [same.objs]; exact live.fine.mem.size.symm)
        hw (whole_write_lasts hw noA) keep scalar'
      exact ⟨g,Grown.refl _,hv,⟨ha,hm⟩,hl⟩
  · obtain ⟨grow,hl,ha⟩ := fresh_set_at_dead h.toAt live fit ready world said full fresh rule.mine hx ok
      (rule.oldAside fresh) (rule.newAside fresh)
    simp only [Base.set,fresh]
    have hv : (newSt st v).var (newEnv ρ st x) x = .ok v := by
      simp [St.var,Env.obj,St.read,St.obj,bind,Got.bind,Val.get]
    exact ⟨newVarG g k x,grow,hv,⟨ha,h.more.new_scalar h.typ live grow keep scalar⟩,hl⟩

#print axioms assign_dead_scalar_more
end Ku.Event.Revised
