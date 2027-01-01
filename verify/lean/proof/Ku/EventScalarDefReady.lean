import Ku.EventMakeShapeReady
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1500000

/-- Successful evaluation of a numeric part returns an integer, never junk. -/
theorem num_part_not_junk {st s : St} {ρ : Env} {e : NumE} {v : Val}
    (h : Part.make st ρ none (.num e) = .ok (v,s)) : v ≠ .junk := by
  rw [part_num_machine] at h
  obtain ⟨⟨n,s'⟩,_,h⟩ := Got.bind_ok h
  cases h
  intro e
  cases e

/-- A successful whole-variable copy reads a settled scalar before
changing only its bookkeeping. No invariant over global values is used. -/
theorem take_scalar_not_junk {g : Call} {ρ : Env} {st s : St} {x : Nat} {v : Val}
    (settled : Settled g ρ st)
    (source : ∀ o, ρ.lookup x = some o → ((g.T o).ty.int = true ∨ (g.T o).ty = .bool))
    (h : Part.make st ρ none (.take ⟨.var x,[]⟩ false) = .ok (v,s)) : v ≠ .junk := by
  cases e : ρ.lookup x with
  | none => simp [Part.make,St.find,St.place,Env.obj,e,bind,Got.bind] at h
  | some o =>
    have notJunk : st.read {o := o} ≠ .ok .junk := by
      intro hr
      apply settled x o e (source o e)
      simpa [St.var,Env.obj,e,bind,Got.bind] using hr
    simp only [Part.make,St.find,St.place,Env.obj,e,St.at_,bind,Got.bind] at h
    cases hr : st.read {o := o} with
    | bad => simp [hr] at h
    | stop => simp [hr] at h
    | ok u =>
      intro hv; subst v
      simp only [hr,Got.bind] at h
      cases u <;> try (simp at h; done)
      case junk => exact (notJunk hr).elim
      all_goals simp only [Bool.false_eq_true,ite_false] at h
      all_goals split at h <;> cases h

/-- This is the I condition on the actual source form, before any part
runs, together with its source scalar type in the input environment. -/
def ScalarDefSource (g : Call) (ρ : Env) (t : Ty) (how : Make) (ps : List Part) : Prop :=
  (t.int = true ∨ t = .bool) → how = .same →
    (∃ e, ps = [.num e]) ∨
    (∃ x, ps = [.take ⟨.var x,[]⟩ false] ∧ ∀ o, ρ.lookup x = some o → ((g.T o).ty.int = true ∨ (g.T o).ty = .bool))

theorem scalar_ready_from_def_source {g : Call} {ρ : Env} {st s : St} {t : Ty} {how : Make} {ps : List Part} {ts : List Ty} {vs : List Val} {v : Val}
    (settled : Settled g ρ st) (source : ScalarDefSource g ρ t how ps)
    (ready : MakeReady g how t ts vs)
    (made : makes st ρ ps = .ok (vs,s)) (build : built s ρ how vs = .ok v) : ScalarReady t v := by
  by_cases same : how = .same
  · subst how
    intro scalar
    rcases source scalar rfl with ⟨e,rfl⟩ | ⟨x,rfl,ty⟩
    · simp only [makes,bind] at made
      obtain ⟨⟨u,s'⟩,he,made⟩ := Got.bind_ok made
      cases made
      cases build
      exact num_part_not_junk he
    · simp only [makes,bind] at made
      obtain ⟨⟨u,s'⟩,he,made⟩ := Got.bind_ok made
      cases made
      cases build
      exact take_scalar_not_junk settled ty he
  · exact make_ready_scalar ready same

#print axioms num_part_not_junk
#print axioms take_scalar_not_junk
#print axioms scalar_ready_from_def_source
end Ku.Event.Revised
