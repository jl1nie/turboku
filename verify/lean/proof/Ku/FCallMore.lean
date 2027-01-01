import Ku.EventScope
import Ku.FCall

/-! # Not used yet by `f_scoped_right`: what G, H and I need to give it what it asks for -/

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem who_scoped_core {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {f : Who} {xs : List Nat}
    (h : AtCore c g ρ st w.f) (ready : WhoReady c w f)
    (check : whoScopeCheck xs w f = true) :
    Safe (whoE st ρ f) fun (j,vars) => j ∈ xs ∧
      ((f = .fn j ∧ vars = []) ∨
        ∃ x, f = .val x ∧ j ∈ (w.f.vs.getD x {}).codes ∧ EnvT g.S g.T j vars) := by
  apply (who_safe_core h ready).map
  rintro ⟨j,vars⟩ htarget
  refine ⟨?_,htarget⟩
  rcases htarget with ⟨rfl,_⟩ | ⟨x,rfl,hj,_⟩
  · simpa [whoScopeCheck] using check
  · simp only [whoScopeCheck,List.all_eq_true] at check
    simpa using check j hj

/-- Direct calls derive the check from the actual selected event and
the validated function graph, so do not burden the individual event
with an independent call-target premise. -/
theorem direct_call_scope_check {p : Loaded} {xs : List Nat} {k j r : Nat}
    {e : Mean.Node} {args : List Nat} {w : W}
    (check : functionScopeCheck p xs = true) (hk : k ∈ xs)
    (he : e ∈ (p.fs.getD k default).evs.toList)
    (hw : e.what = .call r (.fn j) args) :
    whoScopeCheck xs w (.fn j) = true := by
  have hm := machine_named_in_scope check hk he (j := j) (by simp [hw,machineNamed])
  simpa [whoScopeCheck] using hm

/-- For an actual successful dynamic dispatch, the code-set inspection
gives membership in the same checked scope; this is not a universally
assumed property of all possible machine callees. -/
theorem dynamic_call_scope {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {x j : Nat} {vars : Env} {xs : List Nat}
    (h : AtCore c g ρ st w.f) (ready : WhoReady c w (.val x))
    (check : whoScopeCheck xs w (.val x) = true)
    (actual : whoE st ρ (.val x) = .ok (j,vars)) : j ∈ xs := by
  have hs := who_scoped_core h ready check
  rw [actual] at hs
  exact hs.1

end Ku.Event.Revised
