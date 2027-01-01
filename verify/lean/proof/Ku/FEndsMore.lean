import Ku.FEnds

/-! # Not used yet by `f_scoped_right`: what G, H and I need to give it what it asks for -/

namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- All three end-like events share the actual machine and judge steps.
The per-variable G/H/I interfaces are EndRules, whose proof does not
assume the Cov of the entire list. -/
theorem event_ends {pr : Prog} {rest : Rest} {fuel k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {l : List Nat}
    {c : Cx} {g : Call} {w : W} {Q : Val × St → Prop}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .end_ l ∨ e.what = .turn l ∨ e.what = .fail l)
    (hc : Cov g ρ st w.f)
    (okClean : Ok c ((cleanJ e.gone c) w).2)
    (okEnds : Ok c ((endsJ l e.gone c) w).2)
    (clean : CleanRule c rest g ρ st w e.gone)
    (rules : ∀ g' s, EndRules c g' ρ l s ((cleanJ e.gone c) w).2)
    (guard : ∀ s, GuardRule ρ s e)
    (edge : ∀ g', EdgeRule rest k e g' ρ ((endsJ l e.gone c) w).2.f Q) :
    Safe (step pr rest fuel (.ev k i ρ) st) Q := by
  rw [end_machine hf he hw]
  refine Safe.bind (clean hc okClean) (fun (_,s) _ ⟨g',hcov⟩ => ?_)
  have ok : Ok c (endRun c l ((cleanJ e.gone c) w).2) := by rwa [← endsJ_fact]
  have hcov' := ends_loop_cov hcov ok (rules g' s)
  rw [← endsJ_fact] at hcov'
  exact on_cov hcov' (edge g') (guard (ρ.ends s l))
    (by intro p hp; rcases hw with hw | hw | hw <;> rw [hw] at hp <;> cases hp)

end Ku.Event
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- The existing E end evidence excludes aliasing with any other variable,
so killing an ended variable cannot kill a differently named live slot. -/
theorem EndRules.names {c : Cx} {g : Call} {ρ : Env} {l : List Nat} {st : St} {w : W}
    (h : EndRules c g ρ l st w) :
    ∀ x ∈ l, ∀ o, ρ.lookup x = some o → ∀ y, ρ.lookup y = some o → y = x := by
  induction l generalizing st w with
  | nil => simp
  | cons x l ih =>
    intro z hz o ho y hy
    rcases List.mem_cons.mp hz with eq | hm
    · subst z
      exact (h.1.present o ho).1.vars y hy
    · exact ih h.2 z hm o ho y hy

end Ku.Event.Revised
