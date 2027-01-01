import Ku.EventEnds
import Ku.EventInLocCore
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

local instance : LawfulMonad Base.Got :=
  LawfulMonad.mk' Base.Got (by intro α x; cases x <;> rfl) (by intros; rfl)
    (by intro α β γ x f g; cases x <;> rfl)

theorem tri_onward_f {c : Cx} {f : Fact} {next : Loc → J (List Loc)}
    (hn : ∀ a, Tri c (fun w => w.f = f) (next a) fun _ w => w.f = f) :
    ∀ n l, Tri c (fun w => w.f = f) (onward next n l) fun _ w => w.f = f := by
  intro n
  induction n with
  | zero =>
    intro l
    exact tri_bind (Q := fun _ _ => False) tri_err fun _ => tri_pure fun _ h => h.elim
  | succ n ih =>
    intro l
    unfold onward
    refine tri_bind (tri_mapM (Z := fun _ _ => True) fun a _ => (hn a).post fun _ _ h => ⟨h,trivial⟩) fun r => ?_
    refine tri_ite (fun _ => tri_pure fun _ h => h.1) fun _ => (ih _).pre fun _ h => h.1

/-- The actual extra deep read records every non-variable location
returned by deep. For variables, deep itself already checked usable. -/
def deepVisit (l : Loc) : J Unit := match l with | .var _ => pure () | _ => do touch l; looks l

theorem tri_deepVisit_recorded {c : Cx} {f : Fact} {l : Loc} :
    Tri c (fun w => w.f = f) (deepVisit l) fun _ w =>
      w.f = f ∧ ((∀ x, l ≠ .var x) → Seen c l ∧ PastRecorded c f l) := by
  unfold deepVisit
  cases l
  · exact tri_pure fun _ h => ⟨h,fun hn => (hn _ rfl).elim⟩
  all_goals
    refine tri_bind (tri_touch (· = f)) fun _ => ?_
    exact (tri_pull (tri_looks_recorded (c := c)) fun seen =>
      tri_looks_recorded.post fun _ _ h => ⟨h.1,fun _ => ⟨seen,h.2⟩⟩).pre
      fun _ h => ⟨h.1,h.2⟩

theorem tri_deep_visits {c : Cx} {f : Fact} {ls : List Loc} :
    Tri c (fun w => w.f = f) (ls.forM deepVisit) fun _ w =>
      w.f = f ∧ ∀ l ∈ ls, (∀ x, l ≠ .var x) → Seen c l ∧ PastRecorded c f l := by
  exact tri_forM fun a _ => tri_deepVisit_recorded

/-- Connect the proof of the traversal directly to the exact forIn
form emitted by the judge's do notation. -/
theorem deep_visits_actual (ls : List Loc) :
    (do for l in ls do match l with | .var _ => pure () | _ => touch l; looks l : J Unit)
      = ls.forM deepVisit := by
  have he : (fun l (_ : PUnit) => (match l with | .var _ => pure (.yield PUnit.unit) | _ => do touch l; looks l; pure (.yield PUnit.unit) : J (ForInStep PUnit))) =
      (fun l (_ : PUnit) => (do deepVisit l; pure (.yield PUnit.unit) : J (ForInStep PUnit))) := by
    funext l u
    cases l <;> rfl
  rw [he]
  exact forIn_unit_event ls deepVisit

theorem tri_deep_visits_actual {c : Cx} {f : Fact} {ls : List Loc} :
    Tri c (fun w => w.f = f)
      (do for l in ls do match l with | .var _ => pure () | _ => touch l; looks l)
      fun _ w => w.f = f ∧ ∀ l ∈ ls, (∀ x, l ≠ .var x) → Seen c l ∧ PastRecorded c f l := by
  exact (congrArg (fun z => Tri c (fun w => w.f = f) z _) (deep_visits_actual ls)).mpr
    tri_deep_visits

end Ku.Event
