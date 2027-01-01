import Ku.EventJoin
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- G/H/I: the same cleanup contract with an optional carried assertion.
The two facts are the actual judge states at the boundaries of .vars.
This does not assume the enclosing event or its continuation is safe. -/
def CarryCleanRule (c : Cx) (rest : Rest) (g : Call) (ρ : Env)
    (st : St) (l : List (Nat × Bool)) (f : Fact) (w' : W) (P : Call → St → Prop) : Prop :=
  At c g ρ st f → P g st → Ok c w' →
    Safe (rest (.vars l ρ) st) fun (_,s) => ∃ g', Grown g g' ∧ At c g' ρ s w'.f ∧ P g' s

theorem plain_clean {c : Cx} {rest : Rest} {g : Call} {ρ : Env} {st : St} {w : W} {l : List (Nat × Bool)}
    (h : CarryCleanRule c rest g ρ st l w.f ((cleanJ l c) w).2 (fun _ _ => True)) :
    LocalCleanRule c rest g ρ st w l := by
  intro ha ok
  exact (h ha trivial ok).map fun (_,s) ⟨g',hg,ht,_⟩ => ⟨g',hg,ht⟩

theorem done_cov_from {M : Form} {rest : Rest} {k i : Nat} {e : Ev} {g g0 : Call}
    {ρ : Env} {st : St} {w w0 : W}
    (grown : Grown g g0) (h : At (M.cx k) g0 ρ st w0.f)
    (ok : Ok (M.cx k) ((cleanJ e.gone (M.cx k)) w0).2)
    (clean : LocalCleanRule (M.cx k) rest g0 ρ st w0 e.gone)
    (after : ((cleanJ e.gone (M.cx k)) w0).2.f = (judgeAfter (M.cx k) i w).f)
    (guard : GuardRule (M.cx k) ρ e (judgeAfter (M.cx k) i w).f)
    (selected : SelectedAtRule (M.cx k) i w ρ e)
    (edge : LocalEdgeRule M rest k i w g ρ) (notTag : ∀ p, e.what ≠ .tag p) :
    Safe (doneE rest k e st ρ) fun (v,s) => M.Ret k g v s := by
  unfold doneE
  exact Safe.bind (clean h ok) fun (_,s) _ ⟨g',hg,ha⟩ =>
    on_cov (grown.trans hg) (after ▸ ha) guard selected edge notTag

#print axioms plain_clean
#print axioms done_cov_from
end Ku.Event.Revised
