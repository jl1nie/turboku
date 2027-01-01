import Ku.EventPutOrdinaryRoot
import Ku.EventPutOrdinaryLive
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000

/-- Judge's whole branch is only the bare variable case. Globals go
through find/write/store even with an empty syntactic path. -/
def PutNotBareVar (p : Place) : Prop := p.way ≠ [] ∨ ∃ n, p.root = .glob n

theorem put_not_bare_judge {node : Ku.Mean.Node} {p : Place} {x : Nat}
    (h : node.what = .put p x) (kind : PutNotBareVar p) (l : List (Nat × Bool)) :
    Ku.Judge.does node (some l) = putNestedJ p x l := by
  rcases kind with hway | ⟨n,hn⟩
  · exact put_nested_judge h hway l
  · cases p with
    | mk root way =>
      change root = .glob n at hn
      subst root
      unfold Ku.Judge.does putNestedJ putCleanJ putPrepJ putWritesJ putBaseJ putStoresJ putMoreJ
      rw [h]
      simp only [bind_assoc,judge_bind_ite,pure_bind]

theorem put_not_bare_after {c : Cx} {i : Nat} {w : W} {e : Ev} {p : Place} {x : Nat}
    (hj : (c.f.evs.getD i default).what = .put p x) (kind : PutNotBareVar p)
    (gone : c.f.gone.map (·.getD i []) = some e.gone) :
    judgeAfter c i w = putPost c (reset w i) x e.gone p := by
  unfold judgeAfter
  rw [gone,put_not_bare_judge hj kind]
  rfl

theorem not_bare_kept {pr : Prog} {st : St} {ρ : Env} {k : Nat} {p : Place}
    (kind : PutNotBareVar p) : st.kept pr ρ k p = .ok () := by
  rcases kind with h | ⟨n,h⟩
  · exact ordinary_kept h
  · cases p with
    | mk root way => change root = .glob n at h; subst root; rfl

#print axioms put_not_bare_judge
#print axioms put_not_bare_after
#print axioms not_bare_kept
end Ku.Event.Revised
