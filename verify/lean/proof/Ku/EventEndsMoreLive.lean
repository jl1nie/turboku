import Ku.EventLiveEnd
import Ku.EventTurnCase
import Ku.EventFailCase
import Ku.EventMoreControl

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem endOne_more_none {c : Cx} {x : Nat} :
    Tri c (fun _ => True) (endOneJ x) fun _ w => w.f.more = none := by
  unfold endOneJ
  refine by_seq endGuard_tri fun _ => ?_
  refine by_seq (tri_upd (fun _ _ => trivial)) fun _ => ?_
  refine by_seq (tri_upd (fun _ _ => trivial)) fun _ => ?_
  have h : Tri c (fun _ => True) (act {loc := .var x} .gone) fun _ w => w.f.more = none :=
    tri_act (F := fun _ => True) (G := fun f => f.more = none)
      (fun _ _ _ => by simp [Cx.actOn])
  refine tri_bind h fun _ => ?_
  refine by_seq ?_ fun _ => tri_upd fun _ h => h
  unfold loses
  exact by_read (tri_upd fun _ h => h)

theorem endRun_more_none {c : Cx} {l : List Nat} {w : W}
    (h : l ≠ []) (ok : Ok c (endRun c l w)) :
    (endRun c l w).f.more = none := by
  induction l generalizing w with
  | nil => contradiction
  | cons x xs ih =>
    rw [endRun_cons] at ok ⊢
    cases xs with
    | nil => exact endOne_more_none.spec w trivial ok
    | cons y ys => exact ih (by simp) ok

/-- The three end-like instructions share the same actual cleanup and
machine ends. The I condition is about the actual resulting fact,
not about an arbitrary successor state. -/
theorem event_ends_more_live {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {M : Form} {g : Call} {w : W} {l : List Nat}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (matching : (e.what = .end_ l ∧ ((M.cx k).f.evs.getD i default).what = .end_ l) ∨
      (e.what = .turn l ∧ ((M.cx k).f.evs.getD i default).what = .turn l) ∨
      (e.what = .fail l ∧ ((M.cx k).f.evs.getD i default).what = .fail l))
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtMore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (ok : Ok (M.cx k) ((cleanJ e.gone (M.cx k)) (reset w i)).2)
    (okEnd : Ok (M.cx k) (judgeAfter (M.cx k) i w))
    (clean : MoreCleanRule M.S (M.cx k) k rest g ρ st (reset w i) e.gone (M.dead k i))
    (rules : ∀ g' s, Grown g g' → At (M.cx k) g' ρ s ((cleanJ e.gone (M.cx k)) (reset w i)).2.f →
      EndRules (M.cx k) g' ρ l s ((cleanJ e.gone (M.cx k)) (reset w i)).2)
    (local_ : ∀ g', Grown g g' → EndLocal g' ρ l)
    (dead : DeadEdges M k e (M.dead k i ++ l))
    (guard : GuardRule (M.cx k) ρ e (judgeAfter (M.cx k) i w).f)
    (selected : SelectedRule (M.cx k) i w ρ e)
    (edge : MoreEdgeRule M rest k i w g ρ) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  have hw : e.what = .end_ l ∨ e.what = .turn l ∨ e.what = .fail l := by
    rcases matching with h | h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr h.1)
  have after : judgeAfter (M.cx k) i w = ((endsJ l e.gone (M.cx k)) (reset w i)).2 := by
    rcases matching with h | h | h
    · exact end_after h.2 gone
    · exact turn_after h.2 gone
    · exact fail_after h.2 gone
  rw [end_machine hf he hw]
  refine Safe.bind (clean h live ok) fun (_,s) _ ⟨g',hg,ha,hl⟩ => ?_
  have eq := after.trans (endsJ_fact (M.cx k) (reset w i) l e.gone)
  have hr := rules g' s hg ha.toAt
  have hh := ends_at ha.toAt (eq ▸ okEnd) hr (local_ g' hg)
  have hm : More g' ρ (ρ.ends s l) (judgeAfter (M.cx k) i w).f := by
    cases l with
    | nil =>
      have same : (ρ.ends s []).objs = s.objs := by
        simp only [Env.ends,List.filterMap_nil,List.foldl_nil,St.kill,List.contains_nil,Bool.false_eq_true,ite_false]
        apply List.ext_getElem?
        intro i
        simp [List.getElem?_mapIdx]
      rw [eq]
      change More g' ρ (ρ.ends s []) ((cleanJ e.gone (M.cx k)) (reset w i)).2.f
      exact ha.more.same_objects same
    | cons x xs =>
      apply More.none
      rw [eq]
      exact endRun_more_none (by simp) (eq ▸ okEnd)
  exact on_more_live_dead hg ⟨congrArg W.f eq.symm ▸ hh,hm⟩
    (hl.ends (l := l)) dead guard selected edge
    (by intro p hp; rcases hw with hw | hw | hw <;> rw [hw] at hp <;> cases hp)

#print axioms endOne_more_none
#print axioms endRun_more_none
#print axioms event_ends_more_live
end Ku.Event.Revised
