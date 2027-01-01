import Ku.EventPastControl
import Ku.EventEndsMoreLive
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem ends_typ_core {c : Cx} {g : Call} {ρ : Env} {st : St} {l : List Nat}
    (ht : TypCore c g ρ st) (local_ : EndLocal g ρ l) : TypCore c g ρ (ρ.ends st l) := by
  refine ⟨ht.mine,ht.inner,ht.hot,ht.D,?_,ht.vars,?_,?_,ht.globTy,ht.text,ht.globs,ht.entry⟩
  · refine ⟨?_,?_,?_⟩
    · intro o b hb
      obtain ⟨a,ha,_,hv,_⟩ := ends_back hb
      rw [hv]; exact ht.typed.fits o a ha
    · intro o b hb
      obtain ⟨a,ha,har,_,_⟩ := ends_back hb
      rw [har]; exact ht.typed.node o a ha
    · intro o b hb htext
      obtain ⟨a,ha,_,_,_⟩ := ends_back hb
      exact ht.typed.text o a ha htext
  · intro n hn
    obtain ⟨b,hb,hl,hv⟩ := ht.full n hn
    refine ⟨b,?_,hl,hv⟩
    rw [ends_keep]
    · exact hb
    · intro hm
      obtain ⟨x,hx,ho⟩ := List.mem_filterMap.mp hm
      have := (local_ x hx n ho).1
      omega
  · obtain ⟨b,hb,hl⟩ := ht.first
    refine ⟨b,?_,hl⟩
    rw [ends_keep]
    · exact hb
    · intro hm
      obtain ⟨x,hx,ho⟩ := List.mem_filterMap.mp hm
      exact (local_ x hx 0 ho).2 rfl
/-- The three end-like instructions share the same actual cleanup and
machine ends. The I condition is about the actual resulting fact,
not about an arbitrary successor state. -/
theorem event_ends_core {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {M : Form} {g : Call} {w : W} {l : List Nat}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (matching : (e.what = .end_ l ∧ ((M.cx k).f.evs.getD i default).what = .end_ l) ∨
      (e.what = .turn l ∧ ((M.cx k).f.evs.getD i default).what = .turn l) ∨
      (e.what = .fail l ∧ ((M.cx k).f.evs.getD i default).what = .fail l))
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (ok : Ok (M.cx k) ((cleanJ e.gone (M.cx k)) (reset w i)).2)
    (okEnd : Ok (M.cx k) (judgeAfter (M.cx k) i w))
    (clean : CoreCleanRule M.S (M.cx k) k rest g ρ st (reset w i) e.gone (M.dead k i))
    (rules : ∀ g' v s, Grown g g' → rest (.vars e.gone ρ) st = .ok (v,s) → AtCore (M.cx k) g' ρ s ((cleanJ e.gone (M.cx k)) (reset w i)).2.f → Live M.S g' k ρ s (M.dead k i) →
      EndRules (M.cx k) g' ρ l s ((cleanJ e.gone (M.cx k)) (reset w i)).2)
    (local_ : ∀ g', Grown g g' → EndLocal g' ρ l)
    (dead : DeadEdges M k e (M.dead k i ++ l))
    (guard : CoreGuardRule (M.cx k) ρ e (judgeAfter (M.cx k) i w).f)
    (selected : CoreSelectedRule (M.cx k) i w ρ e)
    (edge : CoreEdgeRule M rest k i w g ρ) :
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
  refine Safe.bind (clean h live ok) fun (v,s) actual ⟨g',hg,ha,hl⟩ => ?_
  have eq := after.trans (endsJ_fact (M.cx k) (reset w i) l e.gone)
  have hr := rules g' v s hg actual ha hl
  have hcov := ends_loop_cov ha.cov (eq ▸ okEnd) hr
  have htyp := ends_typ_core ha.typ (local_ g' hg)
  have htab := ends_tab (l := l) ha.tab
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
  exact on_core_live_dead hg ⟨congrArg W.f eq.symm ▸ hcov,htyp,htab,hm⟩
    (hl.ends (l := l)) dead guard selected edge
    (by intro p hp; rcases hw with hw | hw | hw <;> rw [hw] at hp <;> cases hp)

#print axioms ends_typ_core
#print axioms event_ends_core
end Ku.Event.Revised
