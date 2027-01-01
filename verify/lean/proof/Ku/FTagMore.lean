import Ku.EventOpenCacheShape
import Ku.EventPastTag
import Ku.FTag

/-! # Not used yet by `f_scoped_right`: what G, H and I need to give it what it asks for -/

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem RootCacheShape.tag_clean {st s s' : St} {ρ : Env} {p : Place} {a : Base.At}
    (read : readP st ρ p = .ok (a,s,v)) (keep : s'.asked = some (p,a)) :
    RootCacheShape s' := by
  have h := RootCacheShape.tag (readP_place read)
  exact h.of_asked keep

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000

theorem empty_vars_step (pr : Prog) (rest : Rest) (fuel : Nat) :
    EmptyVarsRule (step pr rest fuel) := by
  intro ρ st
  rfl

theorem selected_tag_core {c : Cx} {i : Nat} {w : W} {ρ : Env} {e : Ev}
    {p : Place} {ls : List (List Nat)}
    (hw : (c.f.evs.getD i default).what = .tag p)
    (hb : (c.f.evs.getD i default).by_ = .tag ls)
    (ht : (c.f.evs.getD i default).to = e.to)
    (he : (judgeAfter c i w).ends = false)
    (bound : ∀ g st a t l, AtCore c g ρ st (judgeAfter c i w).f → Settled g ρ st →
      st.asked = some (p,a) → st.read a = .ok (.alt t l) → t < (judgeAfter c i w).many) :
    TagSelectedCoreRule c i w ρ e p ls := by
  intro g st a t l j h settled ha hr hj
  let idx := (ls.findIdx? (·.contains t)).getD ls.length
  refine ⟨tagEdge c p (judgeAfter c i w).f ls idx,?_,tag_edge_cov h.cov ha hr⟩
  rw [goes_tag hw hb he,ht]
  apply List.mem_filterMap.mpr
  have hi := (List.getElem?_eq_some_iff.mp hj).1
  refine ⟨(idx,j),List.mem_mapIdx.mpr ⟨idx,hi,?_⟩,?_⟩
  · exact congrArg (fun j => (idx,j)) (List.getElem?_eq_some_iff.mp hj).2
  · have hn := tag_idx_not_pruned (bound g st a t l h settled ha hr) (ls := ls)
    simp only [idx,hn,Bool.false_eq_true,ite_false]

end Ku.Event.Revised
