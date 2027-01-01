import Ku.EventCore
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem goes_when_empty {c : Cx} {i : Nat} {w : W} {n : NumE} {all : Bool}
    (hb : (c.f.evs.getD i default).by_ = .when [] all n)
    (he : (judgeAfter c i w).ends = false)
    (hn : c.nums = true) :
    (goes c i w).2 = ((c.f.evs.getD i default).to.mapIdx fun j t => (j,t)).filterMap
      (fun (j,t) => (Num.learn (judgeAfter c i w).f.nums n (j == 0)).map
        fun s => (t,{ (judgeAfter c i w).f with nums := s })) := by
  unfold goes
  dsimp only
  have h0 : (((does (c.f.evs.getD i default) (c.f.gone.map (·.getD i []))).run c).run
    {w with gone := [], ends := false, now := i} |>.2).ends = false := he
  simp only [h0,Bool.false_eq_true,ite_false,hb]
  cases (c.f.evs.getD i default).what <;>
    simp only [List.map_nil,List.any_nil,List.append_nil,List.filterMap_nil,List.flatten_nil,List.isEmpty_nil,
      Bool.or_false,hn,ite_true,List.foldl_nil,Bool.and_self]
  all_goals
    simp only [judgeAfter]
    congr 1
    funext a
    obtain ⟨j,t⟩ := a
    cases j <;> simp [Option.map_eq_bind,Function.comp_def] <;> rfl

theorem pick_when_eval {e : Ev} {ρ : Env} {st s : St} {n : NumE} {v : Int}
    (hb : e.by_ = .when [] false n) (hn : n ≠ .any) (hv : n.eval st ρ = .ok (v,s)) :
    pick e ρ st = .ok ((if v = 0 then 1 else 0),s) := by
  cases n <;> simp_all [pick,bind,Got.bind]

theorem selected_when_empty {c : Cx} {i : Nat} {w : W} {ρ : Env} {e : Ev} {n : NumE}
    (hb : e.by_ = .when [] false n)
    (hj : (c.f.evs.getD i default).by_ = .when [] false n)
    (ht : (c.f.evs.getD i default).to = e.to)
    (he : (judgeAfter c i w).ends = false)
    (enabled : c.nums = true) (fine : Num.fine n = true) (notAny : n ≠ .any)
    (guard : GuardRule c ρ e (judgeAfter c i w).f)
    (counts : ∀ g st ν, At c g ρ st (judgeAfter c i w).f →
      numOf ρ st ν → Num.Holds (judgeAfter c i w).f.nums ν → Counts ρ st ν) :
    SelectedRule c i w ρ e := by
  intro g st j s t h _ hp hm
  rcases guard g st h [] false n hb with hs | ⟨v,s',hs,hev,hn⟩
  · have ee : pick e ρ st = .stop := by cases n <;> simp_all [pick,bind,Got.bind]
    rw [ee] at hp; cases hp
  · rw [pick_when_eval hb notAny hev] at hp
    cases hp
    obtain ⟨ν,hν,hholds⟩ := h.cov.nums
    have hv := hn ν hν (counts g st ν h hν hholds)
    have hyes : decide (v ≠ 0) = ((if v = 0 then 1 else 0 : Nat) == 0) := by
      by_cases h : v = 0 <;> simp [h]
    obtain ⟨snum,hsnum,hnew⟩ := Num.learn_right n _ _ v hholds fine hv hyes
    refine ⟨{(judgeAfter c i w).f with nums := snum},?_,?_⟩
    · rw [goes_when_empty hj he enabled,ht]
      apply List.mem_filterMap.mpr
      have lt := (List.getElem?_eq_some_iff.mp hm).1
      refine ⟨((if v = 0 then 1 else 0),t),List.mem_mapIdx.mpr ⟨_,lt,?_⟩,?_⟩
      · simp [← (List.getElem?_eq_some_iff.mp hm).2]
      · simp [hsnum]
    · exact (⟨{h.cov with nums := ⟨ν,hν,hnew⟩},h.typ,h.tab⟩ : At c g ρ st {(judgeAfter c i w).f with nums := snum}).same hs

#print axioms goes_when_empty
#print axioms pick_when_eval
#print axioms selected_when_empty
end Ku.Event.Revised
