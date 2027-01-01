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

end Ku.Event.Revised
