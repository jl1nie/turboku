import Ku.EventCore
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem getD_free {vs : Array VF} (x y : Nat) :
    (vs.modify x fun v => {v with free := true}).getD y {} =
      if x = y ∧ y < vs.size then {vs.getD y {} with free := true} else vs.getD y {} := by
  simp only [Array.getD,Array.size_modify]
  split
  · rename_i h
    have hm := Array.getElem_modify (xs := vs) (j := x) (i := y) (f := fun v => {v with free := true}) (by simpa using h)
    simpa [h] using hm
  · rename_i h
    simp [h]

theorem val_free {g : Call} {ρ : Env} {st : St} {v : Val} {A : VF}
    (h : Val' g ρ st v A) : Val' g ρ st v {A with free := true} :=
  ⟨h.empty,h.full,h.loans,h.codes,h.good⟩

def tagWhole (p : Place) : Option Nat := match p.root,p.way with | .var x,[] => some x | _,_ => none

def tagTypes (c : Cx) (p : Place) : List (List Ty) :=
  match (tagWhole p).map (c.f.types.getD · .void) with | some (.enum i a) => c.D.variants i a | _ => []

def tagFree (c : Cx) (p : Place) (f : Fact) (tags : List Nat) : Fact :=
  match tagWhole p with
  | some x => if !(tagTypes c p).isEmpty && tags.all (fun t => !((tagTypes c p).getD t []).any c.D.own)
      then {f with vs := f.vs.modify x fun v => {v with free := true}} else f
  | none => f

theorem tag_free_asked (c : Cx) (p : Place) (f : Fact) (tags : List Nat) :
    (tagFree c p f tags).asked = f.asked := by
  unfold tagFree
  split <;> try rfl
  split <;> rfl

def tagEdge (c : Cx) (p : Place) (f : Fact) (ls : List (List Nat)) (j : Nat) : Fact :=
  { tagFree c p f (ls.getD j ((List.range (tagTypes c p).length).filter (!ls.flatten.contains ·))) with
    asked := match ls[j]?, f.asked with | some tags, some (q,_,vs) => some (q,tags,vs) | _,_ => none }

def tagAll (w : W) (ls : List (List Nat)) : Bool :=
  w.many > 0 && (List.range w.many).all ls.flatten.contains

theorem goes_tag {c : Cx} {i : Nat} {w : W} {p : Place} {ls : List (List Nat)}
    (hw : (c.f.evs.getD i default).what = .tag p)
    (hb : (c.f.evs.getD i default).by_ = .tag ls)
    (he : (judgeAfter c i w).ends = false) :
    (goes c i w).2 = ((c.f.evs.getD i default).to.mapIdx fun j t => (j,t)).filterMap
      (fun (j,t) => if tagAll (judgeAfter c i w) ls && j ≥ ls.length then none
                    else some (t,tagEdge c p (judgeAfter c i w).f ls j)) := by
  unfold goes
  dsimp only
  have h0 : (((does (c.f.evs.getD i default) (c.f.gone.map (·.getD i []))).run c).run
    {w with gone := [], ends := false, now := i} |>.2).ends = false := he
  simp only [h0,Bool.false_eq_true,ite_false,hw,hb]
  rfl

theorem tag_idx_not_pruned {w : W} {ls : List (List Nat)} {t : Nat}
    (bound : t < w.many) :
    (tagAll w ls && decide ((ls.findIdx? (·.contains t)).getD ls.length ≥ ls.length)) = false := by
  cases h : ls.findIdx? (·.contains t) with
  | some j =>
    obtain ⟨hj,_,_⟩ := List.findIdx?_eq_some_iff_getElem.mp h
    simp [show ¬j ≥ ls.length by omega]
  | none =>
    have hn : ¬ t ∈ ls.flatten := by
      intro ht
      obtain ⟨tags,hm,ht⟩ := List.mem_flatten.mp ht
      have := List.findIdx?_eq_none_iff.mp h tags hm
      simp [ht] at this
    have hh : tagAll w ls = false := by
      unfold tagAll
      apply Bool.eq_false_iff.mpr
      intro h
      simp only [Bool.and_eq_true] at h
      have a := h.2
      have := List.all_eq_true.mp a t (List.mem_range.mpr bound)
      exact hn (List.contains_iff_mem.mp this)
    simp [hh]

end Ku.Event.Revised
