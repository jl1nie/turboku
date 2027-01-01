import Ku.EventTag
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

theorem at_free {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact}
    (h : At c g ρ st f) (x : Nat) : At c g ρ st {f with vs := f.vs.modify x fun v => {v with free := true}} := by
  refine ⟨?_,h.typ,h.tab⟩
  refine {h.cov with size := ?_, there := ?_, vars := ?_}
  · simpa using h.cov.size
  · intro y hy
    simp only [getD_free] at hy
    split at hy <;> exact h.cov.there y hy
  · intro y o b hy hb hl
    simp only [getD_free]
    split
    · exact val_free (h.cov.vars y o b hy hb hl)
    · exact h.cov.vars y o b hy hb hl

def tagWhole (p : Place) : Option Nat := match p.root,p.way with | .var x,[] => some x | _,_ => none
def tagTypes (c : Cx) (p : Place) : List (List Ty) :=
  match (tagWhole p).map (c.f.types.getD · .void) with | some (.enum i a) => c.D.variants i a | _ => []

def tagFree (c : Cx) (p : Place) (f : Fact) (tags : List Nat) : Fact :=
  match tagWhole p with
  | some x => if !(tagTypes c p).isEmpty && tags.all (fun t => !((tagTypes c p).getD t []).any c.D.own)
      then {f with vs := f.vs.modify x fun v => {v with free := true}} else f
  | none => f

theorem tag_free_at {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact}
    (h : At c g ρ st f) (p : Place) (tags : List Nat) : At c g ρ st (tagFree c p f tags) := by
  unfold tagFree
  split
  · split
    · exact at_free h _
    · exact h
  · exact h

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

theorem tag_edge_at {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact} {p : Place}
    {ls : List (List Nat)} {t : Nat} {l : List Val} {a : Base.At}
    (h : At c g ρ st f)
    (ha : st.asked = some (p,a)) (hr : st.read a = .ok (.alt t l)) :
    At c g ρ st (tagEdge c p f ls ((ls.findIdx? (·.contains t)).getD ls.length)) := by
  unfold tagEdge
  have hh := tag_free_at h p (ls.getD ((ls.findIdx? (·.contains t)).getD ls.length) ((List.range (tagTypes c p).length).filter (!ls.flatten.contains ·)))
  refine ⟨{hh.cov with asked := ?_},hh.typ,hh.tab⟩
  cases he : ls.findIdx? (·.contains t) with
  | none => simp [Asked]
  | some j =>
    have hmem := List.of_findIdx?_eq_some he
    cases hs : ls[j]? with
    | none => simp [hs,Asked]
    | some tags =>
      have ht : t ∈ tags := by simpa [hs] using hmem
      cases hf : f.asked with
      | none => simp [hs,Asked]
      | some z =>
        obtain ⟨q,old,vs⟩ := z
        have oldAsked := h.cov.asked
        rw [hf] at oldAsked
        obtain ⟨b,hb,hway,_⟩ := oldAsked
        rw [ha] at hb
        cases hb
        simp only [Option.getD_some,hs,Asked]
        exact ⟨a,ha,hway,fun _ => ⟨t,l,hr,ht⟩⟩

theorem selected_tag {c : Cx} {i : Nat} {w : W} {ρ : Env} {e : Ev}
    {p : Place} {ls : List (List Nat)}
    (hw : (c.f.evs.getD i default).what = .tag p)
    (hb : (c.f.evs.getD i default).by_ = .tag ls)
    (ht : (c.f.evs.getD i default).to = e.to)
    (he : (judgeAfter c i w).ends = false)
    (bound : ∀ g st a t l, At c g ρ st (judgeAfter c i w).f → Settled g ρ st →
      st.asked = some (p,a) → st.read a = .ok (.alt t l) → t < (judgeAfter c i w).many) :
    TagSelectedRule c i w ρ e p ls := by
  intro g st a t l j h settled ha hr hj
  let idx := (ls.findIdx? (·.contains t)).getD ls.length
  refine ⟨tagEdge c p (judgeAfter c i w).f ls idx,?_,tag_edge_at h ha hr⟩
  rw [goes_tag hw hb he,ht]
  apply List.mem_filterMap.mpr
  have hi := (List.getElem?_eq_some_iff.mp hj).1
  refine ⟨(idx,j),List.mem_mapIdx.mpr ⟨idx,hi,?_⟩,?_⟩
  · exact congrArg (fun j => (idx,j)) (List.getElem?_eq_some_iff.mp hj).2
  · have hn := tag_idx_not_pruned (bound g st a t l h settled ha hr) (ls := ls)
    simp only [idx,hn,Bool.false_eq_true,ite_false]

#print axioms at_free
#print axioms tag_free_at
#print axioms goes_tag
#print axioms tag_idx_not_pruned
#print axioms tag_edge_at
#print axioms selected_tag
end Ku.Event.Revised
