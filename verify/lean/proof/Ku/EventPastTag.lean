import Ku.EventTagEdges
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000

theorem cov_tag_free {g : Call} {ρ : Env} {st : St} {f : Fact}
    (h : Cov g ρ st f) (x : Nat) : Cov g ρ st {f with vs := f.vs.modify x fun v => {v with free := true}} := by
  refine {h with size := ?_, there := ?_, vars := ?_}
  · simpa using h.size
  · intro y hy
    simp only [getD_free] at hy
    split at hy <;> exact h.there y hy
  · intro y o b hy hb hl
    simp only [getD_free]
    split
    · exact val_free (h.vars y o b hy hb hl)
    · exact h.vars y o b hy hb hl

theorem tag_free_cov {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact}
    (h : Cov g ρ st f) (p : Place) (tags : List Nat) : Cov g ρ st (tagFree c p f tags) := by
  unfold tagFree
  split
  · split
    · exact cov_tag_free h _
    · exact h
  · exact h

theorem tag_edge_cov {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact} {p : Place}
    {ls : List (List Nat)} {t : Nat} {l : List Val} {a : Base.At}
    (h : Cov g ρ st f)
    (ha : st.asked = some (p,a)) (hr : st.read a = .ok (.alt t l)) :
    Cov g ρ st (tagEdge c p f ls ((ls.findIdx? (·.contains t)).getD ls.length)) := by
  unfold tagEdge
  have hh := tag_free_cov (c := c) h p (ls.getD ((ls.findIdx? (·.contains t)).getD ls.length) ((List.range (tagTypes c p).length).filter (!ls.flatten.contains ·)))
  refine {hh with asked := ?_}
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
        have oldAsked := h.asked
        rw [hf] at oldAsked
        obtain ⟨b,hb,hway,_⟩ := oldAsked
        rw [ha] at hb
        cases hb
        simp only [Option.getD_some,hs,Asked]
        exact ⟨a,ha,hway,fun _ => ⟨t,l,hr,ht⟩⟩

end Ku.Event.Revised
