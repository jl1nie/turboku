import Ku.EventSet
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

mutual
def eraseCount : Val → Val
  | .tup l => .tup (eraseCounts l)
  | .own k l => .own k (eraseCounts l)
  | .alt t l => .alt t (eraseCounts l)
  | .list l _ => .list (eraseCounts l) 0
  | v => v
def eraseCounts : List Val → List Val
  | [] => []
  | v :: l => eraseCount v :: eraseCounts l
end

mutual
theorem erase_refs : ∀ v, refs (eraseCount v) = refs v := by
  intro v
  cases v <;> try rfl
  all_goals simp only [eraseCount,refs,erase_refsL]
theorem erase_refsL : ∀ l, refsL (eraseCounts l) = refsL l := by
  intro l
  cases l <;> simp [eraseCounts,refsL,erase_refs,erase_refsL]
end

mutual
theorem erase_codes : ∀ v, codesOf (eraseCount v) = codesOf v := by
  intro v
  cases v <;> try rfl
  all_goals simp only [eraseCount,codesOf,erase_codesL]
theorem erase_codesL : ∀ l, codesL (eraseCounts l) = codesL l := by
  intro l
  cases l <;> simp [eraseCounts,codesL,erase_codes,erase_codesL]
end

mutual
theorem erase_mark : ∀ v, (.mark k a s : Val) ∈ (eraseCount v).owned ↔ .mark k a s ∈ v.owned := by
  intro v
  cases v <;> try rfl
  all_goals first | simp [eraseCount,Val.owned,erase_markL] | simp [eraseCount,Val.owned]
theorem erase_markL : ∀ l, (.mark k a s : Val) ∈ ownedL (eraseCounts l) ↔ .mark k a s ∈ ownedL l := by
  intro l
  cases l <;> simp [eraseCounts,ownedL,erase_mark,erase_markL]
end

theorem erase_nth {l : List Val} {i : Nat} {why : Why} :
    nth (eraseCounts l) i why = (nth l i why).bind (fun v => .ok (eraseCount v)) := by
  induction l generalizing i with
  | nil => rfl
  | cons v l ih =>
    cases i
    · rfl
    · exact ih

theorem erase_junk (s : Shp) : eraseCount s.junk = s.junk := by
  induction s with
  | num => rfl
  | nil => rfl
  | cons a r ih1 ih2 =>
    simp only [Shp.junk]
    cases he : r.junk <;> simp_all [eraseCount,eraseCounts]

theorem erase_sel (v : Val) (s : Sel) :
    (eraseCount v).sel s = (v.sel s).bind (fun u => .ok (eraseCount u)) := by
  cases v <;> cases s <;> try rfl
  all_goals first
    | exact erase_nth
    | (simp only [eraseCount,Val.sel]; split
       · exact erase_nth
       · split <;> simp [Got.bind,erase_junk])

theorem erase_none {v : Val} : eraseCount v = .none ↔ v = .none := by cases v <;> simp [eraseCount]

theorem erase_int {v : Val} {n : Int} : eraseCount v = .int n ↔ v = .int n := by cases v <;> simp [eraseCount]

theorem erase_alt {v : Val} {t : Nat} {l : List Val}
    (h : eraseCount v = .alt t l) : ∃ l', v = .alt t l' := by
  cases v <;> simp only [eraseCount,Val.alt.injEq] at h <;> try contradiction
  obtain ⟨rfl,_⟩ := h
  exact ⟨_,rfl⟩

theorem erase_get {v : Val} {w : List Sel} :
    (eraseCount v).get w = (v.get w).bind (fun u => .ok (eraseCount u)) := by
  induction w generalizing v with
  | nil => rfl
  | cons s w ih =>
    simp only [Val.get,erase_sel]
    cases h : v.sel s <;> simp [Got.bind,ih]

theorem erase_get_forward {v v' u : Val} {w : List Sel}
    (h : eraseCount v = eraseCount v') (hu : v.get w = .ok u) :
    ∃ u', v'.get w = .ok u' ∧ eraseCount u = eraseCount u' := by
  have e : (eraseCount v').get w = .ok (eraseCount u) := by rw [← h,erase_get,hu]; rfl
  rw [erase_get] at e
  cases he : v'.get w <;> simp_all [Got.bind]

theorem erase_sel_forward {v v' u : Val} {s : Sel}
    (h : eraseCount v = eraseCount v') (hu : v.sel s = .ok u) :
    ∃ u', v'.sel s = .ok u' ∧ eraseCount u = eraseCount u' := by
  have e : (eraseCount v').sel s = .ok (eraseCount u) := by rw [← h,erase_sel,hu]; rfl
  rw [erase_sel] at e
  cases he : v'.sel s <;> simp_all [Got.bind]

theorem erase_set_list {l : List Val} {v u : Val} {i : Nat}
    (he : eraseCount v = eraseCount u) (h : l[i]? = some v) :
    eraseCounts (l.set i u) = eraseCounts l := by
  induction l generalizing i with
  | nil => simp at h
  | cons v' l ih =>
    cases i
    · simp at h; subst v'; simp [eraseCounts,he]
    · simp only [List.getElem?_cons_succ] at h
      simp [eraseCounts,ih h]

/-- A junk value has no list at any path. Thus a mismatched raw enum
branch cannot be the target of changing a list length. -/
inductive NoList : Val → Prop
  | int : NoList (.int n)
  | junk : NoList .junk
  | tup : (∀ v ∈ l, NoList v) → NoList (.tup l)

theorem junk_no_list (s : Shp) : NoList s.junk := by
  induction s with
  | num => exact .junk
  | nil => exact .tup (by simp)
  | cons a r ih1 ih2 =>
    simp only [Shp.junk]
    cases he : r.junk
    all_goals try (exact .tup (by intro v hv; simp at hv; subst v; exact ih1))
    case tup l =>
      rw [he] at ih2
      cases ih2 with
      | tup ht => exact .tup (by intro v hv; simp at hv; rcases hv with rfl | hv; exact ih1; exact ht _ hv)

theorem NoList.get (h : NoList v) (he : v.get w = .ok u) : NoList u := by
  induction w generalizing v with
  | nil => cases he; exact h
  | cons s w ih =>
    obtain ⟨v',hs,hg⟩ := Got.bind_ok he
    apply ih _ hg
    cases h with
    | int => cases s <;> cases hs
    | junk => cases s <;> cases hs
    | tup ht =>
      cases s <;> try cases hs
      all_goals exact ht _ (List.mem_of_getElem? (nth_ok hs))

theorem list_count_set {v v' : Val} {w : List Sel} {l : List Val} {old new : Nat}
    (h : v.get w = .ok (.list l old)) (hs : v.set w (.list l new) = .ok v') :
    eraseCount v' = eraseCount v := by
  induction w generalizing v v' with
  | nil => cases h; cases hs; rfl
  | cons s w ih =>
    obtain ⟨u,hu,hget⟩ := Got.bind_ok h
    cases v <;> cases s <;> try (simp [Val.sel] at hu; done)
    all_goals try
      (simp only [Val.set,hu,bind,Got.bind] at hs
       obtain ⟨u',hset,ee⟩ := Got.bind_ok hs
       cases ee
       simp only [eraseCount]
       rw [erase_set_list (ih hget hset).symm (nth_ok hu)]
       done)
    all_goals
      rename_i t l0 tag j raw
      by_cases he : t = tag
      · simp only [Val.sel,he,ite_true] at hu
        simp only [Val.set,Val.sel,he,ite_true,hu,bind,Got.bind] at hs
        obtain ⟨u',hset,ee⟩ := Got.bind_ok hs
        cases ee
        simp only [eraseCount]
        rw [erase_set_list (ih hget hset).symm (nth_ok hu),he]
      · cases raw with
        | none => simp [Val.sel,he] at hu
        | some r =>
          simp [Val.sel,he] at hu
          subst u
          have hh := (junk_no_list r).get hget
          cases hh

#print axioms erase_refs
#print axioms erase_codes
#print axioms erase_mark
#print axioms erase_get_forward
#print axioms list_count_set
end Ku.Event.Revised
