import Ku.GParts
/-! # G 23: a world without nodes, marks, functions as values and pointers of the source -/
namespace Ku.Cover
open Ku.Base
set_option autoImplicit true
section
variable {S : World} {T : Objs} {st : St} {v : Val} {t : Ty} {r : Ref}
theorem ownedL_mem {l : List Val} {m : Val} : m ∈ ownedL l → ∃ v ∈ l, m ∈ v.owned := by
  induction l with
  | nil => intro h; simp [ownedL] at h
  | cons a l ih =>
    intro h
    simp only [ownedL, List.mem_append] at h
    rcases h with h | h
    · exact ⟨a, List.mem_cons_self .., h⟩
    · obtain ⟨v, h1, h2⟩ := ih h; exact ⟨v, List.mem_cons_of_mem _ h1, h2⟩
theorem codesL_mem' {l : List Val} {m : Nat × List (Nat × Nat)} : m ∈ codesL l → ∃ v ∈ l, m ∈ codesOf v := by
  induction l with
  | nil => intro h; simp [codesL] at h
  | cons a l ih =>
    intro h
    simp only [codesL, List.mem_append] at h
    rcases h with h | h
    · exact ⟨a, List.mem_cons_self .., h⟩
    · obtain ⟨v, h1, h2⟩ := ih h; exact ⟨v, List.mem_cons_of_mem _ h1, h2⟩
theorem bare_fits {H : Bool} (bare : S.bare = true) (h : Fits S H T v t) : (∀ k a s, .mark k a s ∉ v.owned) ∧ ∀ c, c ∉ codesOf v := by
  have kid : ∀ {l : List Val} {ts : List Ty}, l.length = ts.length → (∀ (n : Nat) (v : Val) (t : Ty), l[n]? = some v → ts[n]? = some t → (∀ k a s, .mark k a s ∉ v.owned) ∧ ∀ c, c ∉ codesOf v) → ∀ v ∈ l, (∀ k a s, .mark k a s ∉ v.owned) ∧ ∀ c, c ∉ codesOf v := by
    intro l ts e h v hv
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hv
    have lt := (List.getElem?_eq_some_iff.mp hn).1
    exact h n v _ hn (List.getElem?_eq_getElem (e ▸ lt))
  have all : ∀ {l : List Val}, (∀ v ∈ l, (∀ k a s, .mark k a s ∉ v.owned) ∧ ∀ c, c ∉ codesOf v) → (∀ k a s, .mark k a s ∉ ownedL l) ∧ ∀ c, c ∉ codesL l := fun h =>
    ⟨fun k a s hm => have ⟨v, h1, h2⟩ := ownedL_mem hm; (h v h1).1 k a s h2, fun c hm => have ⟨v, h1, h2⟩ := codesL_mem' hm; (h v h1).2 c h2⟩
  induction h with
  | tup e _ ih => exact all (kid e ih)
  | own _ e _ ih => exact ⟨fun k a s h => by simp [Val.owned] at h, (all (kid e ih)).2⟩
  | mark _ h => rw [bare] at h; cases h
  | arr _ _ ih => exact all ih
  | @list l t n k e1 e2 _ ih =>
    refine all fun v hv => ?_
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hv
    by_cases hn : v = .none
    · subst hn; exact ⟨fun _ _ _ h => by simp [Val.owned] at h, fun _ h => by simp [codesOf] at h⟩
    · exact ih i v (.inl hn) hi
  | alt _ e _ ih => exact all (kid e ih)
  | code => first | (rename_i h; rw [bare] at h; cases h; done) | simp_all
  | _ => exact ⟨fun _ _ _ h => by simp [Val.owned] at h, fun _ h => by simp [codesOf] at h⟩
theorem bare_arena (hm : Mem S T st) (bare : S.bare = true) {o : Nat} {b : Obj} (h : st.objs[o]? = some b) : b.arena = none := by
  have lt : o < T.n := hm.size ▸ (List.getElem?_eq_some_iff.mp h).1
  have := hm.bare bare o lt
  cases e : b.arena with
  | none => rfl
  | some a => rw [(hm.node o b h).mpr (by rw [e]; rfl)] at this; cases this
theorem bare_node (hm : Mem S T st) (bare : S.bare = true) : ¬ OfNode st r := fun ⟨_, h1, h2⟩ => by rw [bare_arena hm bare h1] at h2; cases h2
theorem bare_there (hm : Mem S T st) (bare : S.bare = true) (h : Leads st r) : There st r := by
  intro k hk
  cases hk with
  | here => exact h
  | on _ h1 h2 _ => rw [bare_arena hm bare h1] at h2; cases h2
end
#print axioms bare_fits
end Ku.Cover
