import Ku.GBegins
import Ku.GNoin
import Ku.EventIntEntry
/-! # G 6: memory where a function begins

The values that it gets lie at the end of memory, each in an object of its own (`params_objs`); all that was there stays as it was. -/
namespace Ku.G
open Ku.Base Ku.Judge Ku.Cover Ku.Event Ku.Event.Revised
set_option autoImplicit true

/-- What the parameters get. -/
structure Gives (S : World) (T0 : Objs) (l : List Nat) (ty : Nat → Ty) (vs : List Val) : Prop where
  nodup : l.Nodup
  size : vs.length = l.length
  fits : ∀ (j x : Nat) (v : Val), l[j]? = some x → vs[j]? = some v → Fits S false T0 v (ty x) ∧ v ≠ .none
def entryT (T0 : Objs) (l : List Nat) (ty : Nat → Ty) : Objs := { n := T0.n + l.length, of := fun o => if o < T0.n then T0 o else ⟨(l.map ty).getD (o - T0.n) .void, false, false⟩ }
def entrySt (st : St) (vs : List Val) : St := { st with asked := none, objs := st.objs ++ vs.map fun v => { val := v } }

variable {ty : Nat → Ty} {vs : List Val} {l : List Nat} {T0 : Objs}
theorem entryT_le : Objs.le T0 (entryT T0 l ty) := ⟨Nat.le_add_right _ _, fun o h => by show (if o < T0.n then T0 o else _) = _; rw [ite_eq_left h]⟩
theorem entryT_new {j x : Nat} (h : l[j]? = some x) : (entryT T0 l ty) (T0.n + j) = ⟨ty x, false, false⟩ := by
  show (if T0.n + j < T0.n then T0 (T0.n + j) else (⟨(l.map ty).getD (T0.n + j - T0.n) .void, false, false⟩ : Is_)) = _
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  simp [h]
theorem entryT_high {o : Nat} (h : ¬ o < T0.n) : ((entryT T0 l ty) o).text = false ∧ ((entryT T0 l ty) o).node = false := by
  show (if o < T0.n then T0 o else (⟨(l.map ty).getD (o - T0.n) .void, false, false⟩ : Is_)).text = false ∧ (if o < T0.n then T0 o else (⟨(l.map ty).getD (o - T0.n) .void, false, false⟩ : Is_)).node = false
  rw [ite_eq_right h]; exact ⟨rfl, rfl⟩
theorem entry_old {o : Nat} (h : o < st.objs.length) : (entrySt st vs).objs[o]? = st.objs[o]? := List.getElem?_append_left h
theorem entry_new {j : Nat} (h : vs[j]? = some v) : (entrySt st vs).objs[st.objs.length + j]? = some { val := v } := by
  show (st.objs ++ vs.map fun v => ({ val := v } : Obj))[st.objs.length + j]? = _
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; simp [h]
theorem entry_obj {o : Nat} (h : (entrySt st vs).objs[o]? = some b) : o < st.objs.length ∧ st.objs[o]? = some b ∨ ∃ j v, o = st.objs.length + j ∧ vs[j]? = some v ∧ b = { val := v } := by
  by_cases lt : o < st.objs.length
  · exact .inl ⟨lt, entry_old lt ▸ h⟩
  · have hl := (List.getElem?_eq_some_iff.mp h).1
    simp only [entrySt, List.length_append, List.length_map] at hl
    have hj : o - st.objs.length < vs.length := by omega
    have := entry_new (st := st) (List.getElem?_eq_getElem hj)
    rw [show st.objs.length + (o - st.objs.length) = o by omega, h] at this
    cases this
    exact .inr ⟨_, _, by omega, List.getElem?_eq_getElem hj, rfl⟩
theorem entry_there_aux : ∀ (vs : List Val) {st : St}, There st r → There { st with objs := st.objs ++ vs.map fun v => { val := v } } r
  | [], st, h => by simpa using h
  | v :: vs, st, h => by
    have := entry_there_aux vs (new_there (v := v) h)
    simpa [newSt, List.append_assoc] using this
/-- **What was there is there.** -/
theorem entry_there (h : There st r) : There (entrySt st vs) r := by
  intro k hk
  have same : ∀ {k}, Reach (entrySt st vs) r k → Reach { st with objs := st.objs ++ vs.map fun v => ({ val := v } : Obj) } r k := by
    intro k hk
    induction hk with
    | here => exact .here
    | on _ h1 h2 h3 ih => exact .on ih h1 h2 h3
  exact entry_there_aux vs h k (same hk)
theorem entry_arena {o : Nat} {b : Obj} (h : (entrySt st vs).objs[o]? = some b) (ha : b.arena.isSome = true) : st.objs[o]? = some b := by
  rcases entry_obj h with ⟨_, h⟩ | ⟨_, _, _, _, rfl⟩
  · exact h
  · cases ha
theorem entry_ofNode : OfNode (entrySt st vs) r ↔ OfNode st r :=
  ⟨fun ⟨b, h, ha⟩ => ⟨b, entry_arena h ha, ha⟩, fun ⟨b, h, ha⟩ => ⟨b, (entry_old (List.getElem?_eq_some_iff.mp h).1).trans h, ha⟩⟩
theorem entry_mem {S : World} (hm : Mem S T0 st) (hv : Gives S T0 l ty vs) : Mem S (entryT T0 l ty) (entrySt st vs) := by
  have size := hm.size
  have new : ∀ {j v}, vs[j]? = some v → ∃ x, l[j]? = some x ∧ Fits S false T0 v (ty x) := fun {j v} h => by
    have lt := (List.getElem?_eq_some_iff.mp h).1
    have h1 := List.getElem?_eq_getElem (hv.size ▸ lt)
    exact ⟨_, h1, (hv.fits _ _ _ h1 h).1⟩
  refine ⟨by simp [entrySt, entryT, hv.size, size], Nat.lt_of_lt_of_le hm.first entryT_le.1, by rw [entryT_le.2 0 hm.first]; exact hm.plain, fun o b hb => ?_, fun o b hb => ?_, fun o b hb ht => ?_, fun nb o _ => ?_⟩
  rotate_right
  · by_cases ho : o < T0.n
    · rw [entryT_le.2 o ho]; exact hm.bare nb o ho
    · exact (entryT_high ho).2
  all_goals rcases entry_obj hb with ⟨ho, hb⟩ | ⟨j, v, rfl, hj, rfl⟩
  · rw [entryT_le.2 o (size ▸ ho)]; exact fits_le entryT_le (hm.fits o b hb)
  · obtain ⟨x, hx, hf⟩ := new hj
    rw [size, entryT_new hx]; exact fits_relax (fits_le entryT_le hf)
  · rw [entryT_le.2 o (size ▸ ho)]; exact hm.node o b hb
  · obtain ⟨x, hx, hf⟩ := new hj
    rw [size, entryT_new hx]; simp
  · rw [entryT_le.2 o (size ▸ ho)] at ht ⊢; exact hm.text o b hb ht
  · obtain ⟨x, hx, hf⟩ := new hj
    rw [size, entryT_new hx] at ht; cases ht
theorem entry_typed {S : World} (size : st.objs.length = T0.n) (h : Typed S T0 st) (hv : Gives S T0 l ty vs) : Typed S (entryT T0 l ty) (entrySt st vs) := by
  have new : ∀ {j v}, vs[j]? = some v → ∃ x, l[j]? = some x ∧ Fits S false T0 v (ty x) := fun {j v} h => by
    have lt := (List.getElem?_eq_some_iff.mp h).1
    have h1 := List.getElem?_eq_getElem (hv.size ▸ lt)
    exact ⟨_, h1, (hv.fits _ _ _ h1 h).1⟩
  refine ⟨fun o b hb => ?_, fun o b hb => ?_, fun o b hb ht => ?_⟩ <;>
    rcases entry_obj hb with ⟨ho, hb⟩ | ⟨j, v, rfl, hj, rfl⟩
  · rw [entryT_le.2 o (size ▸ ho)]; exact (h.fits o b hb).imp id (fits_le entryT_le)
  · obtain ⟨x, hx, hf⟩ := new hj
    rw [size, entryT_new hx]; exact .inr (fits_le entryT_le hf)
  · rw [entryT_le.2 o (size ▸ ho)]; exact h.node o b hb
  · obtain ⟨x, hx, hf⟩ := new hj
    rw [size, entryT_new hx]; simp
  · rw [entryT_le.2 o (size ▸ ho)] at ht ⊢; exact h.text o b hb ht
  · obtain ⟨x, hx, hf⟩ := new hj
    rw [size, entryT_new hx] at ht; cases ht
theorem entry_arenas {S : World} (size : st.objs.length = T0.n) (h : ArenasOk S T0 st) : ArenasOk S (entryT T0 l ty) (entrySt st vs) :=
  h.frame entryT_le (fun o b a hb ha => .inr ⟨o, b, entry_arena hb (by rw [ha]; rfl), ha⟩) rfl
/-- The names of the parameters. -/
theorem entry_names (hl : l.Nodup) (hv : vs.length = l.length) {st : St} :
    params l vs { st with asked := none } [] = (entrySt st vs, (params l vs { st with asked := none } []).2) ∧
      (∀ (j x : Nat), l[j]? = some x → (params l vs { st with asked := none } []).2.lookup x = some (st.objs.length + j)) ∧
      ∀ x o, (params l vs { st with asked := none } []).2.lookup x = some o → ∃ j : Nat, l[j]? = some x ∧ o = st.objs.length + j := by
  obtain ⟨h1, h2⟩ := params_look l vs { st with asked := none } [] hl hv
  refine ⟨Prod.ext (params_objs l vs _ [] hv) rfl, h1, fun x o h => ?_⟩
  by_cases hx : x ∈ l
  · obtain ⟨j, hj⟩ := List.getElem?_of_mem hx
    have := h1 j x hj; rw [h] at this; cases this; exact ⟨j, hj, rfl⟩
  · rw [h2 x hx] at h; cases h
end Ku.G
