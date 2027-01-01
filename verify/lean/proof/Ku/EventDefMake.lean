import Ku.EventDefPartsDead
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem same_built {g : Call} {ρ : Env} {st : St} {v : Val} {t : Ty} {G : Judge.Got} {all : List Nat}
    (carry : Carried g ρ st (linked [v] [t] [G])) :
    Fits g.S false g.T v t ∧ Said g ρ st v t (mergedGot [G] all).v ∧ (mergedGot [G] all).v.has = .full := by
  exact carry v t G.v (by simp [linked])

/-- For clipped arrays, the model's shape may be shorter than its type.
The executable clipped check is the bounded-model side condition for Fits. -/
def EmptyRoomRule (S : World) (u : Ty) (slot : Shp) (vs : List Val) : Prop :=
  (vs = [] → S.D.numbers Defs.deep u = true ∧ slot = Mean.shape S.D u ∧
    clipped S.D Defs.deep u = false) ∧
  (vs ≠ [] → S.D.numbers Defs.deep u = false)

theorem empty_list_strict {g : Call} {u : Ty} {slot : Shp} {vs : List Val} {n : Nat}
    (h : EmptyRoomRule g.S u slot vs) :
    Fits g.S false g.T (.list (List.replicate n (if vs.isEmpty then slot.junk else .none)) 0) (.list n u) := by
  refine .list (by simp) (by simp) ?_
  intro i v hv hi
  have hm := List.mem_of_getElem? hi
  have eq := (List.mem_replicate.mp hm).2
  by_cases he : vs = []
  · subst vs
    simp at eq
    subst v
    obtain ⟨hn, hz, hc⟩ := h.1 rfl
    rw [hz]
    exact numerical_shape_fits Defs.deep _ hn hc
  · have hf : vs.isEmpty = false := by cases vs <;> simp_all
    simp [hf] at eq
    subst v
    rw [h.2 he] at hv
    simp at hv

theorem shp_junk_tup_or_num (z : Shp) : z = .num ∨ ∃ l, z.junk = .tup l := by
  cases z with
  | num => exact .inl rfl
  | nil => exact .inr ⟨[], rfl⟩
  | cons a r => simp only [Shp.junk]; split <;> exact .inr ⟨_,rfl⟩

theorem shp_junk_refs_codes (z : Shp) : refs z.junk = [] ∧ codesOf z.junk = [] := by
  induction z with
  | num => exact ⟨rfl,rfl⟩
  | nil => exact ⟨rfl,rfl⟩
  | cons a r ha hr =>
    simp only [Shp.junk]
    split
    · rename_i l h
      rw [h] at hr
      simpa [refs,refsL,codesOf,codesL,ha.1,ha.2] using hr
    · simp [refs,refsL,codesOf,codesL,ha.1,ha.2]

theorem refsL_replicate_empty {v : Val} (h : refs v = []) (n : Nat) : refsL (List.replicate n v) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,refsL,h,ih]

theorem codesL_replicate_empty {v : Val} (h : codesOf v = []) (n : Nat) : codesL (List.replicate n v) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,codesL,h,ih]

theorem empty_built {g : Call} {ρ : Env} {st : St} {u : Ty} {vs : List Val}
    {ts : List Ty} {gs : List Judge.Got} {n : Nat} {slot : Shp} {all : List Nat}
    (lenT : vs.length = ts.length) (lenG : vs.length = gs.length)
    (carry : Carried g ρ st (linked vs ts gs)) (h : EmptyRoomRule g.S u slot vs) :
    let v := Val.list (List.replicate n (if vs.isEmpty then slot.junk else .none)) 0
    built st ρ (.empty n slot) vs = .ok v ∧ Fits g.S false g.T v (.list n u) ∧
      Said g ρ st v (.list n u) (mergedGot gs all).v ∧ (mergedGot gs all).v.has = .full := by
  dsimp only
  have full := carried_merged_full lenT lenG carry (all := all)
  refine ⟨rfl,empty_list_strict h,⟨⟨?_,?_,?_,?_,?_⟩,?_⟩,full⟩
  · rw [full]; intro e; cases e
  · simp
  all_goals cases vs <;> simp [refs,codesOf,refsL_replicate_empty (shp_junk_refs_codes slot).1 n,refsL_replicate_empty (v := .none) rfl n,codesL_replicate_empty (shp_junk_refs_codes slot).2 n,codesL_replicate_empty (v := .none) rfl n]

/-- `wrap` selects the empty variant for integer zero, otherwise the
single-value variant. Both concrete machine results are covered. -/
theorem wrap_built {g : Call} {ρ : Env} {st : St} {v : Val} {u : Ty} {G : Judge.Got}
    {i tag : Nat} {args : List Ty} {all : List Nat}
    (active : (g.S.D.variants i args)[tag]? = some [u])
    (other : (g.S.D.variants i args)[1-tag]? = some [])
    (carry : Carried g ρ st (linked [v] [u] [G])) :
    Safe (built st ρ (.wrap tag) [v]) fun out =>
      Fits g.S false g.T out (.enum i args) ∧
      Said g ρ st out (.enum i args) (mergedGot [G] all).v ∧ (mergedGot [G] all).v.has = .full := by
  have yes : Fits g.S false g.T (.alt tag [v]) (.enum i args) ∧
      Said g ρ st (.alt tag [v]) (.enum i args) (mergedGot [G] all).v ∧ (mergedGot [G] all).v.has = .full :=
    alt_built active rfl rfl carry
  have full := yes.2.2
  have no : Fits g.S false g.T (.alt (1-tag) []) (.enum i args) ∧
      Said g ρ st (.alt (1-tag) []) (.enum i args) (mergedGot [G] all).v ∧ (mergedGot [G] all).v.has = .full := by
    refine ⟨.alt other rfl (by simp),⟨⟨?_,by simp,by simp [refs,refsL],by simp [codesOf,codesL],by simp [refs,refsL]⟩,by simp [refs,refsL]⟩,full⟩
    rw [full]; intro h; cases h
  cases v with
  | int n =>
    by_cases hn : n = 0
    · subst n; exact no
    · cases n with
      | ofNat m => cases m with | zero => exact (hn rfl).elim | succ m => exact yes
      | negSucc m => exact yes
  | _ => exact yes

#print axioms wrap_built

/-- C's current shape check explicitly rules out bare, so there is no
accepted typed bare Make case in F. -/
theorem bare_shape_false (S : World) (k : Nat) (t : Ty) (tag : Nat) (ps : List Part) :
    Shape.make S k t (.bare tag) ps = false := rfl

#print axioms same_built
#print axioms shp_junk_refs_codes
#print axioms empty_list_strict
#print axioms refsL_replicate_empty
#print axioms codesL_replicate_empty
#print axioms empty_built
#print axioms bare_shape_false
end Ku.Event.Revised
