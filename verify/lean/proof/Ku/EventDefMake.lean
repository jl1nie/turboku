import Ku.EventDefPartsDead
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem same_built {g : Call} {ρ : Env} {st : St} {v : Val} {t : Ty} {G : Judge.Got} {all : List Nat}
    (carry : Carried g ρ st (linked [v] [t] [G])) :
    Fits g.S false g.T v t ∧ Said g ρ st v t (mergedGot [G] all).v ∧ (mergedGot [G] all).v.has = .full := by
  exact carry v t G.v (by simp [linked])

/-- A list's unused slots may be none only when the element type does not
require all numerical storage. This is an I check of the actual Make shape;
Shape.make alone does not currently say the second condition. -/
def EmptyRoomRule (S : World) (u : Ty) (vs : List Val) : Prop :=
  (vs = [] → isNum u = true) ∧ (vs ≠ [] → S.D.numbers Defs.deep u = false)

theorem empty_list_strict {g : Call} {u : Ty} {vs : List Val} {n : Nat}
    (h : EmptyRoomRule g.S u vs) :
    Fits g.S false g.T (.list (List.replicate n (if vs.isEmpty then .junk else .none)) 0) (.list n u) := by
  refine .list (by simp) (by simp) ?_
  intro i v hv hi
  have hm := List.mem_of_getElem? hi
  have eq := (List.mem_replicate.mp hm).2
  by_cases he : vs = []
  · subst vs
    simp at eq
    subst v
    exact .junk (num_or (h.1 rfl))
  · have hf : vs.isEmpty = false := by cases vs <;> simp_all
    simp [hf] at eq
    subst v
    rw [h.2 he] at hv
    simp at hv

theorem refsL_replicate_empty {v : Val} (h : refs v = []) (n : Nat) : refsL (List.replicate n v) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,refsL,h,ih]

theorem codesL_replicate_empty {v : Val} (h : codesOf v = []) (n : Nat) : codesL (List.replicate n v) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,codesL,h,ih]

theorem empty_built {g : Call} {ρ : Env} {st : St} {u : Ty} {vs : List Val}
    {ts : List Ty} {gs : List Judge.Got} {n : Nat} {all : List Nat}
    (lenT : vs.length = ts.length) (lenG : vs.length = gs.length)
    (carry : Carried g ρ st (linked vs ts gs)) (h : EmptyRoomRule g.S u vs) :
    let v := Val.list (List.replicate n (if vs.isEmpty then .junk else .none)) 0
    built st ρ (.empty n) vs = .ok v ∧ Fits g.S false g.T v (.list n u) ∧
      Said g ρ st v (.list n u) (mergedGot gs all).v ∧ (mergedGot gs all).v.has = .full := by
  dsimp only
  have full := carried_merged_full lenT lenG carry (all := all)
  refine ⟨rfl,empty_list_strict h,⟨⟨?_,?_,?_,?_,?_⟩,?_⟩,full⟩
  · rw [full]; intro e; cases e
  · simp
  all_goals cases vs <;> simp [refs,codesOf,refsL_replicate_empty (v := .junk) rfl n,refsL_replicate_empty (v := .none) rfl n,codesL_replicate_empty (v := .junk) rfl n,codesL_replicate_empty (v := .none) rfl n]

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
#print axioms empty_list_strict
#print axioms refsL_replicate_empty
#print axioms codesL_replicate_empty
#print axioms empty_built
#print axioms bare_shape_false
end Ku.Event.Revised
