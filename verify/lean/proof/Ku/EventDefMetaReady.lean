import Ku.EventDefMeta
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1500000

/-- The actual address-as-integer check at the fixed post-parts state.
It is an executable condition, not an assumption over arbitrary states. -/
def metadataRaw (c : Cx) (x : Nat) (ps : List Part) (w : W) : Bool :=
  ((deref (c.f.types.getD x .void)).isSome && ps.any (fun | .num _ => true | _ => false)) ||
    (ps.anyM (defIntCheck x) c w).1

theorem defIntCheck_frame {c : Cx} {x : Nat} {f : Fact} {p : Part} :
    Tri c (fun w => w.f = f) (defIntCheck x p) fun _ w => w.f = f := by
  cases p <;> try exact tri_pure (fun _ h => h)
  unfold defIntCheck ty
  refine by_read ?_
  exact tri_bind (find_f (c := c) (f := f)) fun _ => tri_pure fun _ h => h

theorem defIntList_frame {c : Cx} {x : Nat} {f : Fact} {ps : List Part} :
    Tri c (fun w => w.f = f) (ps.anyM (defIntCheck x)) fun _ w => w.f = f := by
  induction ps with
  | nil => exact tri_pure fun _ h => h
  | cons p ps ih =>
    simp only [List.anyM_cons]
    refine tri_bind defIntCheck_frame fun b => ?_
    cases b
    · exact ih
    · exact tri_pure fun _ h => h

/-- The raw test may inspect places, but leaves the Fact unchanged. -/
theorem defMetadata_exact (c : Cx) (x : Nat) (ps : List Part) (gs : List Judge.Got) (all : List Nat) (w : W) :
    defMetadata x ps gs all c w =
      (if metadataRaw c x ps w then { mergedGot gs all with v := { (mergedGot gs all).v with loans := [loan .raw true] } } else mergedGot gs all,
       (ps.anyM (defIntCheck x) c w).2) := by
  change ((do
    let addr := (deref (← ty x)).isSome && ps.any (fun | .num _ => true | _ => false)
    let int ← ps.anyM (defIntCheck x)
    return if addr || int then { mergedGot gs all with v := { (mergedGot gs all).v with loans := [loan .raw true] } } else mergedGot gs all : J Judge.Got) c w) = _
  unfold metadataRaw ty
  simp only [bind,ReaderT.bind,StateT.bind,read,readThe,MonadReaderOf.read,ReaderT.read,pure,ReaderT.pure,StateT.pure]
  generalize he : (ps.anyM (defIntCheck x) c w) = ans
  cases ans
  rfl

theorem defMetadata_merge_checked {c : Cx} {x : Nat} {ps : List Part} {gs : List Judge.Got} {all : List Nat} {w : W}
    (ready : metadataRaw c x ps w = false) (ok : Ok c (defMetadata x ps gs all c w).2) :
    (defMetadata x ps gs all c w).2.f = w.f ∧ (defMetadata x ps gs all c w).1 = mergedGot gs all := by
  rw [defMetadata_exact] at ok ⊢
  simp only [ready,Bool.false_eq_true,ite_false]
  exact ⟨(defIntList_frame (c := c) (x := x) (f := w.f)).spec w rfl ok,trivial⟩

theorem defPrepare_merge_checked {c : Cx} {x : Nat} {extra : Bool} {ps : List Part} {w : W}
    (ready : metadataRaw c x ps (defPartsJ extra (defPtr c x) ps c w).2 = false)
    (ok : Ok c (defPrepare c x extra ps c w).2) :
    let mid := defPartsJ extra (defPtr c x) ps c w
    (defPrepare c x extra ps c w).2.f = mid.2.f ∧
      (defPrepare c x extra ps c w).1 = mergedGot mid.1 (mid.2.f.marks.map (·.var)) := by
  simp only [defPrepare_run] at ok ⊢
  exact defMetadata_merge_checked ready ok

/-- Lend, text, new and function parts cannot be interpreted as
integer addresses. This discharges metaReady directly for many
reference-valued def events, with no whole-type exclusion. -/
def addressFreePart : Part → Bool
  | .num _ | .take .. => false
  | _ => true

theorem addressFree_intList {c : Cx} {x : Nat} {ps : List Part} {w : W}
    (h : ps.all addressFreePart = true) : (ps.anyM (defIntCheck x) c w) = (false,w) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    obtain ⟨hp,ht⟩ := h
    cases p <;> simp only [addressFreePart,Bool.false_eq_true] at hp
    all_goals simp only [List.anyM_cons,defIntCheck,bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure,ite_false]
    all_goals exact ih ht

theorem metadataRaw_addressFree {c : Cx} {x : Nat} {ps : List Part} {w : W}
    (h : ps.all addressFreePart = true) : metadataRaw c x ps w = false := by
  have hn : (ps.any fun | .num _ => true | _ => false) = false := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.all_cons,Bool.and_eq_true] at h
      obtain ⟨hp,ht⟩ := h
      cases p <;> simp only [addressFreePart,Bool.false_eq_true] at hp
      all_goals simp only [List.any_cons, Bool.false_or,ih ht]
  unfold metadataRaw
  rw [addressFree_intList h,hn]
  simp

#print axioms addressFree_intList
#print axioms metadataRaw_addressFree
#print axioms defIntCheck_frame
#print axioms defIntList_frame
#print axioms defMetadata_exact
#print axioms defMetadata_merge_checked
#print axioms defPrepare_merge_checked
end Ku.Event.Revised
