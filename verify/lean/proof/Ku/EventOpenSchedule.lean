import Ku.EventOpenReadOk
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- The W-level update of gets for an empty scalar destination. -/
def numGetState (c : Cx) (x : Nat) (w : W) : W :=
  {w with f := plainNumGet c x w.f}

theorem variant_num_step_commute (c : Cx) (r : Root) (tag field x : Nat) (w : W) :
    variantReadState c r tag field (numGetState c x w) =
    numGetState c x (variantReadState c r tag field w) := by
  unfold variantReadState numGetState
  simp only [plain_get_read_commute]

/-- All delayed reads, with no destination installation yet. -/
def variantReads (c : Cx) (r : Root) (tag : Nat) (l : List (Nat × Nat)) (w : W) : W :=
  l.foldl (fun s p => variantReadState c r tag p.2 s) w

/-- All installations, in original name order. -/
def variantGets (c : Cx) (l : List (Nat × Nat)) (w : W) : W :=
  l.foldl (fun s p => numGetState c p.1 s) w

/-- The order used by the machine: read then install each name. -/
def variantSerial (c : Cx) (r : Root) (tag : Nat) (l : List (Nat × Nat)) (w : W) : W :=
  l.foldl (fun s p => numGetState c p.1 (variantReadState c r tag p.2 s)) w

theorem variant_reads_get_commute (c : Cx) (r : Root) (tag x : Nat)
    (l : List (Nat × Nat)) (w : W) :
    variantReads c r tag l (numGetState c x w) =
      numGetState c x (variantReads c r tag l w) := by
  induction l generalizing w with
  | nil => rfl
  | cons a l ih =>
    simp only [variantReads,List.foldl_cons]
    rw [variant_num_step_commute]
    exact ih _

/-- The transformations derived from the actual judge have the same
final W for arbitrary-length lists in serial or delayed order. This
algebra does not assert that the actual reads/gets are valid; those
premises are given by variant_read_state and gets_empty_num_state. -/
theorem variant_serial_delayed (c : Cx) (r : Root) (tag : Nat)
    (l : List (Nat × Nat)) (w : W) :
    variantSerial c r tag l w = variantGets c l (variantReads c r tag l w) := by
  induction l generalizing w with
  | nil => rfl
  | cons a l ih =>
    simp only [variantSerial,variantGets,variantReads,List.foldl_cons]
    rw [show List.foldl (fun s p => numGetState c p.1 (variantReadState c r tag p.2 s))
        (numGetState c a.1 (variantReadState c r tag a.2 w)) l =
        variantGets c l (variantReads c r tag l (numGetState c a.1 (variantReadState c r tag a.2 w))) from ih _]
    rw [variant_reads_get_commute]
    rfl

#print axioms variant_num_step_commute
#print axioms variant_reads_get_commute
#print axioms variant_serial_delayed
end Ku.Event.Revised
