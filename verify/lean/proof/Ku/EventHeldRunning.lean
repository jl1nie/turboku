import Ku.EventReached
namespace Ku.Cover
open Ku.Base Ku.Judge
set_option autoImplicit true
set_option maxHeartbeats 1000000

/-- Candidate running-closure cut. The loan leading to the closure is
still checked; only the outgoing loans of that slot are omitted. -/
def runningCut (w : W) (isClo : Nat → Bool) (running : Option Nat) (a : Loan) : Bool :=
  match a.loc with
  | .var x => isClo x && running.any (w.f.vs.getD x {}).codes.contains
  | _ => false

def heldNextRunning (w : W) (isClo : Nat → Bool) (running : Option Nat)
    (globs : Array VF) (nodes : VF) (a : Loan) : List Loan :=
  if runningCut w isClo running a then [] else heldNext w globs nodes a

def reachedStepRunning (w : W) (isClo : Nat → Bool) (running : Option Nat)
    (globs : Array VF) (nodes : VF) (l : List Loan) : List Loan :=
  l.foldl (fun r a => un r (heldNextRunning w isClo running globs nodes a)) l

def reachedRunning (w : W) (isClo : Nat → Bool) (running : Option Nat)
    (globs : Array VF) (nodes : VF) : Nat → List Loan → List Loan
  | 0, l => l
  | n+1, l =>
    let m := reachedStepRunning w isClo running globs nodes l
    if m.all l.contains then l else reachedRunning w isClo running globs nodes n m

theorem heldNextRunning_subset {w : W} {isClo : Nat → Bool} {running : Option Nat}
    {globs : Array VF} {nodes : VF} {a b : Loan}
    (h : b ∈ heldNextRunning w isClo running globs nodes a) :
    b ∈ heldNext w globs nodes a := by
  unfold heldNextRunning at h
  split at h
  · simp at h
  · exact h

theorem heldNextRunning_none (w : W) (isClo : Nat → Bool) (globs : Array VF) (nodes : VF)
    (a : Loan) : heldNextRunning w isClo none globs nodes a = heldNext w globs nodes a := by
  cases h : a.loc <;> simp [heldNextRunning,runningCut,h]

theorem reachedStepRunning_mem {w : W} {isClo : Nat → Bool} {running : Option Nat}
    {globs : Array VF} {nodes : VF} {l : List Loan} {x : Loan} :
    x ∈ reachedStepRunning w isClo running globs nodes l ↔
      x ∈ l ∨ ∃ a ∈ l, x ∈ heldNextRunning w isClo running globs nodes a :=
  fold_un_next_mem _ _ _

theorem reachedRunning_keeps {w : W} {isClo : Nat → Bool} {running : Option Nat}
    {globs : Array VF} {nodes : VF} {x : Loan} :
    ∀ {n : Nat} {l : List Loan}, x ∈ l → x ∈ reachedRunning w isClo running globs nodes n l
  | 0, _, hx => hx
  | n+1, l, hx => by
    change x ∈ (if (reachedStepRunning w isClo running globs nodes l).all l.contains then l else reachedRunning w isClo running globs nodes n (reachedStepRunning w isClo running globs nodes l))
    split
    · exact hx
    · exact reachedRunning_keeps (n := n) (reachedStepRunning_mem.mpr (.inl hx))

inductive HeldReachRunning (w : W) (isClo : Nat → Bool) (running : Option Nat)
    (globs : Array VF) (nodes : VF) (roots : List Loan) : Loan → Prop
  | root : a ∈ roots → HeldReachRunning w isClo running globs nodes roots a
  | step : HeldReachRunning w isClo running globs nodes roots a →
      b ∈ heldNextRunning w isClo running globs nodes a →
      HeldReachRunning w isClo running globs nodes roots b

theorem heldReachRunning_subset {w : W} {isClo : Nat → Bool} {running : Option Nat}
    {globs : Array VF} {nodes : VF} {roots : List Loan} {a : Loan}
    (h : HeldReachRunning w isClo running globs nodes roots a) :
    HeldReach w globs nodes roots a := by
  induction h with
  | root h => exact .root h
  | step _ hb ih => exact .step ih (heldNextRunning_subset hb)

theorem reachedRunning_covers {w : W} {isClo : Nat → Bool} {running : Option Nat}
    {globs : Array VF} {nodes : VF} {roots : List Loan} {n : Nat}
    (closed : (reachedStepRunning w isClo running globs nodes
      (reachedRunning w isClo running globs nodes n roots)).all
      (reachedRunning w isClo running globs nodes n roots).contains = true)
    {a : Loan} (h : HeldReachRunning w isClo running globs nodes roots a) :
    a ∈ reachedRunning w isClo running globs nodes n roots := by
  induction h with
  | root h => exact reachedRunning_keeps h
  | step _ hb ih => exact sub_mem closed _ (reachedStepRunning_mem.mpr (.inr ⟨_,ih,hb⟩))

/-- With no running code, the candidate does not change any graph edge. -/
theorem reachedRunning_none (w : W) (isClo : Nat → Bool) (globs : Array VF) (nodes : VF)
    (n : Nat) (l : List Loan) : reachedRunning w isClo none globs nodes n l = reached w globs nodes n l := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    have hs : reachedStepRunning w isClo none globs nodes l = reachedStep w globs nodes l := by
      unfold reachedStepRunning reachedStep
      simp only [heldNextRunning_none,heldNext]
      rfl
    simp only [reachedRunning,reached,hs,ih]

/-- Every cut slot has the relevant static closure type and code membership.
This says nothing yet about which concrete closure value is running: G
must establish that correspondence before using the cut for memory safety. -/
theorem runningCut_slot {w : W} {isClo : Nat → Bool} {j : Nat} {a : Loan}
    (h : runningCut w isClo (some j) a = true) :
    ∃ x, a.loc = .var x ∧ isClo x = true ∧ j ∈ (w.f.vs.getD x {}).codes := by
  cases e : a.loc <;> simp [runningCut,e] at h
  rename_i x
  exact ⟨x,rfl,h.1,by simpa using h.2⟩

#print axioms heldNextRunning_subset
#print axioms heldNextRunning_none
#print axioms reachedStepRunning_mem
#print axioms reachedRunning_keeps
#print axioms heldReachRunning_subset
#print axioms reachedRunning_covers
#print axioms reachedRunning_none
#print axioms runningCut_slot
end Ku.Cover
