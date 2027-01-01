import Ku.EventSwapGather
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def swapWasLoans (c : Cx) (t : Ty) (ls : List Loan) : List Loan :=
  if shares c.D t then un ls [loan .node true] else ls

def swapWasRaw (c : Cx) (r : Found) (b : Gathered) (young : List (Nat × Bool)) : Judge.Got :=
  {v := {has := .full, loans := swapWasLoans c r.ty b.1, codes := b.2}, young}

/-- G, closure/table contract restricted to the actual gathered metadata:
the code identifiers and captured objects from the selected old value
are among what inLoc says. No post-write state is assumed. -/
def SwapOldCodes (g : Call) (ρ : Env) (st : St) (v : Val) (b : Gathered) : Prop :=
  ∀ k ∈ codesOf v, k.1 ∈ b.2 ∧ ∀ p ∈ k.2, ∃ l ∈ b.1, Is g ρ st l.loc p.2

theorem swapWasLoans_mem {c : Cx} {t : Ty} {ls : List Loan} {l : Loan}
    (h : l ∈ ls) : l ∈ swapWasLoans c t ls := by
  unfold swapWasLoans
  split
  · exact mem_un.mpr (.inl h)
  · exact h

theorem swapWas_raw_said {c : Cx} {g : Call} {ρ : Env} {st : St}
    {v : Val} {r : Found} {b : Gathered} {young : List (Nat × Bool)}
    (hD : g.S.D = c.D) (hn : v ≠ .none)
    (h : RefCovered g ρ st v b.1) (codes : SwapOldCodes g ρ st v b) :
    Said g ρ st v r.ty (swapWasRaw c r b young).v := by
  refine ⟨⟨?_,fun _ => hn,?_,?_,?_⟩,?_⟩
  · intro h; cases h
  · intro _ k hk
    obtain ⟨l,hl,ht,_⟩ := h k hk
    exact ⟨l,swapWasLoans_mem hl,ht⟩
  · intro k hk
    obtain ⟨hc,hs⟩ := codes k hk
    refine ⟨hc,fun _ p hp => ?_⟩
    obtain ⟨l,hl,hi⟩ := hs p hp
    exact ⟨l,swapWasLoans_mem hl,hi⟩
  · intro _ k hk
    obtain ⟨l,hl,ht,hlive⟩ := h k hk
    exact ⟨l,swapWasLoans_mem hl,ht,hlive⟩
  · intro hs _ _
    refine ⟨loan .node true,?_,rfl⟩
    unfold swapWasRaw swapWasLoans
    simp only [← hD,hs,ite_true]
    exact mem_un.mpr (.inr (by simp))

/-- The non-whole swap branch computes metadata without altering the
fact. Its only remaining G-specific premise here is old closure codes. -/
def swapWasOtherJ (r : Found) : J Judge.Got := do
  let b ← gatherJ r.at_ ([],[])
  let c ← read
  let young ← ages r.via
  fit r.ty (swapWasRaw c r b young)

end Ku.Event.Revised
