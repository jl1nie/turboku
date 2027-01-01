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

def swapWasOtherActualJ (r : Found) : J Judge.Got := do
  let mut loans : List Loan := []; let mut codes : List Nat := []
  for a in r.at_ do let (l,k) ← inLoc a.loc; loans := un loans l; codes := un codes k
  if ← ofD (shares · r.ty) then loans := un loans [loan .node true]
  fit r.ty {v := {has := .full,loans,codes}, young := ← ages r.via}

theorem swapWas_other_actual (r : Found) :
    swapWasOtherActualJ r = swapWasOtherJ r := by
  unfold swapWasOtherActualJ swapWasOtherJ gatherJ gatherStep swapWasRaw swapWasLoans
  funext c w
  simp only [bind,ReaderT.bind,StateT.bind,read,readThe,MonadReaderOf.read,ReaderT.read,
    ofD,pure,ReaderT.pure,StateT.pure]
  by_cases h : shares c.D r.ty = true <;> simp only [h,ite_true,ite_false,ReaderT.bind,StateT.bind] <;> rfl

theorem swapWas_other_said {c : Cx} {g : Call} {ρ : Env} {st : St}
    {v : Val} {a : Base.At} {r : Found} {t : Ty} {w : W}
    (at_ : At c g ρ st w.f)
    (found : Found' g ρ st a r t false)
    (hr : st.read a = .ok v) (hn : v ≠ .none)
    (hf : Fits g.S false g.T v t)
    (codes : SwapOldCodes g ρ st v (gatherJ r.at_ ([],[]) c w).1)
    (ok : Ok c (swapWasOtherJ r c w).2) :
    (swapWasOtherJ r c w).2.f = w.f ∧
      Said g ρ st v t (swapWasOtherJ r c w).1.v ∧
      (swapWasOtherJ r c w).1.v.has = .full := by
  let b := gatherJ r.at_ ([],[]) c w
  have he : swapWasOtherJ r c w =
      (fitG c.D r.ty (swapWasRaw c r b.1 ((ages r.via c b.2).1)), b.2) := rfl
  rw [he] at ok ⊢
  obtain ⟨hfact,hrefs⟩ := (tri_swap_gather at_ found hr).spec w rfl ok
  have hraw := swapWas_raw_said (r := r) (young := (ages r.via c b.2).1) at_.typ.D hn hrefs codes
  have ht := found.ty
  rw [ht] at hraw ⊢
  obtain ⟨hs,hfull⟩ := said_fit at_.typ.D hf hraw
  exact ⟨hfact,hs,hfull⟩

#print axioms swapWas_other_actual
#print axioms swapWas_raw_said
#print axioms swapWas_other_said
end Ku.Event.Revised
