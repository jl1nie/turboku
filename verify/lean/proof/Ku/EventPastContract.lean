import Ku.Logic

namespace Ku.Cover
open Ku.Base Ku.Judge

/-- A proposed invariant over *every* From witness would rule out
arbitrary unrelated nodes whenever a deep firm out is in past.
From's firm branch does not describe a particular actual reference.
This is why the caller contract must distinguish actual reachability
or refine the firm branch; the theorem assumes neither is already done. -/
theorem past_all_from_firm_conflict {c : Cx} {g : Call} {ρ : Env} {x d o : Nat}
    (recorded : Loc.out x d ∈ c.said.past)
    (firm : g.firm x) (depth : 2 ≤ d)
    (node : (g.T o).node = true)
    (contract : ∀ y e r, Loc.out y e ∈ c.said.past →
      From g ρ (.out y e) r → (g.T r.o).node = false) : False := by
  let q : Ref := ⟨o, [], false, none, 0, false⟩
  have qplain : Plain g.S.D (g.T o).ty q := by
    intro e he
    rcases he with h | h
    · subst e; simp [q, marksOf]
    · simp [q] at h
  have qfirm : Firm g q := ⟨Or.inr (Or.inr node), qplain⟩
  have qfrom : From g ρ (.out x d) q := Or.inr ⟨firm, depth, qfirm⟩
  have no := contract x d q recorded qfrom
  simp [q, node] at no

#print axioms past_all_from_firm_conflict
end Ku.Cover
