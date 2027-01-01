import Ku.EventInLocCore
import Ku.EventPastUse
namespace Ku.Cover
open Ku.Base Ku.Judge
set_option autoImplicit true

/-- The caller-origin witness for a path is from the fixed entry map,
rather than From's arbitrary firm fallback. Extending a selector
does not change its object. -/
def DirectOutWay (g : Call) (ρ : Env) (x d : Nat) (a : Loan) (r : Ref) : Prop :=
  a.loc = .out x d ∧
  ∃ k t tail, g.outs x d k ∧ k.o = r.o ∧ r.way = k.way ++ tail ∧
    (k.s.isSome = true → tail = [] → r.s.isSome = true) ∧
    Sees g.S.D (g.T r.o).ty k t ∧ Along g.S.D r.s.isSome t a.way tail

theorem direct_out_nonnode {c : Cx} {g : Call} {ρ : Env} {st : St}
    {x d : Nat} {a : Loan} {r : Ref} (h : DirectOutWay g ρ x d a r)
    (entry : EntryPast c g) (typed : Typed g.S g.T st)
    (past : Loc.out x d ∈ c.said.past) : ¬ OfNode st r := by
  obtain ⟨_,k,_,_,hk,eq,_,_,_,_⟩ := h
  have hn : (g.T k.o).node = false := entry x d k past hk
  rintro ⟨b,hb,ha⟩
  have hnode := (typed.node _ _ hb).mpr ha
  rw [eq] at hn
  rw [hn] at hnode
  contradiction

/-- At an actual later use, for direct entry paths, the past evidence
suffices to exclude an incoming node. No condition on stored values
is asserted. The renewal exception remains a separate branch. -/
theorem direct_out_recorded {c : Cx} {f : Fact} {g : Call} {ρ : Env} {st : St}
    {x d : Nat} {a : Loan} {r : Ref}
    (h : DirectOutWay g ρ x d a r)
    (entry : EntryPast c g) (typed : Typed g.S g.T st)
    (used : PastRecorded c f a.loc) (old : f.old = true)
    (notExempt : ¬ PastExempt f x d) : ¬ OfNode st r := by
  have past := (used old x d h.1).resolve_left notExempt
  rw [h.1] at past
  exact direct_out_nonnode h entry typed past

/-- The exact deferred There condition already present in Cov.outs.
It is discharged by the actual use of the direct next out, or by
source renewal. The strong old Typ.outs assertion is not needed.
The caller of this lemma must prove that the chosen loan has a
direct entry origin; the deep firm and post-entry write cases are
not silently classified as direct. -/
theorem out_read_direct_live {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact}
    {y e x d : Nat} {a : Loan} {r : Ref}
    (ht : TypCore c g ρ st) (direct : DirectOutWay g ρ x d a r)
    (used : PastRecorded c f a.loc) (notExempt : ¬ PastExempt f x d)
    (known : Loc.out y e ∉ f.stale)
    (notBad : ∀ u w, (Loc.out y e, u) ∈ f.outs → u.has ≠ .bad w)
    (hot : g.hot a.loc ∨ Firm g r)
    (covThere : Loc.out y e ∉ f.stale →
        (f.old = true → OfNode st r → Loc.out y e ∈ f.renew) →
        (∀ u w, (Loc.out y e, u) ∈ f.outs → u.has ≠ .bad w) →
        g.hot a.loc ∨ Firm g r → There st r) : There st r := by
  apply covThere known ?_ notBad hot
  intro old node
  exact (direct_out_recorded direct ht.entry ht.typed used old notExempt node).elim

/-- Renewal of the source is the other direct way of meeting
the existing Cov implication; it is not a ban on values written. -/
theorem out_read_renew_live {g : Call} {st : St} {f : Fact} {y e : Nat} {a : Loan} {r : Ref}
    (renew : Loc.out y e ∈ f.renew) (known : Loc.out y e ∉ f.stale)
    (notBad : ∀ u w, (Loc.out y e, u) ∈ f.outs → u.has ≠ .bad w)
    (hot : g.hot a.loc ∨ Firm g r)
    (covThere : Loc.out y e ∉ f.stale →
        (f.old = true → OfNode st r → Loc.out y e ∈ f.renew) →
        (∀ u w, (Loc.out y e, u) ∈ f.outs → u.has ≠ .bad w) →
        g.hot a.loc ∨ Firm g r → There st r) : There st r :=
  covThere known (fun _ _ => renew) notBad hot

#print axioms direct_out_nonnode
#print axioms direct_out_recorded
#print axioms out_read_direct_live
#print axioms out_read_renew_live
end Ku.Cover
