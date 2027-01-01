import Ku.EventWriteCarry
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- A weak store only expands the knowledge of existing values. If the
machine has already written the value (e.g. captured variable put),
no second machine write is required. H/I supply mark/number facts. -/
theorem weak_store_cov {c : Cx} {g : Call} {ρ : Env} {st : St} {L : List Loan}
    {A : VF} {f f' : Fact} (h : Cov g ρ st f)
    (sto : Sto c L A false f f') (aside : Aside g ρ st f') : Cov g ρ st f' := by
  have no : ∀ l, ¬ Whole c false L l := fun _ h => by cases h.1
  have out : ∀ l u, (l,u) ∈ f.outs → ∃ u', (l,u') ∈ f'.outs ∧
      (∀ a ∈ u.loans, a ∈ u'.loans) ∧ ((∀ w, u'.has ≠ .bad w) → ∀ w, u.has ≠ .bad w) := fun l u hu =>
    (sto.outs l u hu).resolve_left (no l)
  have stale : ∀ l ∈ f.stale, l ∈ f'.stale := fun l hl => (sto.stale l hl).resolve_left (no l)
  have renew : ∀ l ∈ f'.renew, l ∈ f.renew := fun l hl => (sto.renew l hl).resolve_left (no l)
  have fresh : ∀ n ∈ f'.fresh, n ∈ f.fresh := fun n hn => (sto.fresh n hn).resolve_left (no (.glob n))
  refine ⟨?_,?_,?_,?_,aside.1.marks,aside.1.made,aside.1.classes,?_,?_,aside.2,aside.1.last,?_
    ⟩
  · intro x o ho
    rw [sto.size]
    exact h.size x o ho
  · intro x hx
    exact h.there x ((sto.vs x).1.symm.trans hx)
  · intro x o b ho hb hl
    have hv := sto.vs x
    exact val_has (by rw [hv.1]; exact has_self) hv.2.1 hv.2.2.1 (h.vars x o b ho hb hl)
  · intro x d v hot lies r hr
    obtain ⟨a,ha,ht,hgood⟩ := h.outs x d v hot lies r hr
    refine ⟨a,?_,ht,?_⟩
    · rcases ha with e | ⟨u,hu,hl⟩
      · exact .inl e
      · obtain ⟨u',hu',hlo,_⟩ := out _ _ hu
        exact .inr ⟨u',hu',hlo _ hl⟩
    · intro ns old good hot'
      apply hgood (fun hs => ns (stale _ hs)) ?_ ?_ hot'
      · intro ho hn
        exact renew _ (old (sto.old.trans ho) hn)
      · intro u w hu hb
        obtain ⟨u',hu',_,hgood'⟩ := out _ _ hu
        exact hgood' (fun w => good _ w hu') w hb
  · intro x l hx; exact h.flags x l (sto.flags ▸ hx)
  · intro l v n e hl hot ns r hr premise
    apply h.stale l v n e hl hot (fun hs => ns (stale _ hs)) r hr
    intro ho hn
    rcases premise (sto.old.trans ho) hn with h1 | h2
    · exact .inl ⟨h1.1,fresh _ h1.2⟩
    · exact .inr (renew _ h2)
  · exact sto.asked.symm ▸ h.asked

#print axioms weak_store_cov
end Ku.Event.Revised
