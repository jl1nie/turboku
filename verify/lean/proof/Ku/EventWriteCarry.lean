import Ku.EventPutRootSuffix
import Ku.EventDefTake
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- E preserves a value held across a real write, provided the same
Free condition checked by Judge.bringing holds for its loans. -/
theorem said_after_write {c : Cx} {g : Call} {ρ : Env} {st s : St}
    {a : Base.At} {v u : Val} {t tw : Ty} {q : Loan} {A : VF}
    (wr : Wr c g ρ st a v s q tw)
    (fit : Fits g.S false g.T u t) (said : Said g ρ st u t A)
    (free : Free c q (turns g.S.D tw) A.loans) : Said g ρ s u t A := by
  exact ⟨wr.val_else said.val (fun r hr => reft_of (refs_sees (fits_relax fit) hr)) (fun _ => .inr free),said.node⟩

theorem Carried.write {c : Cx} {g : Call} {ρ : Env} {st s : St}
    {a : Base.At} {v : Val} {tw : Ty} {q : Loan} {l : List (Val × Ty × VF)}
    (wr : Wr c g ρ st a v s q tw) (h : Carried g ρ st l)
    (free : ∀ u t A, (u,t,A) ∈ l → Free c q (turns g.S.D tw) A.loans) :
    Carried g ρ s l := by
  intro u t A hm
  obtain ⟨fit,said,full⟩ := h u t A hm
  exact ⟨fit,said_after_write wr fit said (free u t A hm),full⟩

#print axioms said_after_write
#print axioms Carried.write
end Ku.Event.Revised
