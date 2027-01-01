import Ku.Kept
import Ku.Lend
import Ku.NumLink
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem same_said {g : Call} {ρ : Env} {st s : St} {v : Val} {t : Ty} {A : VF}
    (h : Same st s) (he : Said g ρ st v t A) : Said g ρ s v t A := by
  refine ⟨⟨he.val.empty,he.val.full,he.val.loans,?_,?_⟩,he.node⟩
  · intro k hk; obtain ⟨h1,h2⟩ := he.val.codes k hk
    exact ⟨h1,fun nb p hp => by
      obtain ⟨l,hl,hi⟩ := h2 nb p hp
      exact ⟨l,hl,(h.is).mpr hi⟩⟩
  · intro h0 r hr
    obtain ⟨l,hl,ht,hg⟩ := he.val.good h0 r hr
    exact ⟨l,hl,ht,fun e => h.there.mpr (hg e)⟩

end Ku.Event
