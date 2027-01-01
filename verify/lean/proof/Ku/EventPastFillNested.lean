import Ku.EventFindBeforeReset
import Ku.EventRead
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2000000

/-- Old=false permits any typed path; otherwise the currently proved
reader covers paths without dereference. The remaining E case is
old=true with actual .to, not an assumption about the poststate. -/
def FindReady (f : Fact) (p : Place) : Prop := .to ∉ p.way ∨ f.old = false

theorem tri_find_core_ready {c : Cx} {g : Call} {ρ : Env} {st : St}
    {f : Fact} {p : Place} {t : Ty} {b : Bool}
    (hb : Tab c g ρ st) (ht : TypCore c g ρ st) (hc : Cov g ρ st f)
    (ty : ReadType c g ρ p t b) (ready : FindReady f p)
    (full : ∀ x, p.root = .var x → (f.vs.getD x {}).has = .full) :
    Tri c (fun w => w.f = f) (find p) fun r w => w.f = f ∧ Finds g ρ st p r t b := by
  obtain ⟨hr,hs,hi⟩ := ty
  rcases ready with h | h
  · exact tri_find_no_to hb ht hc hr hs h hi full
  · exact tri_find_before_reset hb ht hc hr hs h hi full

end Ku.Event.Revised
