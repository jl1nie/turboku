import Ku.EventPastControl
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000

theorem cached_single_tag_core {c : Cx} {g : Call} {ρ : Env} {st : St}
    {w : W} {p : Place} {a : Base.At} {i : Nat} {v : List Loc}
    (h : AtCore c g ρ st w.f)
    (fact : w.f.asked = some (p,[i],v))
    (cache : st.asked = some (p,a)) : ∃ l, st.read a = .ok (.alt i l) := by
  have ha := h.cov.asked
  rw [fact] at ha
  obtain ⟨b,hb,_,tag⟩ := ha
  rw [cache] at hb
  cases hb
  obtain ⟨j,l,read,mem⟩ := tag (by simp)
  have eq : j = i := by simpa using mem
  subst j
  exact ⟨l,read⟩

/-- The singleton root loan in Asked determines the object number.
The remaining root-cache shape is deliberately a separate invariant. -/
theorem cached_root_object_core {c : Cx} {g : Call} {ρ : Env} {st : St}
    {w : W} {r : Root} {a : Base.At} {tags : List Nat}
    (h : AtCore c g ρ st w.f)
    (fact : w.f.asked = some (⟨r,[]⟩,tags,[rootLoc r]))
    (cache : st.asked = some (⟨r,[]⟩,a)) :
    (match r with | .var x => ρ.lookup x = some a.o | .glob n => a.o = n) := by
  have ha := h.cov.asked
  rw [fact] at ha
  obtain ⟨b,hb,⟨l,mem,_,way⟩,_⟩ := ha
  rw [cache] at hb
  cases hb
  have loc : l.loc = rootLoc r := by simpa using mem
  obtain ⟨k,t,s,origin,eq,_,_,_,_⟩ := way
  rw [loc] at origin
  cases r with
  | var x => exact eq ▸ origin.1
  | glob n => exact eq ▸ origin.1

end Ku.Event.Revised
