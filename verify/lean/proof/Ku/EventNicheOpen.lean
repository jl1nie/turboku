import Ku.EventPastOpenCached
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 3000000

theorem cached_append_find (st : St) (ρ : Env) (p : Place) (a : Base.At) (s : Step) :
    st.find ρ (some (p,a)) {p with way := p.way ++ [s]} = st.at_ ρ false a [s] := by
  simp [St.find]

theorem cached_append_singleton_variant {c : Cx} {g : Call} {ρ : Env} {st : St}
    {w : W} {p : Place} {a : Base.At} {tag : Nat} {ls : List Loc}
    (h : AtCore c g ρ st w.f) (fact : w.f.asked = some (p,[tag],ls))
    (cache : st.asked = some (p,a)) :
    ∃ l, st.read a = .ok (.alt tag l) ∧
      st.find ρ (some (p,a)) {p with way := p.way ++ [.in_ tag 0 none]} =
        st.at_ ρ false a [.in_ tag 0 none] := by
  obtain ⟨l,read⟩ := cached_single_tag_core h fact cache
  exact ⟨l,read,cached_append_find _ _ _ _ _⟩

end Ku.Event.Revised
