import Ku.EventRead
import Ku.EventTypCore
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem found_read_core {c : Cx} {g : Call} {ρ : Env} {st : St}
    {a : Base.At} {r : Found} {t : Ty} {b : Bool}
    (ht : TypCore c g ρ st) (h : FoundZ g ρ st a r t b) :
    ∃ v, st.read a = .ok v := by
  rcases h with h | ⟨_, h⟩
  · obtain ⟨v, e, _, _⟩ := h.here
    exact ⟨v, e⟩
  · obtain ⟨o, w, s⟩ := h
    obtain ⟨obj, ho, hl⟩ := ht.first
    refine ⟨obj.val, ?_⟩
    simp [St.read, St.obj, o, w, ho, hl, bind, Base.Got.bind, Val.get]

theorem readP_safe_core {c : Cx} {g : Call} {ρ : Env} {st : St}
    {p : Place} {r : Found} {t : Ty} {b : Bool}
    (ht : TypCore c g ρ st) (h : Finds g ρ st p r t b) :
    Safe (readP st ρ p) fun (_, s, _) => Same st s := by
  unfold readP
  rcases h with h | ⟨a, s, hs, h, hfound⟩
  · simp [h, bind, Base.Got.bind, Safe]
  · obtain ⟨v, hv⟩ := found_read_core (ht.same hs) hfound
    simp only [h, bind, Base.Got.bind, hv]
    exact hs

end Ku.Event.Revised
