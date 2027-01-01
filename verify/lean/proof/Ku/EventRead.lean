import Ku.EventCore

/-! F, read-only prefixes: the E theorem tri_there supplies a real machine
place, not an assumed post-Cov. -/

namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def readP (st : St) (ρ : Env) (p : Place) : Base.Got (Base.At × St × Val) := do
  let (a, s) ← st.place ρ p
  let v ← s.read a
  pure (a, s, v)

/-- FoundZ's zero-slice case is a real read too: Typ.first says object
zero exists and is live. No non-empty value is claimed for that case. -/
theorem found_read {c : Cx} {g : Call} {ρ : Env} {st : St}
    {a : Base.At} {r : Found} {t : Ty} {b : Bool}
    (ht : Typ c g ρ st) (h : FoundZ g ρ st a r t b) :
    ∃ v, st.read a = .ok v := by
  rcases h with h | ⟨_, h⟩
  · obtain ⟨v, e, _, _⟩ := h.here
    exact ⟨v, e⟩
  · obtain ⟨o, w, s⟩ := h
    obtain ⟨obj, ho, hl⟩ := ht.first
    refine ⟨obj.val, ?_⟩
    simp [St.read, St.obj, o, w, ho, hl, bind, Base.Got.bind, Val.get]

theorem readP_safe {c : Cx} {g : Call} {ρ : Env} {st : St}
    {p : Place} {r : Found} {t : Ty} {b : Bool}
    (ht : Typ c g ρ st) (h : Finds g ρ st p r t b) :
    Safe (readP st ρ p) fun (_, s, _) => Same st s := by
  unfold readP
  rcases h with h | ⟨a, s, hs, h, hfound⟩
  · simp [h, bind, Base.Got.bind, Safe]
  · obtain ⟨v, hv⟩ := found_read (hs.typ ht) hfound
    simp only [h, bind, Base.Got.bind, hv]
    exact hs

def ReadType (c : Cx) (g : Call) (ρ : Env) (p : Place)
    (t : Ty) (b : Bool) : Prop :=
  Rooted g ρ p.root ∧
  wayTy g.S.D (rootTy c p.root, false) p.way = some (t, b) ∧
  ∀ i, .elem i ∈ p.way → okIdx c i

end Ku.Event
