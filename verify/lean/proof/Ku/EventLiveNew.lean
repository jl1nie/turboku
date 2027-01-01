import Ku.EventHandGeneral
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- H/I destination-specific conditions, without duplicating Fine,
Typ, Tab or the local/outer address bounds from LiveBase. -/
structure BaseExistingSlot (c : Cx) (g : Call) (ρ : Env) (st : St) (x : Nat) : Prop where
  place : ∃ o b, ρ.lookup x = some o ∧ st.objs[o]? = some b ∧ b.live = true
  arena : ∀ o, ρ.lookup x = some o → NoArenaAt st o
  apart : Apart c g ρ {loc := .var x} (turns g.S.D (handTy c x))

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- Existing destinations no longer assume a live object. The lookup is
an actual binding; I validates x outside the may-dead set. -/
structure ExistingSlot (c : Cx) (g : Call) (ρ : Env) (st : St) (x : Nat) (dead : List Nat) : Prop where
  bound : ∃ o, ρ.lookup x = some o
  notDead : x ∉ dead
  arena : ∀ o, ρ.lookup x = some o → NoArenaAt st o
  apart : Apart c g ρ {loc := .var x} (turns g.S.D (handTy c x))

theorem ExistingSlot.place {S : World} (h : ExistingSlot c g ρ st x d) (live : Live S g k ρ st d)
    (mine : g.mine x = true) :
    ∃ o b, ρ.lookup x = some o ∧ st.objs[o]? = some b ∧ b.live = true := by
  obtain ⟨o,ho⟩ := h.bound
  obtain ⟨b,hb,hl⟩ := live.alive x o mine h.notDead ho
  exact ⟨o,b,ho,hb,hl⟩

theorem ExistingSlot.base {S : World} (h : ExistingSlot c g ρ st x d) (live : Live S g k ρ st d)
    (mine : g.mine x = true) :
    BaseExistingSlot c g ρ st x := ⟨h.place live mine,h.arena,h.apart⟩

end Ku.Event.Revised
