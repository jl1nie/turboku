import Ku.EventLengthFrame
import Ku.EventTypCore
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2000000

variable {st st' : St}

theorem LenFrame.typ_core (h : LenFrame st st') (ht : TypCore c g ρ st)
    (fit : ∀ o b', st'.objs[o]? = some b' → b'.val ≠ .none → Fits g.S false g.T b'.val (g.T o).ty) :
    TypCore c g ρ st' := by
  refine ⟨ht.mine,ht.inner,ht.hot,ht.asks,ht.D,?_,ht.vars,?_,?_,ht.globTy,ht.rooms,ht.text,ht.globs,ht.entry⟩
  · refine ⟨fun o b hb => by by_cases hn : b.val = .none; exact .inl hn; exact .inr (fit o b hb hn),?_,?_⟩
    · intro o b' hb'
      obtain ⟨b,hb,_,ha,_⟩ := h.back o b' hb'
      rw [ha]; exact ht.typed.node o b hb
    · intro o b' hb' hh
      obtain ⟨b,hb,_,_,_⟩ := h.back o b' hb'
      exact ht.typed.text o b hb hh
  · intro n hn
    obtain ⟨b,hb,hl,hv⟩ := ht.full n hn
    obtain ⟨b',hb',hl',_,rel⟩ := h.forward n b hb
    exact ⟨b',hb',hl'.trans hl,fun he => hv (rel.none.mp he)⟩
  · obtain ⟨b,hb,hl⟩ := ht.first
    obtain ⟨b',hb',hl',_,_⟩ := h.forward 0 b hb
    exact ⟨b',hb',hl'.trans hl⟩

end Ku.Event.Revised
