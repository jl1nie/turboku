import Ku.EventEndFrame
import Ku.EventSettled
import Ku.EventSmall
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem Fine.ends {g : Call} {k : Nat} {ρ : Env} {st : St} {l : List Nat}
    (h : Fine g.S g.T k ρ st) : Fine g.S g.T k ρ (ρ.ends st l) := by
  have hs := ends_same_kill st ρ l
  refine ⟨⟨?_,h.mem.first,h.mem.plain,?_,?_,?_,h.mem.bare⟩,h.env,h.glob,?_⟩
  · rw [hs.objs]; simp [endKill,St.kill,h.mem.size]
  · intro o b hb
    obtain ⟨u,hu,_,hv,_⟩ := ends_back hb
    rw [hv]; exact h.mem.fits o u hu
  · intro o b hb
    obtain ⟨u,hu,ha,_,_⟩ := ends_back hb
    rw [ha]; exact h.mem.node o u hu
  · intro o b hb ht
    obtain ⟨u,hu,_,_,_⟩ := ends_back hb
    exact h.mem.text o u hu ht
  · rw [hs.asked]; exact h.ask

theorem Live.ends {S : World} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {l d : List Nat} (h : Live S g k ρ st d) :
    Live S g k ρ (ρ.ends st l) (d ++ l) := by
  have hs := ends_same_kill st ρ l
  refine ⟨{h.toLiveBase with fine := Fine.ends h.fine,asked_shape := ?_, real := (ends_small st ρ l).trans h.real, settled := Settled.ends h.settled l, arenas := (h.arenas.kill _).same hs},h.injective,?_⟩
  · intro p a hp; rw [hs.asked] at hp; exact h.asked_shape p a hp
  · intro x o mine hx ho
    have hd : x ∉ d := fun hm => hx (List.mem_append_left _ hm)
    have hl : x ∉ l := fun hm => hx (List.mem_append_right _ hm)
    obtain ⟨b,hb,bl⟩ := h.alive x o mine hd ho
    refine ⟨b,?_,bl⟩
    rw [ends_keep]
    · exact hb
    · intro hm
      obtain ⟨z,hz,hz'⟩ := List.mem_filterMap.mp hm
      have mz : g.mine z = true := by
        cases e : g.mine z
        · have h1 := h.toLiveBase.mine_after ho mine
          have h2 := h.locals z o hz'
          simp [e] at h2
          omega
        · rfl
      exact hl ((h.inj z x o mz mine hz' ho) ▸ hz)

end Ku.Event.Revised
