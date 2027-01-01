import Ku.EventPastDef
import Ku.EventDefTakePlain
import Ku.EventFindBeforeReset
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1500000

theorem part_take_plain_core {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {w : W} {d : List Nat} {p : Place} {t : Ty}
    {l : List (Val × Ty × VF)} {extra ptr : Bool}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d) (carry : Carried g ρ st l)
    (ty : ReadType c g ρ p t false)
    (path : .to ∉ p.way ∨ w.f.old = false)
    (ho : c.D.own t = false) (hv : views c.D t = false)
    (hs : shares c.D t = false) (hf : fns c.D t = false)
    (okThere : Ok c (there p false c w).2) :
    Safe ((Part.take p false).make st ρ none) fun (v,s) =>
      AtCore c g ρ s (defPartJ extra ptr (.take p false) c w).2.f ∧ Live S g k ρ s d ∧
        Carried g ρ s (l ++ [(v,t,(defPartJ extra ptr (.take p false) c w).1.v)]) := by
  obtain ⟨hr,ht,hi⟩ := ty
  have hread := path.elim
    (fun noTo => (tri_there_no_to h.tab h.typ hr ht noTo hi).spec w h.cov okThere)
    (fun old => (tri_there_before_reset h.tab h.typ hr ht hi).spec w ⟨h.cov,old⟩ okThere)
  obtain ⟨hc,hfind⟩ := hread
  have more := (tri_there_more (c := c) (p := p) (m := w.f.more)).spec w rfl okThere
  rcases hfind with hstop | ⟨a,s,same,hp,fnd⟩
  · simp [Part.make,St.find,hstop,bind,Got.bind,Safe]
  · rcases fnd with found | ⟨bad,_⟩
    · obtain ⟨v,hr,hn,hfit⟩ := found.here
      have ha : a.s = none := by cases e : a.s <;> simp_all
      rw [ha] at hfit
      have fit : Fits g.S false g.T v t := hfit.2
      have ht : (there p false c w).1.ty = t := found.ty
      obtain ⟨state,metadata⟩ := take_plain_eval ht ho hv hs hf
      have own := plain_no_owned fit (by rw [h.typ.D]; exact ho)
      rw [part_take_copy_machine hp hr hn (by simp [own])]
      have jEq : defPartJ extra ptr (.take p false) = take p false false := rfl
      rw [jEq,state,metadata]
      have sa : Same st (s.saw a) := same.trans same_saw
      have val := plain_take_said (g := g) (ρ := ρ) (st := st) fit hn
        (by rw [h.typ.D]; exact hv) (by rw [h.typ.D]; exact hs) (by rw [h.typ.D]; exact hf)
      exact ⟨⟨sa.cov hc,h.typ.same sa,sa.tab h.tab,fun q hq => (h.more.same sa) q (more.symm.trans hq)⟩,live.same sa,
        carried_append (carry.same sa) fit (Ku.Event.same_said sa val) rfl⟩
    · cases bad

theorem dead_core_part_take_plain_rule {S : World} {c : Cx} {k : Nat} {ρ : Env} {w : W} {d : List Nat}
    {p : Place} {t : Ty} {extra ptr : Bool} {prior : List Judge.Got}
    (path : .to ∉ p.way ∨ w.f.old = false)
    (types : ∀ (g : Call) (st : St), AtCore c g ρ st w.f → Live S g k ρ st d → ReadType c g ρ p t false)
    (ho : c.D.own t = false) (hv : views c.D t = false)
    (hs : shares c.D t = false) (hf : fns c.D t = false)
    (okThere : Ok c (there p false c w).2) :
    DeadCorePartRule S c k extra ptr ρ (.take p false) t d w prior := by
  intro g st l plan h live carry ok
  exact (part_take_plain_core (extra := extra) (ptr := ptr) h live carry (types g st h live) path
    ho hv hs hf okThere).map fun (v,s) ⟨ha,hl,hc⟩ => ⟨g,Grown.refl _,ha,hl,hc⟩


#print axioms part_take_plain_core
#print axioms dead_core_part_take_plain_rule
end Ku.Event.Revised
