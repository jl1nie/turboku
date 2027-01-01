import Ku.EventSwapJudge
import Ku.EventRead
import Ku.EventMoreJudge
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- The actual there/read prefix for swap: Shape restricts the place to
a non-bare-slice value. Hence a successful read is non-none, and the
old value is strictly typed. The judge's read has not lost any More. -/
theorem swap_read_prefix {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {d : List Nat} {w : W} {p : Place} {t : Ty}
    (at_ : AtMore c g ρ st w.f) (live : Live S g k ρ st d)
    (ty : ReadType c g ρ p t false)
    (ok : Ok c (there p false c w).2) :
    Safe (readP st ρ p) fun (a,s,v) =>
      Same st s ∧ AtMore c g ρ s (there p false c w).2.f ∧ Live S g k ρ s d ∧
      Found' g ρ s a (there p false c w).1 t false ∧
      s.read a = .ok v ∧ v ≠ .none ∧ a.s = none ∧
      tyAt g.S.D (g.T a.o).ty a.way = some t ∧ Fits g.S false g.T v t := by
  obtain ⟨hr, hp, hi⟩ := ty
  obtain ⟨hc, hfind⟩ := (tri_there at_.tab at_.typ hr hp hi).spec w at_.cov ok
  have hm := (tri_there_more (c := c) (m := w.f.more) (p := p)).spec w rfl ok
  unfold readP
  rcases hfind with hstop | ⟨a,s,hs,hp,hfound⟩
  · simp [hstop,bind,Base.Got.bind,Safe]
  · rcases hfound with found | ⟨bad,_⟩
    · obtain ⟨v,hv,hn,hf⟩ := found.here
      have ha : a.s = none := by
        cases h : a.s <;> simp_all
      rw [ha] at hf
      simp only [hp,bind,Base.Got.bind,hv]
      refine ⟨hs,⟨⟨hs.cov hc,hs.typ at_.typ,hs.tab at_.tab⟩,?_⟩,live.same hs,found,hv,hn,ha,hf.1,hf.2⟩
      intro q hq
      exact (at_.more.same hs) q (hm.symm.trans hq)
    · cases bad

#print axioms swap_read_prefix
end Ku.Event.Revised
