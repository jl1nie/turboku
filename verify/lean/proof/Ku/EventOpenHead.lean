import Ku.EventOpen
import Ku.EventMoreControl
import Ku.EventMoreJudge
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- The uncached opening path uses the actual machine finder and
Judge.there. A cached discriminant has a separate correspondence. -/
theorem open_right_place {pr : Prog} {ρ : Env} {st s : St} {k : Nat}
    {p : Place} {a : Base.At}
    (h : st.place ρ p = .ok (a,s)) :
    St.right pr ρ k p a = .ok () := by
  obtain ⟨root,way⟩ := p
  cases root with
  | glob g => cases way <;> rfl
  | var x =>
    cases way with
    | cons hd tl => rfl
    | nil =>
      cases hx : ρ.lookup x with
      | none => simp [St.place,Env.obj,hx,bind,Got.bind] at h
      | some o =>
        simp [St.place,Env.obj,hx,St.at_,bind,Got.bind] at h
        obtain ⟨rfl,rfl⟩ := h
        simp [St.right,Env.obj,hx,bind,Got.bind]

theorem open_prefix_uncached {S : World} {pr : Prog} {k : Nat} {c : Cx} {g : Call}
    {ρ : Env} {st : St} {w : W} {p : Place} {t : Ty} {b : Bool} {d : List Nat}
    (h : AtMore c g ρ st w.f) (live : Live S g k ρ st d)
    (ty : ReadType c g ρ p t b) (ok : Ok c (there p false c w).2)
    (uncached : knownE st p = none) :
    Safe (st.find ρ (knownE st p) p) fun (a,s) =>
      AtMore c g ρ s (there p false c w).2.f ∧ Live S g k ρ s d ∧
      FoundZ g ρ s a (there p false c w).1 t b ∧ St.right pr ρ k p a = .ok () := by
  obtain ⟨hr,hp,hi⟩ := ty
  obtain ⟨hc,found⟩ := (tri_there h.tab h.typ hr hp hi).spec w h.cov ok
  have hm := (tri_there_more (m := w.f.more) (c := c) (p := p)).spec w rfl ok
  rw [uncached]
  change Safe (st.place ρ p) _
  rcases found with stop | ⟨a,s,same,place,hf⟩
  · rw [stop]; trivial
  · rw [place]
    exact ⟨⟨⟨same.cov hc,same.typ h.typ,same.tab h.tab⟩,
      fun q hq => h.more.same same q (hm.symm.trans hq)⟩,live.same same,hf,open_right_place place⟩

#print axioms open_right_place
#print axioms open_prefix_uncached
end Ku.Event.Revised
