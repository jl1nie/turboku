import Ku.EventFindBeforeReset
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover

/-- A place may be looked for from this fact: its way goes through no reference, or no arena was reset yet. The case that
remains is a way through a reference after a reset; what gives it has to be added here. -/
def FindReady (f : Fact) (p : Place) : Prop := .to ∉ p.way ∨ f.old = false

theorem FindReady.same {f f' : Fact} {p : Place} (h : FindReady f p) (e : f'.old = f.old) : FindReady f' p :=
  h.imp id fun h => e.trans h

end Ku.Event.Revised
namespace Ku.Cover
open Ku.Base Ku.Judge Ku.Event.Revised
set_option autoImplicit true

theorem tri_there_old {p : Place} {o : Bool} : Tri c (fun w => w.f.old = o) (there p) fun _ w => w.f.old = o := by
  unfold there
  exact by_seq ((tri_fix (F := fun f => f.old = o) (find_f (f := default)) fun _ h => find_f.post fun _ _ e => by rw [e]; exact h)) fun _ =>
    by_seq (reads_f (F := fun f => f.old = o) fun _ _ l h => l.rest.2.1.trans h) fun _ => tri_pure fun _ h => h

theorem tri_there_at {o : Bool} (hb : Tab c g ρ st) (ht : TypCore c g ρ st) (hr : Rooted g ρ p.root)
    (hs : wayTy g.S.D (rootTy c p.root, false) p.way = some (t, b)) (hi : ∀ i, .elem i ∈ p.way → okIdx c i)
    (ready : .to ∉ p.way ∨ o = false) :
    Tri c (fun w => Cov g ρ st w.f ∧ w.f.old = o) (there p) fun r w => (Cov g ρ st w.f ∧ w.f.old = o) ∧ Finds g ρ st p r t b := by
  refine ⟨(tri_there_old (o := o)).mono, fun w hw ok => ?_⟩
  have old := tri_there_old.spec w hw.2 ok
  rcases ready with h | h
  · have q := (tri_there_no_to hb ht hr hs h hi).spec w hw.1 ok
    exact ⟨⟨q.1, old⟩, q.2⟩
  · have q := (tri_there_before_reset hb ht hr hs hi).spec w ⟨hw.1, hw.2.trans h⟩ ok
    exact ⟨⟨q.1, old⟩, q.2⟩

/-- What is there is read, from a fact that is ready for it. -/
theorem there_ready {w : W} (hb : Tab c g ρ st) (ht : TypCore c g ρ st) (hr : Rooted g ρ p.root)
    (hs : wayTy g.S.D (rootTy c p.root, false) p.way = some (t, b)) (hi : ∀ i, .elem i ∈ p.way → okIdx c i)
    (ready : FindReady w.f p) (hc : Cov g ρ st w.f) (ok : Ok c (there p false c w).2) :
    Cov g ρ st (there p false c w).2.f ∧ Finds g ρ st p (there p false c w).1 t b := by
  have h := (tri_there_at hb ht hr hs hi ready).spec w ⟨hc, rfl⟩ ok
  exact ⟨h.1.1, h.2⟩

theorem there_old {w : W} (ok : Ok c (there p false c w).2) : (there p false c w).2.f.old = w.f.old :=
  tri_there_old.spec w rfl ok

end Ku.Cover
