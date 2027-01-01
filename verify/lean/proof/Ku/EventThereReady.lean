import Ku.EventFindBeforeReset
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover

/-- A place may be looked for from this fact: its way goes through no reference, or what lies behind the references of the caller
got another value since an arena began again (`Renewed`, which H shows; before the first reset it is so: `renewed_before_reset`). -/
def FindReady (c : Cx) (g : Call) (ρ : Env) (st : St) (f : Fact) (p : Place) : Prop := .to ∉ p.way ∨ Ku.G.Renewed c g ρ st f

theorem FindReady.less {c : Cx} {g : Call} {ρ : Env} {st : St} {f f' : Fact} {p : Place} (h : FindReady c g ρ st f p) (e : Less f f') :
    FindReady c g ρ st f' p := h.imp id (renewed_less e)
theorem FindReady.same {c : Cx} {g : Call} {ρ : Env} {st s : St} {f : Fact} {p : Place} (h : FindReady c g ρ st f p) (e : Same st s) :
    FindReady c g ρ s f p := h.imp id (renewed_same e)
theorem FindReady.before_reset {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact} {p : Place} (h : f.old = false) : FindReady c g ρ st f p :=
  .inr (renewed_before_reset h)

end Ku.Event.Revised
namespace Ku.Cover
open Ku.Base Ku.Judge Ku.Event.Revised
set_option autoImplicit true

theorem tri_there_less {p : Place} {f : Fact} : Tri c (fun w => Less f w.f) (there p) fun _ w => Less f w.f := by
  unfold there
  exact by_seq ((tri_fix (F := fun f' => Less f f') (find_f (f := default)) fun _ h => find_f.post fun _ _ e => by rw [e]; exact h)) fun _ =>
    by_seq (reads_f (F := fun f' => Less f f') fun _ _ l h => less_trans h l) fun _ => tri_pure fun _ h => h

theorem there_less {w : W} (ok : Ok c (there p false c w).2) : Less w.f (there p false c w).2.f :=
  tri_there_less.spec w less_refl ok

theorem tri_there_at {f : Fact} (hb : Tab c g ρ st) (ht : TypCore c g ρ st) (hr : Rooted g ρ p.root)
    (hs : wayTy g.S.D (rootTy c p.root, false) p.way = some (t, b)) (hi : ∀ i, .elem i ∈ p.way → okIdx c i)
    (ready : FindReady c g ρ st f p) :
    Tri c (fun w => Cov g ρ st w.f ∧ Less f w.f) (there p) fun r w => (Cov g ρ st w.f ∧ Less f w.f) ∧ Finds g ρ st p r t b := by
  refine ⟨(tri_there_less (f := f)).mono, fun w hw ok => ?_⟩
  have less := tri_there_less.spec w hw.2 ok
  rcases ready with h | h
  · have q := (tri_there_no_to hb ht hr hs h hi).spec w hw.1 ok
    exact ⟨⟨q.1, less⟩, q.2⟩
  · have q := (tri_there_renewed hb ht hr hs hi).spec w ⟨hw.1, renewed_less hw.2 h⟩ ok
    exact ⟨⟨q.1, less⟩, q.2⟩

/-- What is there is read, from a fact that is ready for it. -/
theorem there_ready {w : W} (hb : Tab c g ρ st) (ht : TypCore c g ρ st) (hr : Rooted g ρ p.root)
    (hs : wayTy g.S.D (rootTy c p.root, false) p.way = some (t, b)) (hi : ∀ i, .elem i ∈ p.way → okIdx c i)
    (ready : FindReady c g ρ st w.f p) (hc : Cov g ρ st w.f) (ok : Ok c (there p false c w).2) :
    Cov g ρ st (there p false c w).2.f ∧ Finds g ρ st p (there p false c w).1 t b := by
  have h := (tri_there_at hb ht hr hs hi ready).spec w ⟨hc, less_refl⟩ ok
  exact ⟨h.1.1, h.2⟩

end Ku.Cover
