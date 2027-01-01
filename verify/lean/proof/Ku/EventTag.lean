import Ku.EventRead
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def tagJ (p : Place) : J Unit := do
  let c ← read
  let r ← there p
  let n := match r.ty with | .enum i a => (c.D.variants i a).length | _ => 0
  modify fun w => { w with many := n, f := { w.f with asked := some (p, [], un r.via (r.at_.map (·.loc))) } }

theorem tag_judge {node : Ku.Mean.Node} {p : Place}
    (h : node.what = .tag p) (l : List (Nat × Bool)) :
    Ku.Judge.does node (some l) = (do tagJ p; cleanJ l) := by
  unfold Ku.Judge.does tagJ cleanJ
  rw [h]
  funext c w
  rfl

theorem tag_machine {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {p : Place}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .tag p) :
    step pr rest n (.ev k i ρ) st =
      (readP st ρ p).bind fun (a, s, _) => doneE rest k e { s with asked := some (p, a) } ρ := by
  rw [step_ev hf he]
  simp only [evE, hw, readP]
  cases hp : st.place ρ p with
  | ok a => obtain ⟨a, s⟩ := a; cases hs : s.read a <;> simp [bind, Base.Got.bind, hs, pure]
  | stop => rfl
  | bad z => rfl

/-- E certifies the actual read before recording the discriminant address. -/
theorem tag_read {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {p : Place} {t : Ty} {b : Bool} (h : Before c g ρ st w)
    (ty : ReadType c g ρ p t b) (ok : Ok c ((there p false c) w).2) :
    Safe (readP st ρ p) fun (_, s, _) => Cov g ρ s ((there p false c) w).2.f := by
  obtain ⟨hr, hp, hi⟩ := ty
  obtain ⟨hc, hfind⟩ := (tri_there h.tab h.typ hr hp hi).spec w h.cov ok
  exact (readP_safe h.typ hfind).map fun (_, s, _) hs => hs.cov hc

#print axioms tag_judge
#print axioms tag_machine
#print axioms tag_read
end Ku.Event
