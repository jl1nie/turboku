import Ku.Acts
namespace Ku.Cover
open Ku.Base Ku.Judge
set_option autoImplicit true
set_option maxHeartbeats 1500000

/-- The actual write may spoil a value but does not remove outgoing
loans from the graph before the holders check. -/
theorem acted_heldNext {c : Cx} {q : Loan} {es : List Nat} {w w' : W} {isClo : Nat → Bool} {globs : Array VF} {nodes : VF}
    (run : w'.running = w.running) (h : Acted c q es w.f w'.f) {a b : Loan} (hb : b ∈ heldNext w isClo globs nodes a) :
    b ∈ heldNext w' isClo globs nodes a := by
  unfold heldNext at hb ⊢
  cases e : a.loc <;> simp only [e] at hb ⊢
  case var x =>
    simpa only [run,← (h.vs x).1.1,← (h.vs x).1.2.1] using hb
  case glob g => exact hb
  case node => exact hb
  case text => exact hb
  case raw => exact hb
  case out x d =>
    obtain ⟨u,hu,hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨hu,hkey⟩ := List.mem_filter.mp hu
    obtain ⟨key,u⟩ := u
    dsimp only at hkey hb
    obtain ⟨u',hu',less,_⟩ := h.outs key u hu
    exact List.mem_flatMap.mpr ⟨(key,u'),List.mem_filter.mpr ⟨hu',hkey⟩,by rw [less.1]; exact hb⟩

theorem acted_heldReach {c : Cx} {q : Loan} {es : List Nat} {w w' : W} {isClo : Nat → Bool} {globs : Array VF} {nodes : VF} {roots : List Loan}
    (run : w'.running = w.running) (h : Acted c q es w.f w'.f) {a : Loan} (ha : HeldReach w isClo globs nodes roots a) : HeldReach w' isClo globs nodes roots a := by
  induction ha with
  | root h => exact .root h
  | step _ hb ih => exact .step ih (acted_heldNext run h hb)

/-- A successful write neither conflicts with a direct held loan nor
with anything reachable in the original held graph. This strengthens
tri_write, which is kept as the existing direct-F interface. -/
theorem tri_write_reached {c : Cx} {q : Loan} {es by_ : List Nat} {before : W} :
    Tri c (fun w => w = before) (act q (.of es) by_) fun _ w =>
      Acted c q es before.f w.f ∧ w.held = before.held ∧ w.running = before.running ∧ Told c q (.of es) ∧
      ∀ v ∈ before.held, ∀ l, HeldReach before (cloVar c) c.t.globs c.t.nodes v.loans l → c.hits q (.of es) false l = none := by
  have beforeFrame : ∀ (w : W) (s : Sum), w.f = before.f ∧ w.held = before.held ∧ w.running = before.running →
      ({w with sum := s} : W).f = before.f ∧ ({w with sum := s} : W).held = before.held ∧ ({w with sum := s} : W).running = before.running := by intro _ _ h; exact h
  unfold act
  refine tri_bind ((tri_told' beforeFrame).pre fun w h => by rw [h]; exact ⟨rfl,rfl,rfl⟩) fun _ => by_seq (tri_passed_frame fun _ _ h => h) fun _ => by_read (by_get fun w0 => ?_)
  refine tri_bind (Q := fun _ w => Acted c q es before.f w.f ∧ w.held = before.held ∧ w.running = before.running ∧ Told c q (.of es))
    (tri_upd fun w hw => ⟨by rw [hw.2.1.1]; exact acted _ _, hw.2.1.2.1, hw.2.1.2.2, hw.2.2⟩) fun _ => ?_
  simp only [Option.all_none,ite_true]
  exact tri_holders_checked.post fun _ w h => ⟨h.1.1,h.1.2.1,h.1.2.2.1,h.1.2.2.2,fun v hv l hl =>
    (h.2 v (by rw [h.1.2.1]; exact hv)).2 (by intro e; have z := of_not_read (es := es); simp [e] at z) l (acted_heldReach h.1.2.2.1 h.1.1 hl)⟩

#print axioms acted_heldNext
#print axioms acted_heldReach
#print axioms tri_write_reached
end Ku.Cover
