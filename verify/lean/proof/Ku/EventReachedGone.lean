import Ku.Gone
namespace Ku.Cover
open Ku.Base Ku.Judge
set_option autoImplicit true
set_option maxHeartbeats 1500000

/-- Move-out clears the moved variable's row, but every other graph
edge survives. A path reaching the cleared row is detected before
following that row, so its old outgoing loans cannot hide a conflict. -/
theorem went_heldNext {y : Nat} {w w' : W} {isClo : Nat → Bool} {globs : Array VF} {nodes : VF}
    (run : w'.running = w.running) (h : Went y w.f w'.f) {a b : Loan} (off : a.loc ≠ .var y)
    (hb : b ∈ heldNext w isClo globs nodes a) : b ∈ heldNext w' isClo globs nodes a := by
  unfold heldNext at hb ⊢
  cases e : a.loc <;> simp only [e] at hb ⊢
  case var x =>
    have ne : x ≠ y := by intro hx; subst x; exact off e
    simpa only [run,← (h.vs x ne).1.1,← (h.vs x ne).1.2.1] using hb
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

theorem went_heldReach_off {y : Nat} {w w' : W} {isClo : Nat → Bool} {globs : Array VF} {nodes : VF} {roots : List Loan}
    (run : w'.running = w.running) (h : Went y w.f w'.f)
    (checked : ∀ a, HeldReach w' isClo globs nodes roots a → a.loc ≠ .var y) {a : Loan}
    (ha : HeldReach w isClo globs nodes roots a) : HeldReach w' isClo globs nodes roots a ∧ a.loc ≠ .var y := by
  induction ha with
  | root hm => exact ⟨.root hm,checked _ (.root hm)⟩
  | step _ hb ih =>
    have h' : HeldReach w' isClo globs nodes roots _ := .step ih.1 (went_heldNext run h ih.2 hb)
    exact ⟨h',checked _ h'⟩

/-- Successful removal of a local name excludes the name from the
transitive held graph *before* the row is cleared. -/
theorem tri_leaves_reached {c : Cx} {y : Nat} {before : W} :
    Tri c (fun w => w = before) (do unsay y; setV y { has := .none }; act { loc := .var y } .gone)
      fun _ w => Went y before.f w.f ∧ w.held = before.held ∧ w.running = before.running ∧
        ∀ v ∈ before.held, ∀ l, HeldReach before (cloVar c) c.t.globs c.t.nodes v.loans l → l.loc ≠ .var y := by
  let f := before.f
  let H := before.held
  let R := before.running
  refine tri_bind (Q := fun _ w => w.f = { f with flags := (f.flags.filter (·.1 != y)).map fun (z,l) => (z,l.map (·.filter (· != y))) } ∧ w.held = H ∧ w.running = R)
    (tri_upd fun w h => ⟨by rw [h]; exact unsaid y f,by rw [h],by rw [h]⟩) fun _ => ?_
  refine tri_bind (Q := fun _ w => w.f = { f with vs := f.vs.setIfInBounds y {has := .none}, flags := (f.flags.filter (·.1 != y)).map fun (z,l) => (z,l.map (·.filter (· != y))) } ∧ w.held = H ∧ w.running = R)
    (tri_upd fun w h => ⟨by rw [h.1],h.2⟩) fun _ => ?_
  unfold act
  refine tri_bind ((tri_told' (F := fun w => w.f = _ ∧ w.held = H ∧ w.running = R) fun _ _ h => h).post fun _ _ h => h.1) fun _ => by_seq (tri_passed_frame fun _ _ h => h) fun _ => by_read (by_get fun w0 => ?_)
  refine tri_bind (Q := fun _ w => Went y f w.f ∧ w.held = H ∧ w.running = R) (tri_upd fun w hw => ⟨by rw [hw.2.1]; exact went _ _,hw.2.2⟩) fun _ => ?_
  simp only [Option.all_none,ite_true]
  exact tri_holders_checked.post fun _ w h => ⟨h.1.1,h.1.2.1,h.1.2.2,fun v hv l hl =>
    (went_heldReach_off h.1.2.2 h.1.1 (fun a ha => gone_hit ((h.2 v (by rw [h.1.2.1]; exact hv)).2 (by decide) a ha)) hl).2⟩

#print axioms went_heldNext
#print axioms went_heldReach_off
#print axioms tri_leaves_reached
end Ku.Cover
