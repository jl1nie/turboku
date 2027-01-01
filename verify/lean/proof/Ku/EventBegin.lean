import Ku.EventCore

/-! F, begin: the exact pair of local actions before the common suffix. -/
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def beginJ (x : Nat) (v : Val) : J Unit := do
  setV x {}
  unsay x
  write { loc := .var x } .gone
  setV x { has := match v with | .none => .none | _ => .full }

/-- The event supplied to the judge and its cleanup suffix. -/
theorem begin_judge {node : Ku.Mean.Node} {x : Nat} {v : Val}
    (h : node.what = .begin_ x v) (l : List (Nat × Bool)) :
    Ku.Judge.does node (some l) = (do beginJ x v; cleanJ l) := by
  unfold Ku.Judge.does beginJ cleanJ
  rw [h]
  rfl

theorem begin_machine {pr : Prog} {rest : Rest} {n k i : Nat}
    {f : Fun} {e : Ev} {x : Nat} {v : Val} {ρ : Env} {st : St}
    (hf : pr.funs[k]? = some f) (he : f.evs[i]? = some e)
    (hw : e.what = .begin_ x v) :
    step pr rest n (.ev k i ρ) st =
      doneE rest k e (new st ρ x v).1 (new st ρ x v).2 := by
  rw [step_ev hf he]
  simp only [evE, hw]

/-- The two updates commute: unsay only alters flags, not variable values. -/
theorem begin_reorder (x : Nat) :
    (do setV x {}; unsay x : J Unit) = (do unsay x; setV x { has := .none }) := by
  funext c w
  let A : Fact → Fact := fun f => { f with vs := f.vs.setIfInBounds x {} }
  let B : Fact → Fact := fun f => if f.flags.isEmpty then f else
    { f with flags := (f.flags.filter (·.1 != x)).map fun (y, l) => (y, l.map (·.filter (· != x))) }
  change ((), { w with f := B (A w.f) }) =
    ((), { w with f := A (B w.f) })
  by_cases h : w.f.flags = [] <;> simp [A, B, h]

def initialVF (v : Val) : VF := { has := match v with | .none => .none | _ => .full }

def Begun (x : Nat) (v : Val) (f f' : Fact) : Prop :=
  ∃ mid, Went x f mid ∧
    f' = { mid with vs := mid.vs.setIfInBounds x (initialVF v) }

/-- The E lemma tri_leaves gives the judge-side invalidation on begin; the
last assignment records precisely the presence/absence of the new value. -/
theorem tri_begin {c : Cx} {f : Fact} {H : List VF} {x : Nat} {v : Val} :
    Tri c (fun w => w.f = f ∧ w.held = H) (beginJ x v)
      fun _ w => Begun x v f w.f ∧ w.held = H ∧ ∀ a ∈ H, Off x a.loans := by
  let tail : Unit → J Unit := fun _ => do
    act { loc := .var x } .gone
    setV x { has := match v with | .none => .none | _ => .full }
  have h := congrArg (fun m : J Unit => m >>= tail) (begin_reorder x)
  have h' : beginJ x v = (do
      unsay x
      setV x { has := .none }
      act { loc := .var x } .gone
      setV x { has := match v with | .none => .none | _ => .full }) := by
    simpa only [beginJ, write, tail, bind_assoc] using h
  rw [h']
  have h3 := tri_bind (tri_leaves (y := x) (f := f) (H := H) (c := c)) fun _ =>
    (tri_upd (c := c) (g := fun a => { a with vs := a.vs.setIfInBounds x (initialVF v) })
      (P := fun w => Went x f w.f ∧ w.held = H ∧ ∀ a ∈ H, Off x a.loans)
      (Q := fun _ w => Begun x v f w.f ∧ w.held = H ∧ ∀ a ∈ H, Off x a.loans)
      fun w hw => ⟨⟨w.f, hw.1, rfl⟩, hw.2⟩)
  simpa only [bind_assoc, setV, initialVF] using h3

#print axioms begin_judge
#print axioms begin_machine
#print axioms begin_reorder
#print axioms tri_begin
end Ku.Event
