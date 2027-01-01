import Ku.EventCore
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- The executable I check is independent of the judge's abstract facts.
Only the variables whose *slots* are made/reassigned or killed count;
put to an existing place and dropping its value are not slot creation. -/
def writesSlot : Do → List Nat
  | .begin_ x _ | .def_ x .. | .swap x .. | .call x .. => [x]
  | .open_ _ l _ => l.map (·.1)
  | _ => []

def killsSlot : Do → List Nat
  | .end_ xs | .turn xs | .fail xs => xs
  | _ => []

def mineBit (f : FunI) (x : Nat) : Bool := f.mine.getD x true

def mineCheck (f : FunI) (m : Fun) : Bool :=
  m.evs.all (fun e => (writesSlot e.what ++ killsSlot e.what).all (mineBit f))

/-- Separate entry check for parameters and the closure's captured-name list.
The compiler's variable levels give these; the program checker can validate
both without relying on them implicitly. -/
def mineEntryCheck (f : FunI) (m : Fun) : Bool :=
  m.params.all (mineBit f) && f.caught.all (fun x => !(mineBit f x))

theorem mineCheck_params {f : FunI} {m : Fun} (h : mineEntryCheck f m = true) :
    ∀ x ∈ m.params, mineBit f x = true := by
  simp only [mineEntryCheck,Bool.and_eq_true,List.all_eq_true] at h
  exact h.1

theorem mineCheck_event {f : FunI} {m : Fun} (h : mineCheck f m = true)
    (he : e ∈ m.evs) : ∀ x ∈ writesSlot e.what ++ killsSlot e.what, mineBit f x = true := by
  simp only [mineCheck,List.all_eq_true] at h
  exact h e he

theorem mineCheck_caught {f : FunI} {m : Fun} (h : mineEntryCheck f m = true) :
    ∀ x ∈ f.caught, mineBit f x = false := by
  simp only [mineEntryCheck,Bool.and_eq_true,List.all_eq_true] at h
  intro x hx
  simpa using h.2 x hx

theorem mine_eq_slots (m : Fun) : m.mine = m.params ++ m.evs.flatMap (fun e => writesSlot e.what) := by
  unfold Fun.mine
  congr 1

theorem mineCheck_machine {f : FunI} {m : Fun} (h : mineCheck f m = true) (entry : mineEntryCheck f m = true) :
    ∀ x ∈ m.mine, mineBit f x = true := by
  rw [mine_eq_slots]
  intro x hx
  rcases List.mem_append.mp hx with hm | hm
  · exact mineCheck_params entry x hm
  · obtain ⟨e,he,hx⟩ := List.mem_flatMap.mp hm
    exact mineCheck_event h he x (List.mem_append_left _ hx)

theorem mineCheck_no_overlap {f : FunI} {m : Fun} (h : mineCheck f m = true) (entry : mineEntryCheck f m = true) :
    ∀ x ∈ m.mine, x ∉ f.caught := by
  intro x hx hc
  have a := mineCheck_machine h entry x hx
  have b := mineCheck_caught entry x hc
  rw [a] at b; cases b

/-- The executable acceptance yields the concrete call's Live.mine bit
from Typ.mine, not an extra state assumption. -/
theorem mineCheck_dest {c : Cx} {g : Call} {ρ : Env} {st : St} {m : Fun}
    (h : mineCheck c.f m = true) (ht : Typ c g ρ st) (he : e ∈ m.evs)
    (hx : x ∈ writesSlot e.what ++ killsSlot e.what) : g.mine x = true := by
  rw [ht.mine]; exact mineCheck_event h he x hx

/-- The reported synthetic captured-slot endings are rejected by I, even
if the old judgment accepts the event. -/
def capturedI : FunI := { (default : FunI) with mine := #[false], caught := [0] }
def oneEvent (d : Do) : Fun := { params := [], evs := [{what := d,to := []}] }
example : mineCheck capturedI (oneEvent (.end_ [0])) = false := rfl
example : mineCheck capturedI (oneEvent (.turn [0])) = false := rfl
example : mineCheck capturedI (oneEvent (.fail [0])) = false := rfl
example : mineCheck capturedI (oneEvent (.def_ 0 .same [.num (.lit 1)])) = false := rfl

#print axioms mine_eq_slots

#print axioms mineCheck_params
#print axioms mineCheck_event
#print axioms mineCheck_machine
#print axioms mineCheck_no_overlap
#print axioms mineCheck_dest
end Ku.Event.Revised
