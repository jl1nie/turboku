import Ku.EventOpenJudge
import Ku.EventEnds
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem open_holds_marky {c : Cx} {all : List (Nat × Judge.Got)} {x : Nat × Judge.Got}
    (hx : x ∈ all) :
    ((all.filter fun y => marky c.D (c.f.types.getD y.1 .void)).any (·.1 == x.1)) =
      marky c.D (c.f.types.getD x.1 .void) := by
  cases h : marky c.D (c.f.types.getD x.1 .void) with
  | false =>
    apply Bool.eq_false_iff.mpr
    intro ht
    obtain ⟨y,hy,he⟩ := List.any_eq_true.mp ht
    have hmark := (List.mem_filter.mp hy).2
    have he' : y.1 = x.1 := beq_iff_eq.mp he
    rw [he',h] at hmark
    contradiction
  | true =>
    apply List.any_eq_true.mpr
    exact ⟨x,List.mem_filter.mpr ⟨hx,h⟩,by simp⟩

def openBindOneJ (c : Cx) (r : Found) (marks : List Nat) (x : Nat × Judge.Got) : J Unit := do
  if marky c.D (c.f.types.getD x.1 .void) then
    upd fun f => { f with marks := (f.marks.filter fun (m : MF) => marks.contains m.var).map (fun m => { m with var := 1000005 }) ++ f.marks }
    if marks.isEmpty && (match r.ty with | .enum .. => true | _ => false) then
      upd fun f => { f with marks := ⟨1000005, [], [], [], []⟩ :: f.marks }
    gets x.1 { x.2 with marks := [1000005] }
  else gets x.1 { x.2 with marks := [] }

theorem forIn_same_on_mem {α β : Type} (l : List α) (b : β)
    (f g : α → β → J (ForInStep β)) (h : ∀ a ∈ l, ∀ b, f a b = g a b) :
    forIn l b f = forIn l b g := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
    simp only [List.forIn_cons,h a (by simp)]
    congr 1
    funext x
    cases x with
    | done => rfl
    | yield b => exact ih b (fun a ha => h a (List.mem_cons_of_mem _ ha))

/-- The mark decision for each name depends on that destination's type,
not on the length or remaining values of the list. -/
theorem openBindJ_forM (c : Cx) (r : Found) (marks : List Nat) (all : List (Nat × Judge.Got)) :
    openBindJ c r marks all = all.forM (openBindOneJ c r marks) := by
  rw [← forIn_unit_event]
  unfold openBindJ
  apply forIn_same_on_mem
  intro x hx b
  rw [open_holds_marky hx]
  unfold openBindOneJ
  cases b
  by_cases h : marky c.D (c.f.types.getD x.1 .void) = true
  · have h' : marky c.D (c.f.types[x.1]?.getD .void) = true := by simpa using h
    cases marks <;> cases r.ty <;> simp [h,h',bind_assoc,pure_bind]
  · have h' : ¬ marky c.D (c.f.types[x.1]?.getD .void) = true := by simpa using h
    simp [h,h',bind_assoc,pure_bind]

#print axioms open_holds_marky
#print axioms openBindJ_forM
end Ku.Event.Revised
