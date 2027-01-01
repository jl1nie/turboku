import Ku.Kept
import Ku.Lend
import Ku.NumLink
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem forIn_same {L : List α} {β : Type} {f h : α → β → J (ForInStep β)} {init : β}
    (eq : ∀ a ∈ L, ∀ b, f a b = h a b) : forIn L init f = forIn L init h := by
  induction L generalizing init with
  | nil => rfl
  | cons a L ih =>
    simp only [List.forIn_cons,eq a (by simp)]
    congr 1
    funext v
    cases v with
    | done => rfl
    | yield b => exact ih (fun q hq => eq q (by simp [hq]))

end Ku.Event.Revised
