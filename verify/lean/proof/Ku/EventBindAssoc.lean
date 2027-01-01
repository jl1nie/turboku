import Ku.EventCore
namespace Ku.Event
open Ku.Base
theorem got_bind_assoc {α β γ : Type} {a : Got α} {f : α → Got β} {g : β → Got γ} :
    (a.bind f).bind g = a.bind (fun x => (f x).bind g) := by
  cases a <;> rfl
theorem Safe.bind_then_pair {α β γ δ : Type} {r : Got (α × β)}
    {f : α → β → Got γ} {g : γ → Got δ} {P : γ → Prop} {Q : δ → Prop}
    (h : Safe (do let (a,b) ← r; f a b) P) (k : ∀ x, P x → Safe (g x) Q) :
    Safe (do let (a,b) ← r; let x ← f a b; g x) Q := by
  cases r with
  | bad why => exact h
  | stop => trivial
  | ok ab =>
    cases ab with
    | mk a b =>
      change Safe (f a b) P at h
      change Safe ((f a b).bind g) Q
      exact Safe.bind h fun x _ hx => k x hx
end Ku.Event
