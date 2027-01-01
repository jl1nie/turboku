import Ku.EventEnds
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem event_turn {pr : Prog} {rest : Rest} {fuel k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {l : List Nat}
    {c : Cx} {g : Call} {w : W} {Q : Val × St → Prop}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .turn l)
    (hc : Cov g ρ st w.f)
    (okClean : Ok c ((cleanJ e.gone c) w).2)
    (okEnds : Ok c ((endsJ l e.gone c) w).2)
    (clean : CleanRule c rest g ρ st w e.gone)
    (rules : ∀ g' s, EndRules c g' ρ l s ((cleanJ e.gone c) w).2)
    (guard : ∀ s, GuardRule ρ s e)
    (edge : ∀ g', EdgeRule rest k e g' ρ ((endsJ l e.gone c) w).2.f Q) :
    Safe (step pr rest fuel (.ev k i ρ) st) Q :=
  event_ends hf he (Or.inr (Or.inl hw)) hc okClean okEnds clean rules guard edge

#print axioms event_turn
end Ku.Event
