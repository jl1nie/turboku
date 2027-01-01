import Ku.Base
namespace Ku.Event.Revised
open Ku.Base
set_option autoImplicit true
set_option maxHeartbeats 200000

/-- Actual some_ borrow is exactly a dynamic selection of one existing
element, with the same oracle and the same reference origin. A zero
window stops rather than manufacturing a reference to the container. -/
theorem some_make_at_elem (st : St) (ρ : Env) (known : Option (Place × Base.At)) (p : Place) (wr : Bool) :
    Part.make st ρ known (.lend p wr .some_) = (do
      let (a,s) ← st.find ρ known p
      let (b,s') ← s.at_ ρ false a [.elem .any]
      .ok (.ref b.o b.way wr none (match b.since with | some t => t | none => s'.now) false,s')) := by
  unfold Part.make
  simp only [bind,Got.bind]
  cases hf : st.find ρ known p with
  | bad => rfl
  | stop => rfl
  | ok pair =>
    obtain ⟨a,s⟩ := pair
    cases hr : s.read a with
    | bad => simp [St.at_,hr,bind,Got.bind]
    | stop => simp [St.at_,hr,bind,Got.bind]
    | ok v =>
      cases hs : a.s with
      | none =>
        cases hc : count v with
        | bad => simp [St.at_,hr,hs,hc,bind,Got.bind]
        | stop => simp [St.at_,hr,hs,hc,bind,Got.bind]
        | ok n =>
          cases v <;> simp [St.at_,hr,hs,hc,bind,Got.bind] at *
          all_goals split <;> try rfl
          all_goals unfold St.coin; split <;> cases a.since <;> rfl
      | some q =>
        obtain ⟨i,n⟩ := q
        simp [St.at_,hr,hs,bind,Got.bind]
        split <;> try rfl
        unfold St.coin
        split <;> cases a.since <;> rfl

#print axioms some_make_at_elem
end Ku.Event.Revised
