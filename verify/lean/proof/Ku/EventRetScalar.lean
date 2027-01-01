import Ku.FOpenTaken
import Ku.FRet
import Ku.FSwapMore
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- For G: the actual returned value of a Ku function cannot be junk
when its declared result is a scalar. No such claim about arbitrary
Said/Fits values is made. The return type alignment belongs to I. -/
theorem ret_hand_scalar_ready {S : World} {pr : Prog} {c : Cx}
    {g : Call} {k : Nat} {ρ : Env} {st s : St} {f : Fact} {d : List Nat}
    {x : Option Nat} {v : Val}
    (at_ : AtCore c g ρ st f) (live : Live S g k ρ st d)
    (ty : ∀ y, x = some y → handTy c y = g.S.ret k)
    (actual : retHand pr k ρ st x = .ok (v,s)) : ScalarReady (g.S.ret k) v := by
  cases x with
  | none =>
    change (.ok (.int 0,st) : Base.Got (Val × St)) = .ok (v,s) at actual
    have h := congrArg Prod.fst (Base.Got.ok.inj actual)
    change Val.int 0 = v at h
    rw [← h]
    exact scalar_ready_int _
  | some y =>
    exact ty y rfl ▸ hand_scalar_ready_core at_ live actual

#print axioms ret_hand_scalar_ready
end Ku.Event.Revised
