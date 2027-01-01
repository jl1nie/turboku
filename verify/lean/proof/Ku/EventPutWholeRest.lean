import Ku.EventPutJudge
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def wholePutRest (c : Cx) (y x : Nat) (G : Judge.Got) : J Unit := do
  if arenaTy c.D (← ty y) then anew
  says y (match (← get).f.lit with | some (z,n) => if z == x then some n else none | none => none)
  let turnsOf ← ofD (turns · (c.f.types.getD y .void))
  if !(← mine (.var y)) then
    tell fun s => {s with writes := un s.writes [(.var y, [], turnsOf)]}
    if ← ofD (marky · (c.f.types.getD y .void)) then tell fun s => {s with swaps := un s.swaps [.var y]}
    store {loc := .var y} G (← ty y) false false

def wholePutTail (c : Cx) (known : Num.State) (y x : Nat) (G : Judge.Got) : J Unit := do
  gets y G
  countsAs known y x
  wholePutRest c y x G

def putLit (w : W) (x : Nat) := match w.f.lit with | some (z,n) => if z == x then some n else none | none => none

theorem whole_put_rest_mine {c : Cx} {s : W} {y x : Nat} {G : Judge.Got}
    (mine : c.f.mine.getD y true = true) (arena : arenaTy c.D (handTy c y) = false) :
    (wholePutRest c y x G c s).2 = (says y (putLit s x) c s).2 := by
  unfold wholePutRest putLit
  simp only [bind,ReaderT.bind,StateT.bind,ty,Ku.Judge.mine,ofD,read,readThe,MonadReaderOf.read,ReaderT.read,
    get,getThe,MonadStateOf.get,liftM,monadLift,MonadLift.monadLift,StateT.get,pure,ReaderT.pure,StateT.pure]
  simp only [handTy] at arena
  rw [arena]
  simp only [Bool.false_eq_true,ite_false,bind,ReaderT.bind,StateT.bind,Ku.Judge.mine,
    read,readThe,MonadReaderOf.read,ReaderT.read,pure,ReaderT.pure,StateT.pure,StateT.get,mine,Bool.not_true]
  rfl

#print axioms whole_put_rest_mine
end Ku.Event.Revised
