import Ku.EventPutWholeRest
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- The bare-variable arena branch has a different Judge order from the
non-bare put: first gets/countsAs, then anew, then says. -/
theorem whole_put_rest_mine_arena {c : Cx} {s : W} {y x : Nat} {G : Judge.Got}
    (mine : c.f.mine.getD y true = true) (arena : arenaTy c.D (handTy c y) = true) :
    (wholePutRest c y x G c s).2 =
      (says y (putLit (anew c s).2 x) c (anew c s).2).2 := by
  unfold wholePutRest putLit
  simp only [bind,ReaderT.bind,StateT.bind,ty,Ku.Judge.mine,ofD,read,readThe,MonadReaderOf.read,
    ReaderT.read,get,getThe,MonadStateOf.get,liftM,monadLift,MonadLift.monadLift,StateT.get,pure,
    ReaderT.pure,StateT.pure]
  simp only [handTy] at arena
  rw [arena]
  simp only [ite_true,bind,ReaderT.bind,StateT.bind,Ku.Judge.mine,
    read,readThe,MonadReaderOf.read,pure,ReaderT.pure,StateT.pure,StateT.get,mine,Bool.not_true,ite_false]
  rfl

theorem whole_put_tail_mine_arena {c : Cx} {s : W} {y x : Nat} {G : Judge.Got} {known : Num.State}
    (mine : c.f.mine.getD y true = true) (arena : arenaTy c.D (handTy c y) = true) :
    let w := (countsAs known y x c (gets y G c s).2).2
    let w' := (anew c w).2
    (wholePutTail c known y x G c s).2 = (says y (putLit w' x) c w').2 := by
  dsimp only
  change (wholePutRest c y x G c (countsAs known y x c (gets y G c s).2).2).2 = _
  exact whole_put_rest_mine_arena mine arena

#print axioms whole_put_rest_mine_arena
#print axioms whole_put_tail_mine_arena
end Ku.Event.Revised
