import Ku.EventOpenParts
import Ku.EventDefOrdinaryMore
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 400000

def openSinglePart (c : Cx) (w : W) (p : Place) (q : Part) : Judge.Got × W :=
  let s := (there p false c w).2
  part q true c s

def openSingleStored (c : Cx) (w : W) (p : Place) (x : Nat) (q : Part) : W :=
  let mid := openSinglePart c w p q
  (gets x {mid.1 with marks := []} c mid.2).2

theorem openFinish_no_move (c : Cx) (r : Found) (v : Option Nat)
    (asked : Option (Place × List Nat × List Loc)) (names : List (Nat × Part))
    (gone : List (Nat × Bool)) :
    openFinishJ c r v asked names false false gone = cleanJ gone := by
  unfold openFinishJ cleanJ
  rfl

theorem openBindOne_plain {c : Cx} {r : Found} {marks : List Nat} {x : Nat} {G : Judge.Got}
    (h : marky c.D (c.f.types.getD x .void) = false) :
    openBindOneJ c r marks (x,G) = gets x {G with marks := []} := by
  unfold openBindOneJ
  simp only [h,Bool.false_eq_true,ite_false]

theorem open_single_judge {c : Cx} {i : Nat} {w : W} {e : Ev} {p : Place} {x : Nat} {q : Part}
    (hj : (c.f.evs.getD i default).what = .open_ p [(x,q)] false)
    (gone : c.f.gone.map (·.getD i []) = some e.gone)
    (plain : marky c.D (c.f.types.getD x .void) = false)
    (notMove : tookPart q = false) :
    judgeAfter c i w = (cleanJ e.gone c (openSingleStored c (reset w i) p x q)).2 := by
  unfold judgeAfter reset
  rw [gone,open_judge hj]
  unfold openFullJ
  simp only [openPartsJ_eq]
  -- Express the actual reader/state sequence in terms of the prefix.
  generalize h0 : { w with gone := [], ends := false, now := i } = w0
  have hseq : ∀ u, (openPartsFromJ u.f.asked [(x,q)] (false,[]) c u) =
      ((false,[(x,(part q true c u).1)]),(part q true c u).2) := by
    intro u
    rw [openPartsFrom_cons,openPartsFrom_nil]
    simp [notMove,openPartW]
  unfold openSingleStored openSinglePart
  -- Expose only the outer state operations, without evaluating there or part.
  simp only [ReaderT.run,StateT.run,bind,ReaderT.bind,StateT.bind,isOwned,ofD,read,readThe,MonadReaderOf.read,ReaderT.read,
    get,getThe,MonadStateOf.get,liftM,monadLift,MonadLift.monadLift,StateT.get,
    pure,ReaderT.pure,StateT.pure]
  generalize hr : there p false c w0 = result
  obtain ⟨r,s⟩ := result
  simp only [Prod.snd,Prod.fst]
  rw [hseq]
  simp only [Prod.snd,Prod.fst,openBindJ_forM]
  simp only [List.forM,openBindOne_plain plain,bind_assoc,pure_bind]
  simp only [ReaderT.run,StateT.run,bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure]
  simp only [openFinish_no_move]
  rfl

#print axioms openFinish_no_move
#print axioms openBindOne_plain
#print axioms open_single_judge
end Ku.Event.Revised
