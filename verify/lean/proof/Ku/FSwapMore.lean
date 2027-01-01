import Ku.FSwap

/-! # Not used yet by `f_scoped_right`: what G, H and I need to give it what it asks for -/

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem swap_marks_plain {c : Cx} {r : Found} {G : Judge.Got} {old : Nat}
    {w : W} (h : marky c.D r.ty = false) :
    swapMarksJ old r G c w = ((),w) := by
  unfold swapMarksJ
  simp only [ofD,bind,ReaderT.bind,StateT.bind,read,readThe,MonadReaderOf.read,ReaderT.read,
    pure,ReaderT.pure,StateT.pure,h,Bool.false_eq_true,ite_false]

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2000000

theorem swap_core_mark_rule_plain {c : Cx} {g : Call} {ρ : Env} {st : St}
    {w : W} {old : Nat} {r : Found} {G was : Judge.Got} {u : Val}
    (h : marky c.D r.ty = false) :
    SwapCoreMarkRule c g ρ st w old r G was u := by
  intro at_ hn said _
  rw [swap_marks_plain h]
  exact ⟨at_,hn,said⟩

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 3000000

theorem swapRename_core_plain {c : Cx} {g : Call} {ρ : Env} {st : St}
    {w : W} {y old : Nat} {was : Judge.Got}
    (h : was.marks.contains y = false) :
    SwapRenameCoreRule c g ρ st w y old was := by
  intro at_ more
  unfold swapWholeRenameJ
  simp only [h,Bool.false_eq_true,ite_false]
  exact ⟨at_,more⟩

end Ku.Event.Revised
