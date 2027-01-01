import Ku.Kept
import Ku.Lend
import Ku.NumLink
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 3000000

def MoreFrame (m : Option Place) (f : Fact) : Prop := f.more = m ∨ f.more = none

theorem tri_insider_more {c : Cx} {m : Option Place} {q : Loan} :
    Tri c (fun w => MoreFrame m w.f) (insider q) fun _ w => MoreFrame m w.f := by
  unfold insider
  refine by_mineB (tri_ite (fun _ => ?_) (fun _ => tri_pure fun _ h => h))
  exact tri_tell (fun s => ⟨fun _ h => h,fun _ h => mem_un.mpr (.inl h),fun _ h => h,fun _ h => h,fun _ h => h, fun _ h => by first | exact h | exact mem_un.mpr (.inl h) | cases h⟩) fun _ h _ => h

end Ku.Event.Revised
