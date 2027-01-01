import Ku.EventSwapAfterRead
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def swapOtherTailJ (c : Cx) (old : Nat) (r : Found) (G was : Judge.Got) (gone : List (Nat × Bool)) : J Unit := do
  if arenaTy c.D r.ty then anew
  let turn ← ofD (turns · r.ty)
  bringing [G.v,was.v] (for a in r.at_ do write a (.of turn) r.by_)
  for a in r.at_ do store a G r.ty false (r.at_.length == 1 && a.way.isEmpty)
  if ← ofD (marky · r.ty) then
    for a in r.at_ do match a.loc.mark with
      | none => err "R5 a mark is taken out of what nobody follows"
      | some y =>
        if !(← mine a.loc) then tell fun s => { s with swaps := un s.swaps [a.loc] }
        let was ← pure ((← get).f.marks.find? (·.var == y))
        if let some m := was then
          let m := { m with var := old }
          upd fun f => { f with marks := m :: (if a.way.isEmpty then f.marks.filter (·.var != y) else f.marks) }
        G.marks.forM fun n => renames n y
  gets old was
  cleanJ gone

theorem swapOtherTail_plain {c : Cx} {old : Nat} {r : Found} {G was : Judge.Got} {gone : List (Nat × Bool)}
    (ha : arenaTy c.D r.ty = false) (hm : marky c.D r.ty = false) (w : W) :
    swapOtherTailJ c old r G was gone c w =
      cleanJ gone c (swapBound c r G was w old) := by
  unfold swapOtherTailJ swapBound swapMarked swapStored swapWritten swapWritesJ swapStoresJ
  rw [swapBind_other,swap_marks_plain hm]
  simp only [ha,Bool.false_eq_true,ite_false,bind,ReaderT.bind,StateT.bind,ofD,read,readThe,
    MonadReaderOf.read,ReaderT.read,pure,ReaderT.pure,StateT.pure,hm]
  rfl

def swapWasOtherContJ (r : Found) (F : Judge.Got → J Unit) : J Unit := do
  let mut loans : List Loan := []; let mut codes : List Nat := []
  for a in r.at_ do let (l,k) ← inLoc a.loc; loans := un loans l; codes := un codes k
  if ← ofD (shares · r.ty) then loans := un loans [loan .node true]
  let was ← fit r.ty {v := {has := .full,loans,codes}, young := ← ages r.via}
  F was

theorem swapWasOtherCont_eq (r : Found) (F : Judge.Got → J Unit) :
    swapWasOtherContJ r F = (swapWasOtherActualJ r >>= F) := by
  unfold swapWasOtherContJ swapWasOtherActualJ
  simp only [bind_assoc,judge_bind_ite,pure_bind]

#print axioms swapWasOtherCont_eq
#print axioms swapOtherTail_plain
end Ku.Event.Revised
