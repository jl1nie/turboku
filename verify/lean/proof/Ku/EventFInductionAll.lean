import Ku.FAim
import Ku.FBegin
import Ku.FCall
import Ku.FChange
import Ku.FCheck
import Ku.FControl
import Ku.FDef
import Ku.FDrop
import Ku.FEnds
import Ku.FFill
import Ku.FLook
import Ku.FOpenTaken
import Ku.FPutSite
import Ku.FRet
import Ku.FSize
import Ku.FSwap
import Ku.FTag
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- All 23 names are now represented by local sites rather than assumed
whole-event results. This is conditional on complete branch coverage
and the named I/G/H contracts, not a closed proof for the compiler. -/
structure FLocalContracts (B : ScopedBoundary) (pr : Prog) : Prop where
  steady : Steady B pr
  runs : ∀ n, B.also (Base.run pr n)
  sites : ControlSites B pr
  begin_ : EventSites B pr .begin_ (BeginSite B pr)
  def_ : EventSites B pr .def_ (DefSite B pr)
  put : EventSites B pr .put (PutSite B pr)
  swap : EventSites B pr .swap (SwapSite B pr)
  fill : EventSites B pr .fill (FillSite B pr)
  look : EventSites B pr .look (LookSite B pr)
  aim : EventSites B pr .aim (AimSite B pr)
  tag : EventSites B pr .tag (TagSite B pr)
  change : EventSites B pr .change (ChangeSite B pr)
  check : EventSites B pr .check (CheckSite B pr)
  size : EventSites B pr .size (SizeSite B pr)
  open_ : EventSites B pr .open_ (OpenSite B pr)
  call : EventSites B pr .call (CallSite B pr)
  drop : EventSites B pr .drop (DropSite B pr)
  ends : EndSites B pr
  ret : EventSites B pr .ret (RetSite B pr)
  there : Theorems.there pr B.inv
  callStep : B.KeepsCall pr
  cleanStep : B.KeepsClean pr

theorem FLocalContracts.event {B : ScopedBoundary} {pr : Prog} (h : FLocalContracts B pr) : ∀ m, B.Keeps pr m := by
  have c := h.steady
  intro m
  exact match m with
  | .join => control_name_event c (m := .join) h.sites rfl
  | .either => control_name_event c (m := .either) h.sites rfl
  | .head => control_name_event c (m := .head) h.sites rfl
  | .out => control_name_event c (m := .out) h.sites rfl
  | .point => control_name_event c (m := .point) h.sites rfl
  | .begin_ => begin_name_event c h.begin_
  | .def_ => def_name_event c h.def_
  | .put => put_name_event c h.put
  | .swap => swap_name_event c h.swap
  | .fill => fill_name_event c h.fill
  | .look => look_name_event c h.look
  | .aim => aim_name_event c h.aim
  | .tag => tag_name_event c h.tag
  | .change => change_name_event c h.change
  | .check => check_name_event c h.check
  | .size => size_name_event c h.size
  | .open_ => open_name_event c h.open_
  | .call => call_name_event c h.call
  | .drop => drop_name_event c h.drop
  | .end_ => end_name_event c (m := .end_) h.ends rfl
  | .turn => end_name_event c (m := .turn) h.ends rfl
  | .fail => end_name_event c (m := .fail) h.ends rfl
  | .ret => ret_name_event c h.ret

/-- Fuel induction is the existing machine induction (`Theorems.run_does`); the invariant here
is the reached-function, mask-aware F interface, not a replacement machine. -/
theorem f_scoped_run_all {B : ScopedBoundary} {pr : Prog} (h : FLocalContracts B pr) : ∀ fuel : Nat,
    B.inv.does (Base.run pr fuel)
  | 0 => fun _ _ _ => trivial
  | n+1 => by
    have ih := f_scoped_run_all h n
    have also := h.runs n
    intro t st hp
    cases t with
    | ev k i ρ =>
      cases hm : Theorems.what pr k i with
      | none => exact absurd hm (h.there k i ρ st hp)
      | some m => exact h.event m _ n ih also k i ρ st hm hp
    | call k args vars => exact h.callStep _ n ih also k args vars st hp
    | clean l => exact (h.cleanStep _ n ih also st).1 l hp
    | vars l ρ => exact (h.cleanStep _ n ih also st).2 l ρ hp

theorem f_scoped_right {B : ScopedBoundary} {pr : Prog} {k : Nat}
    (h : FLocalContracts B pr)
    (entry : ∀ orc, B.inv.Pre (.call k [] []) { objs := pr.globs.map fun v => { val := v }, orc := orc }) :
    Right pr k := by
  intro fuel orc why bad
  have safe := f_scoped_run_all h fuel (.call k [] []) _ (entry orc)
  simp only [Prog.go] at bad
  simp [bad] at safe

#print axioms FLocalContracts.event

#print axioms f_scoped_run_all

#print axioms f_scoped_right

end Ku.Event.Revised
