import Ku.EventFInductionChecks
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

structure FRequirementsNext (B : ScopedBoundary) (pr : Prog) : Prop where
  sites : ControlSites B pr
  begin_ : EventSites B pr .begin_ (BeginSite B pr)
  def_ : EventSites B pr .def_ (DefSite B pr)
  put : Theorems.event pr B.inv .put
  swap : Theorems.event pr B.inv .swap
  fill : EventSites B pr .fill (FillSite B pr)
  look : Theorems.event pr B.inv .look
  aim : Theorems.event pr B.inv .aim
  tag : EventSites B pr .tag (TagSite B pr)
  change : EventSites B pr .change (ChangeSite B pr)
  check : EventSites B pr .check (CheckSite B pr)
  size : EventSites B pr .size (SizeSite B pr)
  open_ : Theorems.event pr B.inv .open_
  call : EventSites B pr .call (CallSite B pr)
  drop : EventSites B pr .drop (DropSite B pr)
  ends : EndSites B pr
  ret : EventSites B pr .ret (RetSite B pr)
  there : Theorems.there pr B.inv
  callStep : Theorems.call pr B.inv
  cleanStep : Theorems.clean pr B.inv

theorem FRequirementsNext.toPrevious {B : ScopedBoundary} {pr : Prog} (h : FRequirementsNext B pr) : FRequirements B pr where
  sites := h.sites
  begin_ := h.begin_
  def_ := h.def_
  put := h.put
  swap := h.swap
  fill := h.fill
  look := h.look
  aim := h.aim
  tag := tag_name_event h.tag
  change := change_name_event h.change
  check := check_name_event h.check
  size := size_name_event h.size
  open_ := h.open_
  call := h.call
  drop := h.drop
  ends := h.ends
  ret := h.ret
  there := h.there
  callStep := h.callStep
  cleanStep := h.cleanStep

theorem f_scoped_run_more {B : ScopedBoundary} {pr : Prog} (h : FRequirementsNext B pr) (fuel : Nat) :
    B.inv.does (Base.run pr fuel) :=
  f_scoped_run h.toPrevious fuel

#print axioms FRequirementsNext.toPrevious
#print axioms f_scoped_run_more
end Ku.Event.Revised
