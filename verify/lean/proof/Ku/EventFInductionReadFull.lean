import Ku.EventFInductionRead
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

structure FRequirementsRead (B : ScopedBoundary) (pr : Prog) : Prop where
  sites : ControlSites B pr
  begin_ : EventSites B pr .begin_ (BeginSite B pr)
  def_ : EventSites B pr .def_ (DefSite B pr)
  put : Theorems.event pr B.inv .put
  swap : Theorems.event pr B.inv .swap
  fill : EventSites B pr .fill (FillSite B pr)
  look : EventSites B pr .look (LookSite B pr)
  aim : EventSites B pr .aim (AimSite B pr)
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

theorem FRequirementsRead.toPrevious {B : ScopedBoundary} {pr : Prog} (h : FRequirementsRead B pr) : FRequirementsNext B pr where
  sites := h.sites
  begin_ := h.begin_
  def_ := h.def_
  put := h.put
  swap := h.swap
  fill := h.fill
  look := look_name_event h.look
  aim := aim_name_event h.aim
  tag := h.tag
  change := h.change
  check := h.check
  size := h.size
  open_ := h.open_
  call := h.call
  drop := h.drop
  ends := h.ends
  ret := h.ret
  there := h.there
  callStep := h.callStep
  cleanStep := h.cleanStep

theorem f_scoped_run_read {B : ScopedBoundary} {pr : Prog} (h : FRequirementsRead B pr) (fuel : Nat) :
    B.inv.does (Base.run pr fuel) :=
  f_scoped_run_more h.toPrevious fuel

#print axioms FRequirementsRead.toPrevious
#print axioms f_scoped_run_read
end Ku.Event.Revised
