import Ku.EventFInductionFill
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- Replaces whole-event premises for def and fill by the individual
ordinary/closure/mark/new and nested/pending branch contracts.
The remaining whole-event conditions are visibly listed below. -/
structure FRequirements (B : ScopedBoundary) (pr : Prog) : Prop where
  sites : ControlSites B pr
  begin_ : EventSites B pr .begin_ (BeginSite B pr)
  def_ : EventSites B pr .def_ (DefSite B pr)
  put : Theorems.event pr B.inv .put
  swap : Theorems.event pr B.inv .swap
  fill : EventSites B pr .fill (FillSite B pr)
  look : Theorems.event pr B.inv .look
  aim : Theorems.event pr B.inv .aim
  tag : Theorems.event pr B.inv .tag
  change : Theorems.event pr B.inv .change
  check : Theorems.event pr B.inv .check
  size : Theorems.event pr B.inv .size
  open_ : Theorems.event pr B.inv .open_
  call : EventSites B pr .call (CallSite B pr)
  drop : EventSites B pr .drop (DropSite B pr)
  ends : EndSites B pr
  ret : EventSites B pr .ret (RetSite B pr)
  there : Theorems.there pr B.inv
  callStep : Theorems.call pr B.inv
  cleanStep : Theorems.clean pr B.inv

theorem FRequirements.toRemaining {B : ScopedBoundary} {pr : Prog} (h : FRequirements B pr) : RemainingF B pr where
  sites := h.sites
  begin_ := h.begin_
  def_ := def_name_event h.def_
  put := h.put
  swap := h.swap
  fill := fill_name_event h.fill
  look := h.look
  aim := h.aim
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

theorem f_scoped_run {B : ScopedBoundary} {pr : Prog} (h : FRequirements B pr) (fuel : Nat) :
    B.inv.does (Base.run pr fuel) :=
  scoped_run_does h.toRemaining fuel

#print axioms FRequirements.toRemaining
#print axioms f_scoped_run
end Ku.Event.Revised
