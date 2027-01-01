import Ku.EventFInductionWrite
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- All 23 names are now represented by local sites rather than assumed
whole-event results. This is conditional on complete branch coverage
and the named I/G/H contracts, not a closed proof for the compiler. -/
structure FLocalContracts (B : ScopedBoundary) (pr : Prog) : Prop where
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
  callStep : Theorems.call pr B.inv
  cleanStep : Theorems.clean pr B.inv

theorem FLocalContracts.toPrevious {B : ScopedBoundary} {pr : Prog} (h : FLocalContracts B pr) : FRequirementsRead B pr where
  sites := h.sites
  begin_ := h.begin_
  def_ := h.def_
  put := put_name_event h.put
  swap := swap_name_event h.swap
  fill := h.fill
  look := h.look
  aim := h.aim
  tag := h.tag
  change := h.change
  check := h.check
  size := h.size
  open_ := open_name_event h.open_
  call := h.call
  drop := h.drop
  ends := h.ends
  ret := h.ret
  there := h.there
  callStep := h.callStep
  cleanStep := h.cleanStep

theorem f_scoped_run_all {B : ScopedBoundary} {pr : Prog} (h : FLocalContracts B pr) (fuel : Nat) :
    B.inv.does (Base.run pr fuel) :=
  f_scoped_run_read h.toPrevious fuel

theorem f_scoped_right {B : ScopedBoundary} {pr : Prog} {k : Nat}
    (h : FLocalContracts B pr)
    (entry : ∀ orc, B.inv.Pre (.call k [] []) { objs := pr.globs.map fun v => { val := v }, orc := orc }) :
    Right pr k := by
  intro fuel orc why bad
  have safe := f_scoped_run_all h fuel (.call k [] []) _ (entry orc)
  simp only [Prog.go] at bad
  simp [bad] at safe

#print axioms FLocalContracts.toPrevious
#print axioms f_scoped_run_all
#print axioms f_scoped_right
end Ku.Event.Revised
