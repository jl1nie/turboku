import Ku.EventMineApart
import Ku.EventMineCheck

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2000000

/-- I checks the destination on the actual event and fact at the
assignment boundary. The dead set is the CFG plan, not a state predicate.
The slot bound is needed even when the environment has no binding. -/
def assignSiteCheck (f : FunI) (m : Fun) (e : Ev) (d : List Nat) (fact : Fact) : Bool :=
  mineCheck f m && (writesSlot e.what).all (fun x => !d.contains x && x < fact.vs.size)

theorem assignSite_checked {c : Cx} {g : Call} {ρ : Env} {st : St}
    {m : Fun} {e : Ev} {d : List Nat} {fact : Fact} {x : Nat}
    (h : assignSiteCheck c.f m e d fact = true) (ht : TypCore c g ρ st)
    (he : e ∈ m.evs) (hx : x ∈ writesSlot e.what) :
    g.mine x = true ∧ x ∉ d ∧ x < fact.vs.size := by
  simp only [assignSiteCheck, Bool.and_eq_true, List.all_eq_true] at h
  have h' := h.2 x hx
  have hd : x ∉ d := by simpa using h'.1
  have hb : x < fact.vs.size := by simpa using h'.2
  rw [ht.mine]
  exact ⟨mineCheck_event h.1 he x (List.mem_append_left _ hx), hd, hb⟩

/-- Only the independently named G/H/I obligations remain. None can
supply an arbitrary destination or an arbitrary instance of Apart.
The arena case still needs H's reset theorem; this is the non-reset
assignment path. -/
structure AssignContracts (c : Cx) (g : Call) (k : Nat) (ρ : Env) (st : St)
    (w : W) (x : Nat) (v : Val) (G : Judge.Got) : Prop where
  entry : ApartEntry c g
  arena : ∀ o, ρ.lookup x = some o → NoLiveArenaAt st o
  oldAside : ρ.lookup x = none → Aside (newVarG g k x) ρ st w.f
  newAside : ρ.lookup x = none → Aside (newVarG g k x) (newEnv ρ st x) (newSt st v) (gets x G c w).2.f
  existingAside : ∀ s, Base.set st ρ x v = .ok (s,ρ) → Aside g ρ s (gets x G c w).2.f

/-- Construct the assignment evidence, rather than assuming it for an
arbitrary intermediate state. The same construction serves def, call,
open and the destination of swap. -/
theorem assign_entry_of_site {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {x : Nat} {v : Val} {G : Judge.Got} {d : List Nat}
    {m : Fun} {e : Ev} (ht : TypCore c g ρ st)
    (he : e ∈ m.evs) (hx : x ∈ writesSlot e.what)
    (check : assignSiteCheck c.f m e d w.f = true)
    (contract : AssignContracts c g k ρ st w x v G) :
    AssignEntrySetup c g k ρ st w x v G d := by
  obtain ⟨mine,dead,bound⟩ := assignSite_checked check ht he hx
  exact ⟨mine,bound,fun _ _ => dead,contract.arena,contract.entry,
    contract.oldAside,contract.newAside,contract.existingAside⟩

theorem assign_checked_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {x : Nat} {v : Val} {G : Judge.Got} {d : List Nat}
    {m : Fun} {e : Ev}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (fit : Fits g.S false g.T v (g.S.ty k x)) (ready : ScalarReady (g.S.ty k x) v)
    (world : g.S.ty k x = handTy c x)
    (said : Said g ρ st v (handTy c x) G.v) (full : G.v.has = .full)
    (he : e ∈ m.evs) (hx : x ∈ writesSlot e.what)
    (check : assignSiteCheck c.f m e d w.f = true)
    (contract : AssignContracts c g k ρ st w x v G)
    (ok : Ok c (gets x G c w).2) :
    Safe (Base.set st ρ x v) fun (s,r) =>
      ∃ g', Grown g g' ∧ s.var r x = .ok v ∧
        AtCore c g' r s (gets x G c w).2.f ∧ Live S g' k r s d :=
  assign_entry_setup_core h live fit ready world said full
    (assign_entry_of_site h.typ he hx check contract) ok

#print axioms assignSite_checked
#print axioms assign_entry_of_site
#print axioms assign_checked_core
end Ku.Event.Revised
