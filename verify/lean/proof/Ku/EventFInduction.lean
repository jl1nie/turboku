import Ku.EventPastMask
import Ku.EventPastEnds
import Ku.EventPastDrop
import Ku.EventPastRet
import Ku.EventPastBegin
import Ku.EventScopeCall
import Ku.EventPastHead
import Ku.EventPastOut
import Ku.EventPastPoint
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000

/-- F uses the same masked boundary at every reachable event. G/H supply
the other Todo interfaces separately. Scope is a checked overapproximation
of functions reachable from the entry, not all library functions. -/
structure ScopedBoundary where
  M : MaskForm
  scope : List Nat
  other : Theorems.Inv

def ScopedBoundary.inv (B : ScopedBoundary) : Theorems.Inv where
  Pre := fun todo st => match todo with
    | .ev k i ρ => k ∈ B.scope ∧ B.M.corePre k i ρ st
    | t => B.other.Pre t st
  Post := fun todo st v s => match todo with
    | .ev k i ρ => B.M.corePost k i ρ st v s
    | t => B.other.Post t st v s

/-- The actual Judge edge, not the next-state result, provides the fact
weakening. The smaller-fuel induction hypothesis supplies execution. -/
theorem scoped_mask_edge {B : ScopedBoundary} {rest : Rest} {k i : Nat} {w : W}
    {g : Call} {ρ : Env} (ih : B.inv.does rest) (scope : k ∈ B.scope)
    (facts : MaskEdgeFacts B.M k i w) : MaskCoreEdgeRule B.M rest k i w g ρ := by
  intro g' s t f grown actual ⟨h,live,fresh⟩
  obtain ⟨size,weak,full⟩ := facts t f actual
  have ready : MaskedCore (B.M.cx k) g' ρ s (B.M.F k t) (B.M.pending k t) := by
    cases hm : B.M.pending k t with
    | none =>
      rw [hm] at h weak full
      exact masked_core_has (f' := B.M.F k t) h weak size full
    | some x =>
      rw [hm] at h weak full
      exact masked_core_has (f' := B.M.F k t) h weak size full
  have hready : LiveMaskedCore B.M.S (B.M.cx k) g' k ρ s (B.M.F k t) (B.M.pending k t) (B.M.dead k t) :=
    ⟨ready,live,fresh⟩
  have hp : B.inv.Pre (.ev k t ρ) s := ⟨scope,g',hready⟩
  have hh := ih (.ev k t ρ) s hp
  unfold Safe
  split at hh <;> simp_all
  exact B.M.ret grown (hh g' hready)

/-- Ordinary events can only use ordinary successor boundaries. A pending
edge must instead use the masked new/fill branch. -/
theorem scoped_core_edge {B : ScopedBoundary} {rest : Rest} {k i : Nat} {w : W}
    {g : Call} {ρ : Env} (ih : B.inv.does rest) (scope : k ∈ B.scope)
    (facts : MaskEdgeFacts B.M k i w)
    (plan : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none) :
    CoreEdgeRule B.M.toForm rest k i w g ρ := by
  intro g' s t f grown actual h live
  apply scoped_mask_edge ih scope facts g' s t f grown actual
  rw [plan t f actual]
  exact ⟨h,live,fun _ h => by cases h⟩

def plainControl : Do → Bool
  | .join | .either | .head | .out | .point => true
  | _ => false

/-- Actual machine row and actual Judge row, with I's local checks.
No hypothesis claiming the operational safety of this entire event. -/
structure ControlSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  control : plainControl e.what = true
  matching : ((B.M.cx k).f.evs.getD i default).what = e.what
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  ok : Ok (B.M.cx k) ((cleanJ e.gone (B.M.cx k)) (reset w i)).2
  clean : CoreCleanRule B.M.S (B.M.cx k) k rest g ρ st (reset w i) e.gone (B.M.dead k i)
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : CoreGuardRule (B.M.cx k) ρ e (judgeAfter (B.M.cx k) i w).f
  selected : CoreSelectedRule (B.M.cx k) i w ρ e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem control_event_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : B.inv.does rest) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : ControlSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge := scoped_core_edge ih scope site.facts site.next (g := g) (ρ := ρ)
  have hc := site.control
  cases hw : site.e.what <;> simp [plainControl,hw] at hc
  case join =>
    exact event_join_core site.hf site.he hw (site.matching.trans hw) site.gone ha h.2.1
      site.ok site.clean site.dead site.guard site.selected edge
  case either =>
    exact event_either_core site.hf site.he hw (site.matching.trans hw) site.gone ha h.2.1
      site.ok site.clean site.dead site.guard site.selected edge
  case head =>
    exact event_head_core site.hf site.he hw (site.matching.trans hw) site.gone ha h.2.1
      site.ok site.clean site.dead site.guard site.selected edge
  case out =>
    exact event_out_core site.hf site.he hw (site.matching.trans hw) site.gone ha h.2.1
      site.ok site.clean site.dead site.guard site.selected edge
  case point =>
    exact event_point_core site.hf site.he hw (site.matching.trans hw) site.gone ha h.2.1
      site.ok site.clean site.dead site.guard site.selected edge

/-- The five control events are routed through their verified local
bodies. I/G/H provide individual site checks, not the final Safe result. -/
def controlName : Theorems.Name → Bool
  | .join | .either | .head | .out | .point => true
  | _ => false

def ControlSites (B : ScopedBoundary) (pr : Prog) : Prop :=
  ∀ rest, B.inv.does rest → ∀ k i ρ st g m,
    k ∈ B.scope → Theorems.what pr k i = some m → controlName m = true →
    LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i) →
    ∃ w, Nonempty (ControlSite B pr rest k i ρ st g w)

theorem control_name_event {B : ScopedBoundary} {pr : Prog}
    (sites : ControlSites B pr) {m : Theorems.Name} (control : controlName m = true) :
    Theorems.event pr B.inv m := by
  intro rest n ih k i ρ st hm pre
  obtain ⟨scope,g,h⟩ := pre
  have safeFor : ∀ g, LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i)
      (B.M.pending k i) (B.M.dead k i) →
      Safe (step pr rest n (.ev k i ρ) st) (fun (v,s) => B.M.Ret k g v s) := by
    intro g h
    obtain ⟨w,⟨site⟩⟩ := sites rest ih k i ρ st g m scope hm control h
    exact control_event_induction ih scope h site
  cases hs : step pr rest n (.ev k i ρ) st with
  | bad bad =>
    have hf := safeFor g h
    rw [hs] at hf
    exact hf
  | stop => trivial
  | ok out =>
    obtain ⟨v,s⟩ := out
    intro g h
    have hf := safeFor g h
    rw [hs] at hf
    exact hf

def endName : Theorems.Name → Bool
  | .end_ | .turn | .fail => true
  | _ => false

structure EndSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  l : List Nat
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  matching : (e.what = .end_ l ∧ ((B.M.cx k).f.evs.getD i default).what = .end_ l) ∨
    (e.what = .turn l ∧ ((B.M.cx k).f.evs.getD i default).what = .turn l) ∨
    (e.what = .fail l ∧ ((B.M.cx k).f.evs.getD i default).what = .fail l)
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  ok : Ok (B.M.cx k) ((cleanJ e.gone (B.M.cx k)) (reset w i)).2
  okEnd : Ok (B.M.cx k) (judgeAfter (B.M.cx k) i w)
  clean : CoreCleanRule B.M.S (B.M.cx k) k rest g ρ st (reset w i) e.gone (B.M.dead k i)
  rules : ∀ g' v s, Grown g g' → rest (.vars e.gone ρ) st = .ok (v,s) → AtCore (B.M.cx k) g' ρ s ((cleanJ e.gone (B.M.cx k)) (reset w i)).2.f → Live B.M.S g' k ρ s (B.M.dead k i) →
    EndRules (B.M.cx k) g' ρ l s ((cleanJ e.gone (B.M.cx k)) (reset w i)).2
  local_ : ∀ g', Grown g g' → EndLocal g' ρ l
  dead : DeadEdges B.M.toForm k e (B.M.dead k i ++ l)
  guard : CoreGuardRule (B.M.cx k) ρ e (judgeAfter (B.M.cx k) i w).f
  selected : CoreSelectedRule (B.M.cx k) i w ρ e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem end_event_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : B.inv.does rest) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : EndSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge := scoped_core_edge ih scope site.facts site.next (g := g) (ρ := ρ)
  exact event_ends_core site.hf site.he site.matching site.gone ha h.2.1 site.ok site.okEnd
    site.clean site.rules site.local_ site.dead site.guard site.selected edge

def EndSites (B : ScopedBoundary) (pr : Prog) : Prop :=
  ∀ rest, B.inv.does rest → ∀ k i ρ st g m,
    k ∈ B.scope → Theorems.what pr k i = some m → endName m = true →
    LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i) →
    ∃ w, Nonempty (EndSite B pr rest k i ρ st g w)

theorem end_name_event {B : ScopedBoundary} {pr : Prog}
    (sites : EndSites B pr) {m : Theorems.Name} (end_ : endName m = true) :
    Theorems.event pr B.inv m := by
  intro rest n ih k i ρ st hm pre
  obtain ⟨scope,g,h⟩ := pre
  have safeFor : ∀ g, LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i)
      (B.M.pending k i) (B.M.dead k i) →
      Safe (step pr rest n (.ev k i ρ) st) (fun (v,s) => B.M.Ret k g v s) := by
    intro g h
    obtain ⟨w,⟨site⟩⟩ := sites rest ih k i ρ st g m scope hm end_ h
    exact end_event_induction ih scope h site
  cases hs : step pr rest n (.ev k i ρ) st with
  | bad bad =>
    have hf := safeFor g h
    rw [hs] at hf
    exact hf
  | stop => trivial
  | ok out =>
    obtain ⟨v,s⟩ := out
    intro g h
    have hf := safeFor g h
    rw [hs] at hf
    exact hf

/-- A local theorem with named premises is lifted to Theorems.event.
This adapter handles all initial worlds separately and only wraps the
actual machine result; it does not assume the resulting Ret. -/
def EventSites (B : ScopedBoundary) (pr : Prog) (m : Theorems.Name)
    (Site : Rest → Nat → Nat → Env → St → Call → W → Type) : Prop :=
  ∀ rest, B.inv.does rest → ∀ k i ρ st g,
    k ∈ B.scope → Theorems.what pr k i = some m →
    LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i) →
    ∃ w, Nonempty (Site rest k i ρ st g w)

theorem site_name_event {B : ScopedBoundary} {pr : Prog} {m : Theorems.Name}
    {Site : Rest → Nat → Nat → Env → St → Call → W → Type}
    (sites : EventSites B pr m Site)
    (local_ : ∀ rest n k i ρ st g w, B.inv.does rest → k ∈ B.scope →
      LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i) →
      Site rest k i ρ st g w →
      Safe (step pr rest n (.ev k i ρ) st) (fun (v,s) => B.M.Ret k g v s)) :
    Theorems.event pr B.inv m := by
  intro rest n ih k i ρ st hm pre
  obtain ⟨scope,g,h⟩ := pre
  have safeFor : ∀ g, LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i)
      (B.M.pending k i) (B.M.dead k i) →
      Safe (step pr rest n (.ev k i ρ) st) (fun (v,s) => B.M.Ret k g v s) := by
    intro g h
    obtain ⟨w,⟨site⟩⟩ := sites rest ih k i ρ st g scope hm h
    exact local_ rest n k i ρ st g w ih scope h site
  cases hs : step pr rest n (.ev k i ρ) st with
  | bad bad =>
    have hf := safeFor g h
    rw [hs] at hf
    exact hf
  | stop => trivial
  | ok out =>
    obtain ⟨v,s⟩ := out
    intro g h
    have hf := safeFor g h
    rw [hs] at hf
    exact hf

structure DropSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  x : Nat
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .drop x
  hjNode : ((B.M.cx k).f.evs.getD i default).what = .drop x
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  ok : Ok (B.M.cx k) ((Ku.Judge.clean x true (B.M.cx k)) (reset w i)).2
  hj : Ok (B.M.cx k) ((cleanJ e.gone (B.M.cx k)) ((Ku.Judge.clean x true (B.M.cx k)) (reset w i)).2).2
  one : DropCoreRule B.M.S (B.M.cx k) k rest g ρ st (reset w i) x (B.M.dead k i)
  clean : ∀ g' s, CoreCleanRule B.M.S (B.M.cx k) k rest g' ρ s ((Ku.Judge.clean x true (B.M.cx k)) (reset w i)).2 e.gone (B.M.dead k i)
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : CoreGuardRule (B.M.cx k) ρ e (judgeAfter (B.M.cx k) i w).f
  selected : CoreSelectedRule (B.M.cx k) i w ρ e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem drop_name_event {B : ScopedBoundary} {pr : Prog}
    (sites : EventSites B pr .drop (DropSite B pr)) : Theorems.event pr B.inv .drop := by
  apply site_name_event sites
  intro rest n k i ρ st g w ih scope h site
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge := scoped_core_edge ih scope site.facts site.next (g := g) (ρ := ρ)
  exact event_drop_core (w := w) (w0 := reset w i) site.hf site.he site.hw ha h.2.1 rfl rfl site.hjNode site.gone
    site.ok site.hj site.one site.clean site.dead site.guard site.selected edge

structure RetSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  x : Option Nat
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .ret x
  hj : ((B.M.cx k).f.evs.getD i default).what = .ret x
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  handRule : ∀ y, x = some y → RetHandRule pr k (B.M.cx k) g ρ st (reset w i) y
  okClean : Ok (B.M.cx k) (retCleanW (B.M.cx k) (reset w i) x e.gone)
  okTail : Ok (B.M.cx k) (judgeAfter (B.M.cx k) i w)
  clean : ∀ v s, retHand pr k ρ st x = .ok (v,s) → RetCoreCleanRule B.M.S (B.M.cx k) k rest g ρ s (reset w i) x e.gone v (B.M.dead k i)
  post : ∀ g' v s0 z s, Grown g g' → retHand pr k ρ st x = .ok (v,s0) → rest (.vars e.gone ρ) s0 = .ok (z,s) → RetCoreFrameRule B.M.toForm k g' ρ s (reset w i) x e.gone fn.mine (B.M.dead k i) v

theorem ret_name_event {B : ScopedBoundary} {pr : Prog}
    (sites : EventSites B pr .ret (RetSite B pr)) : Theorems.event pr B.inv .ret := by
  apply site_name_event sites
  intro rest n k i ρ st g w ih scope h site
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  exact event_ret_core site.hf site.he site.hw site.hj site.gone ha h.2.1
    site.handRule site.okClean site.okTail site.clean site.post

structure BeginSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  v : Val
  x : Nat
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .begin_ x v
  hj : ((B.M.cx k).f.evs.getD i default).what = .begin_ x v
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  init : v = beginValue g.S.D (g.S.ty k x)
  zeroCheck : (Mean.hasArray g.S.D (g.S.ty k x) && !Mean.unmade g.S.D Defs.deep (g.S.ty k x)) = true → zeroReady g.S.D Defs.deep (g.S.ty k x) = true
  world : g.S.ty k x = handTy (B.M.cx k) x
  mine : g.mine x = true
  hx : x < w.f.vs.size
  outs : NoVarOuts w.f
  oldAside : Aside (newVarG g k x) ρ st w.f
  ok : Ok (B.M.cx k) ((beginJ x v (B.M.cx k)) (reset w i)).2
  aside : Aside (newVarG g k x) (newEnv ρ st x) (newSt st v) ((beginJ x v (B.M.cx k)) (reset w i)).2.f
  okClean : Ok (B.M.cx k) ((cleanJ e.gone (B.M.cx k)) ((beginJ x v (B.M.cx k)) (reset w i)).2).2
  clean : CoreCleanRule B.M.S (B.M.cx k) k rest (newVarG g k x) (newEnv ρ st x) (newSt st v)
        ((beginJ x v (B.M.cx k)) (reset w i)).2 e.gone ((B.M.dead k i).filter (· != x))
  dead : DeadEdges B.M.toForm k e ((B.M.dead k i).filter (· != x))
  guard : CoreGuardRule (B.M.cx k) (newEnv ρ st x) e (judgeAfter (B.M.cx k) i w).f
  selected : CoreSelectedRule (B.M.cx k) i w (newEnv ρ st x) e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem begin_name_event {B : ScopedBoundary} {pr : Prog}
    (sites : EventSites B pr .begin_ (BeginSite B pr)) : Theorems.event pr B.inv .begin_ := by
  apply site_name_event sites
  intro rest n k i ρ st g w ih scope h site
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge := scoped_core_edge ih scope site.facts site.next (g := g) (ρ := newEnv ρ st site.x)
  exact event_begin_core site.hf site.he site.hw site.hj site.gone ha h.2.1
    site.init site.zeroCheck site.world site.mine site.hx site.outs site.oldAside site.ok site.aside
    site.okClean site.clean site.dead site.guard site.selected edge

structure CallSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  r : Nat
  f : Who
  args : List Nat
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .call r f args
  hj : ((B.M.cx k).f.evs.getD i default).what = .call r f args
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  world : g.S.ty k r = handTy (B.M.cx k) r
  okArgs : Ok (B.M.cx k) (argsRun (B.M.cx k) args (reset w i)).2
  argRules : ArgsLiveRules (B.M.cx k) g ρ (pr.solo k) args st (reset w i) []
  whoType : WhoReady (B.M.cx k) (argsRun (B.M.cx k) args (reset w i)).2 f
  callRule : ScopedCallCoreRule B.scope B.M.S (B.M.cx k) g k ρ st (reset w i) rest (pr.solo k) f args r (B.M.dead k i)
  scopeCheck : whoScopeCheck B.scope (argsRun (B.M.cx k) args (reset w i)).2 f = true
  frame : ∀ vs s j vars, args.foldlM (argE (pr.solo k) ρ) ([],st) = .ok (vs,s) →
        whoE s ρ f = .ok (j,vars) → CallFrameRule rest g ρ s j vs vars
  assign : ∀ g' vs s0 j vars v s, Grown g g' →
        args.foldlM (argE (pr.solo k) ρ) ([],st) = .ok (vs,s0) →
        whoE s0 ρ f = .ok (j,vars) → rest (.call j vs vars) s0 = .ok (v,s) →
        AtCore (B.M.cx k) g' ρ s (callCleared (B.M.cx k) (reset w i) f args).f →
        Live B.M.S g' k ρ s (B.M.dead k i) → Called (B.M.cx k) g' ρ s (reset w i) f args r v →
        AssignAfterContracts (B.M.cx k) g' k ρ s (callCleared (B.M.cx k) (reset w i) f args) r v
          (callG (B.M.cx k) (reset w i) f args)
  check : assignSiteCheck (B.M.cx k).f fn e (B.M.dead k i)
        (callCleared (B.M.cx k) (reset w i) f args).f = true ∧
        arenaNamesCheck (callCleared (B.M.cx k) (reset w i) f args).f = true
  ready : ∀ g' vs s0 j vars v s, Grown g g' →
        args.foldlM (argE (pr.solo k) ρ) ([],st) = .ok (vs,s0) →
        whoE s0 ρ f = .ok (j,vars) → rest (.call j vs vars) s0 = .ok (v,s) →
        AtCore (B.M.cx k) g' ρ s (callCleared (B.M.cx k) (reset w i) f args).f →
        Live B.M.S g' k ρ s (B.M.dead k i) → Called (B.M.cx k) g' ρ s (reset w i) f args r v →
        ScalarReady (g'.S.ty k r) v
  okGets : callComes (B.M.cx k) (reset w i) f args = true → Ok (B.M.cx k) (callStored (B.M.cx k) (reset w i) f args r)
  okClean : callComes (B.M.cx k) (reset w i) f args = true →
        Ok (B.M.cx k) (cleanJ e.gone (B.M.cx k) (callStored (B.M.cx k) (reset w i) f args r)).2
  clean : ∀ g' s ρ', CoreCleanRule B.M.S (B.M.cx k) k rest g' ρ' s
        (callStored (B.M.cx k) (reset w i) f args r) e.gone (B.M.dead k i)
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : ∀ ρ', CoreGuardRule (B.M.cx k) ρ' e (judgeAfter (B.M.cx k) i w).f
  selected : ∀ ρ', CoreSelectedRule (B.M.cx k) i w ρ' e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem call_name_event {B : ScopedBoundary} {pr : Prog}
    (sites : EventSites B pr .call (CallSite B pr)) : Theorems.event pr B.inv .call := by
  apply site_name_event sites
  intro rest n k i ρ st g w ih scope h site
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge : ∀ ρ', CoreEdgeRule B.M.toForm rest k i w g ρ' :=
    fun _ => scoped_core_edge ih scope site.facts site.next
  exact event_call_scoped_core site.hf site.he site.hw site.hj site.gone ha h.2.1
    site.world site.okArgs site.argRules site.whoType site.callRule site.scopeCheck site.frame
    site.assign site.check site.ready site.okGets site.okClean site.clean site.dead
    site.guard site.selected edge

/-- F assembly has separate obligations for every remaining name. This
is a conditional induction, not a claim that those 11 cases are proved.
G/H give call and cleanup steps and I rules out missing event indices. -/
structure RemainingF (B : ScopedBoundary) (pr : Prog) : Prop where
  sites : ControlSites B pr
  begin_ : EventSites B pr .begin_ (BeginSite B pr)
  def_ : Theorems.event pr B.inv .def_
  put : Theorems.event pr B.inv .put
  swap : Theorems.event pr B.inv .swap
  fill : Theorems.event pr B.inv .fill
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

theorem scoped_parts {B : ScopedBoundary} {pr : Prog} (h : RemainingF B pr) :
    Theorems.Parts pr B.inv := by
  refine ⟨?_,h.there,h.callStep,h.cleanStep⟩
  intro m
  exact match m with
  | .join => control_name_event (m := .join) h.sites rfl
  | .either => control_name_event (m := .either) h.sites rfl
  | .head => control_name_event (m := .head) h.sites rfl
  | .out => control_name_event (m := .out) h.sites rfl
  | .point => control_name_event (m := .point) h.sites rfl
  | .begin_ => begin_name_event h.begin_
  | .def_ => h.def_
  | .put => h.put
  | .swap => h.swap
  | .fill => h.fill
  | .look => h.look
  | .aim => h.aim
  | .tag => h.tag
  | .change => h.change
  | .check => h.check
  | .size => h.size
  | .open_ => h.open_
  | .call => call_name_event h.call
  | .drop => drop_name_event h.drop
  | .end_ => end_name_event (m := .end_) h.ends rfl
  | .turn => end_name_event (m := .turn) h.ends rfl
  | .fail => end_name_event (m := .fail) h.ends rfl
  | .ret => ret_name_event h.ret

/-- Fuel induction is the existing machine induction; the invariant here
is the reached-function, mask-aware F interface, not a replacement machine. -/
theorem scoped_run_does {B : ScopedBoundary} {pr : Prog} (h : RemainingF B pr) (fuel : Nat) :
    B.inv.does (Base.run pr fuel) :=
  Theorems.run_does (scoped_parts h) fuel

#print axioms call_name_event
#print axioms begin_name_event
#print axioms site_name_event
#print axioms drop_name_event
#print axioms ret_name_event
#print axioms end_event_induction
#print axioms end_name_event
#print axioms control_name_event
#print axioms scoped_parts
#print axioms scoped_run_does
#print axioms scoped_mask_edge
#print axioms scoped_core_edge
#print axioms control_event_induction
end Ku.Event.Revised
