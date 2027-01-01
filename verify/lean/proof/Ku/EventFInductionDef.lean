import Ku.EventFInduction
import Ku.EventPastDefClosureEvent
import Ku.EventPastDefMark
import Ku.EventAssignSites
import Ku.EventPastNew
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 3000000

structure OrdinaryDefSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  x : Nat
  how : Make
  ps : List Part
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .def_ x how ps
  hj : ((B.M.cx k).f.evs.getD i default).what = .def_ x how ps
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  ordinary : defOrdinary how
  world : g.S.ty k x = handTy (B.M.cx k) x
  metaReady : metadataRaw (B.M.cx k) x ps
        (defPartsJ ((B.M.cx k).f.evs.getD i default).extra (defPtr (B.M.cx k) x) ps (B.M.cx k) (reset w i)).2 = false
  shape : Shape.make B.M.S k (B.M.S.ty k x) how ps = true
  rules : DeadCorePartsRules B.M.S (B.M.cx k) k ((B.M.cx k).f.evs.getD i default).extra
        (defPtr (B.M.cx k) x) ρ (B.M.dead k i) ps (makeTypes B.M.S (B.M.S.ty k x) how ps) (reset w i) []
  okParts : PartsOk (B.M.cx k) ((B.M.cx k).f.evs.getD i default).extra (defPtr (B.M.cx k) x) ps (reset w i)
  prepare : let p := defPrepare (B.M.cx k) x ((B.M.cx k).f.evs.getD i default).extra ps (B.M.cx k) (reset w i)
        Ok (B.M.cx k) p.2
  scalarSource : ScalarDefSource g ρ (g.S.ty k x) how ps
  assign : ∀ g' vs v s, Grown g g' → makes st ρ ps = .ok (vs,s) → built s ρ how vs = .ok v →
        let p := defPrepare (B.M.cx k) x ((B.M.cx k).f.evs.getD i default).extra ps (B.M.cx k) (reset w i)
        AtCore (B.M.cx k) g' ρ s p.2.f → Live B.M.S g' k ρ s (B.M.dead k i) →
        AssignAfterContracts (B.M.cx k) g' k ρ s p.2 x v p.1
  check : let p := defPrepare (B.M.cx k) x ((B.M.cx k).f.evs.getD i default).extra ps (B.M.cx k) (reset w i)
        assignSiteCheck (B.M.cx k).f fn e (B.M.dead k i) p.2.f = true ∧ arenaNamesCheck p.2.f = true
  okGets : let p := defPrepare (B.M.cx k) x ((B.M.cx k).f.evs.getD i default).extra ps (B.M.cx k) (reset w i)
        Ok (B.M.cx k) (gets x p.1 (B.M.cx k) p.2).2
  numbers : ∀ vs s v s' ρ', makes st ρ ps = .ok (vs,s) → built s ρ how vs = .ok v →
        Base.set s ρ x v = .ok (s',ρ') →
        let p := defPrepare (B.M.cx k) x ((B.M.cx k).f.evs.getD i default).extra ps (B.M.cx k) (reset w i)
        ∃ ν, numOf ρ' s' ν ∧ Num.Holds (defTail (B.M.cx k) x how ps w.f.nums (B.M.cx k) (gets x p.1 (B.M.cx k) p.2).2).2.f.nums ν
  okClean : let p := defPrepare (B.M.cx k) x ((B.M.cx k).f.evs.getD i default).extra ps (B.M.cx k) (reset w i)
        let tail := (defTail (B.M.cx k) x how ps w.f.nums (B.M.cx k) (gets x p.1 (B.M.cx k) p.2).2).2
        Ok (B.M.cx k) (cleanJ e.gone (B.M.cx k) tail).2
  clean : ∀ g' s ρ', let p := defPrepare (B.M.cx k) x ((B.M.cx k).f.evs.getD i default).extra ps (B.M.cx k) (reset w i)
        let tail := (defTail (B.M.cx k) x how ps w.f.nums (B.M.cx k) (gets x p.1 (B.M.cx k) p.2).2).2
        CoreCleanRule B.M.S (B.M.cx k) k rest g' ρ' s tail e.gone (B.M.dead k i)
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : ∀ ρ', CoreGuardRule (B.M.cx k) ρ' e (judgeAfter (B.M.cx k) i w).f
  selected : ∀ ρ', CoreSelectedRule (B.M.cx k) i w ρ' e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem ordinaryDef_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : OrdinaryDefSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge : ∀ ρ', CoreEdgeRule B.M.toForm rest k i w g ρ' :=
    fun _ => scoped_core_edge ih ent scope site.facts site.next
  exact event_def_ordinary_checked_core site.hf site.he site.hw site.hj site.gone site.ordinary ha h.2.1 site.world site.metaReady site.shape site.rules site.okParts site.prepare site.scalarSource site.assign site.check site.okGets site.numbers site.okClean site.clean site.dead site.guard site.selected edge

structure ClosureDefSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  x : Nat
  j : Nat
  xs : List Nat
  p : List Ty
  r : Ty
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .def_ x (.clo j xs) []
  hj : ((B.M.cx k).f.evs.getD i default).what = .def_ x (.clo j xs) []
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  world : g.S.ty k x = handTy (B.M.cx k) x
  dest : g.S.ty k x = .clo p r
  params : B.M.S.params j = p
  ret : B.M.S.ret j = r
  types : ∀ y ∈ xs, B.M.S.ty k y = B.M.S.ty j y
  okPrep : Ok (B.M.cx k) (closurePrepare j xs (B.M.cx k) (reset w i)).2
  assign : let z := closurePrepare j xs (B.M.cx k) (reset w i)
        AssignDeadRule (B.M.cx k) g k ρ st z.2 x (closureVal ρ j xs) z.1 (B.M.dead k i)
  okGets : Ok (B.M.cx k) (closureMid (B.M.cx k) x j xs (reset w i))
  okClean : Ok (B.M.cx k) (cleanJ e.gone (B.M.cx k) (closureMid (B.M.cx k) x j xs (reset w i))).2
  clean : ∀ g' s ρ', CoreCleanRule B.M.S (B.M.cx k) k rest g' ρ' s
        (closureMid (B.M.cx k) x j xs (reset w i)) e.gone (B.M.dead k i)
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : ∀ ρ', CoreGuardRule (B.M.cx k) ρ' e (judgeAfter (B.M.cx k) i w).f
  selected : ∀ ρ', CoreSelectedRule (B.M.cx k) i w ρ' e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem closureDef_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : ClosureDefSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge : ∀ ρ', CoreEdgeRule B.M.toForm rest k i w g ρ' :=
    fun _ => scoped_core_edge ih ent scope site.facts site.next
  exact event_def_closure_core site.hf site.he site.hw site.hj site.gone ha h.2.1 site.world site.dest site.params site.ret site.types site.okPrep site.assign site.okGets site.okClean site.clean site.dead site.guard site.selected edge

structure MarkDefSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  x : Nat
  j : Nat
  t : Nat
  si : Nat
  ps : List Part
  ts : List Ty
  args : List Ty
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .def_ x (.mark j t) ps
  hj : ((B.M.cx k).f.evs.getD i default).what = .def_ x (.mark j t) ps
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  world : g.S.ty k x = handTy (B.M.cx k) x
  dest : g.S.ty k x = .struct si args
  markTy : (Mean.isMark g.S.D (.struct si args)).isSome = true
  rules : DeadCorePartsRules B.M.S (B.M.cx k) k ((B.M.cx k).f.evs.getD i default).extra
        (defPtr (B.M.cx k) x) ρ (B.M.dead k i) ps ts (reset w i) []
  okParts : PartsOk (B.M.cx k) ((B.M.cx k).f.evs.getD i default).extra (defPtr (B.M.cx k) x) ps (reset w i)
  assign : ∀ g' vs s v, Grown g g' → makes st ρ ps = .ok (vs,s) → built s ρ (.mark j t) vs = .ok v →
        let mid := defPartsJ ((B.M.cx k).f.evs.getD i default).extra (defPtr (B.M.cx k) x) ps (B.M.cx k) (reset w i)
        let G := markDefGot mid.1 mid.2
        let after := (gets x G (B.M.cx k) mid.2).2
        AtCore (B.M.cx k) g' ρ s mid.2.f → Live B.M.S g' k ρ s (B.M.dead k i) →
        AssignMarksRule (B.M.cx k) g' k ρ s mid.2 x v G (B.M.dead k i) (markDefList (B.M.cx k) x t mid.1 mid.2 after)
  okGets : let mid := defPartsJ ((B.M.cx k).f.evs.getD i default).extra (defPtr (B.M.cx k) x) ps (B.M.cx k) (reset w i)
        Ok (B.M.cx k) (gets x (markDefGot mid.1 mid.2) (B.M.cx k) mid.2).2
  okClean : Ok (B.M.cx k) (cleanJ e.gone (B.M.cx k) (markDefMid (B.M.cx k) x t ((B.M.cx k).f.evs.getD i default).extra ps (reset w i))).2
  clean : ∀ g' s ρ', CoreCleanRule B.M.S (B.M.cx k) k rest g' ρ' s
        (markDefMid (B.M.cx k) x t ((B.M.cx k).f.evs.getD i default).extra ps (reset w i)) e.gone (B.M.dead k i)
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : ∀ ρ', CoreGuardRule (B.M.cx k) ρ' e (judgeAfter (B.M.cx k) i w).f
  selected : ∀ ρ', CoreSelectedRule (B.M.cx k) i w ρ' e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem markDef_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : MarkDefSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge : ∀ ρ', CoreEdgeRule B.M.toForm rest k i w g ρ' :=
    fun _ => scoped_core_edge ih ent scope site.facts site.next
  exact event_def_mark_core site.hf site.he site.hw site.hj site.gone ha h.2.1 site.world site.dest site.markTy site.rules site.okParts site.assign site.okGets site.okClean site.clean site.dead site.guard site.selected edge

structure FreshNodeDefSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  x : Nat
  t : Ty
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .def_ x .same [.new]
  hj : ((B.M.cx k).f.evs.getD i default).what = .def_ x .same [.new]
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  ty : g.S.ty k x = .ref t
  world : g.S.ty k x = handTy (B.M.cx k) x
  fresh : ρ.lookup x = none
  mine : g.mine x = true
  hx : x < w.f.vs.size
  aside0 : Aside (newG g t) ρ st w.f
  aside1 : Aside (newG g t) ρ (pendingSt st) (newPartW (B.M.cx k) i w).f
  aside2 : Aside (newVarG (newG g t) k x) ρ (pendingSt st) (newPartW (B.M.cx k) i w).f
  aside3 : Aside (newVarG (newG g t) k x)
        (newEnv ρ (pendingSt st) x) (newSt (pendingSt st) (pendingVal st))
        (mask x (newDefGets (B.M.cx k) x (reset w i)).f)
  okGets : Ok (B.M.cx k) (newDefGets (B.M.cx k) x (reset w i))
  okClean : Ok (B.M.cx k) ((cleanJ e.gone (B.M.cx k) (newTailW (B.M.cx k) k i x w)).2)
  clean : PendingCoreCleanRule B.M.S (B.M.cx k) k rest (newVarG (newG g t) k x)
        (newEnv ρ (pendingSt st) x) (newSt (pendingSt st) (pendingVal st))
        (newTailW (B.M.cx k) k i x w) e.gone x (B.M.dead k i)
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  hb : e.by_ = .any
  hjb : ((B.M.cx k).f.evs.getD i default).by_ = .any
  ht : ((B.M.cx k).f.evs.getD i default).to = e.to
  ends : (judgeAfter (B.M.cx k) i w).ends = false
  plan : ∀ u ∈ e.to, B.M.pending k u = some x
  facts : MaskEdgeFacts B.M k i w

theorem freshNodeDef_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : FreshNodeDefSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge := scoped_mask_edge ih ent scope site.facts (g := g) (ρ := newEnv ρ (pendingSt st) site.x)
  exact event_new_fresh_core site.hf site.he site.hw site.hj site.gone ha h.2.1 site.ty site.world site.fresh site.mine site.hx site.aside0 site.aside1 site.aside2 site.aside3 site.okGets site.okClean site.clean site.dead site.hb site.hjb site.ht site.ends site.plan edge

structure ExistingNodeDefSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  x : Nat
  t : Ty
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .def_ x .same [.new]
  hj : ((B.M.cx k).f.evs.getD i default).what = .def_ x .same [.new]
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  ty : g.S.ty k x = .ref t
  world : g.S.ty k x = handTy (B.M.cx k) x
  aside0 : Aside (newG g t) ρ st w.f
  aside1 : Aside (newG g t) ρ (pendingSt st) (newPartW (B.M.cx k) i w).f
  dest : ExistingSlot (B.M.cx k) (newG g t) ρ (pendingSt st) x (B.M.dead k i)
  mine : g.mine x = true
  asideSet : ∀ s, Base.set (pendingSt st) ρ x (pendingVal st) = .ok (s,ρ) →
        Aside (newG g t) ρ s (mask x (newDefGets (B.M.cx k) x (reset w i)).f)
  okGets : Ok (B.M.cx k) (newDefGets (B.M.cx k) x (reset w i))
  okClean : Ok (B.M.cx k) ((cleanJ e.gone (B.M.cx k) (newTailW (B.M.cx k) k i x w)).2)
  clean : ∀ s, PendingCoreCleanRule B.M.S (B.M.cx k) k rest (newG g t) ρ s
        (newTailW (B.M.cx k) k i x w) e.gone x (B.M.dead k i)
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  hb : e.by_ = .any
  hjb : ((B.M.cx k).f.evs.getD i default).by_ = .any
  ht : ((B.M.cx k).f.evs.getD i default).to = e.to
  ends : (judgeAfter (B.M.cx k) i w).ends = false
  plan : ∀ u ∈ e.to, B.M.pending k u = some x
  facts : MaskEdgeFacts B.M k i w

theorem existingNodeDef_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : ExistingNodeDefSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge := scoped_mask_edge ih ent scope site.facts (g := g) (ρ := ρ)
  exact event_new_existing_core site.hf site.he site.hw site.hj site.gone ha h.2.1 site.ty site.world site.aside0 site.aside1 site.dest site.mine site.asideSet site.okGets site.okClean site.clean site.dead site.hb site.hjb site.ht site.ends site.plan edge

/-- The five implemented def families. Coverage is an I obligation;
the constructor only holds the local premises for the chosen family. -/
inductive DefSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) : Type
  | ordinaryDef : OrdinaryDefSite B pr rest k i ρ st g w → DefSite B pr rest k i ρ st g w
  | closureDef : ClosureDefSite B pr rest k i ρ st g w → DefSite B pr rest k i ρ st g w
  | markDef : MarkDefSite B pr rest k i ρ st g w → DefSite B pr rest k i ρ st g w
  | freshNodeDef : FreshNodeDefSite B pr rest k i ρ st g w → DefSite B pr rest k i ρ st g w
  | existingNodeDef : ExistingNodeDefSite B pr rest k i ρ st g w → DefSite B pr rest k i ρ st g w

theorem def_name_event {B : ScopedBoundary} {pr : Prog} (steady : Steady B pr)
    (sites : EventSites B pr .def_ (DefSite B pr)) : Theorems.event pr B.inv .def_ := by
  apply site_name_event steady sites
  intro rest n k i ρ st g w ih ent scope h site
  cases site with
  | ordinaryDef site => exact ordinaryDef_induction ih ent scope h site
  | closureDef site => exact closureDef_induction ih ent scope h site
  | markDef site => exact markDef_induction ih ent scope h site
  | freshNodeDef site => exact freshNodeDef_induction ih ent scope h site
  | existingNodeDef site => exact existingNodeDef_induction ih ent scope h site

#print axioms ordinaryDef_induction
#print axioms closureDef_induction
#print axioms markDef_induction
#print axioms freshNodeDef_induction
#print axioms existingNodeDef_induction
#print axioms def_name_event
end Ku.Event.Revised
