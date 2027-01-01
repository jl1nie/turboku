import Ku.EventFInduction
import Ku.EventAssignSites
import Ku.EventPastOpenManyEvent
import Ku.EventNicheOpenEvent
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 3000000

structure SingleNumOpenSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  P : Place → Prop
  x : Nat
  p : Place
  q : Place
  lo : Int
  hi : Int
  t : Ty
  source : Ty
  b : Bool
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .open_ p [(x,.num (.cut lo hi (.at_ q)))] false
  hj : ((B.M.cx k).f.evs.getD i default).what = .open_ p [(x,.num (.cut lo hi (.at_ q)))] false
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  world : g.S.ty k x = handTy (B.M.cx k) x
  scalar : (g.S.ty k x).int = true ∨ g.S.ty k x = .bool
  plain : marky (B.M.cx k).D ((B.M.cx k).f.types.getD x .void) = false
  hT : ThereCoreFor (B.M.cx k) g ρ P
  hP : P p
  type : ReadType (B.M.cx k) g ρ p t b
  okThere : Ok (B.M.cx k) (there p false (B.M.cx k) (reset w i)).2
  start : OpenStartReady pr g k ρ st p (there p false (B.M.cx k) (reset w i)).1 t b
  known : ∀ a s, st.find ρ (knownE st p) p = .ok (a,s) →
        OpenKnownRead g ρ s p a q (there q true (B.M.cx k) (there p false (B.M.cx k) (reset w i)).2).1 source
  numTy : source.int = true
  okPart : Ok (B.M.cx k) (openSinglePart (B.M.cx k) (reset w i) p (.num (.cut lo hi (.at_ q)))).2
  assign : ∀ a s v s', st.find ρ (knownE st p) p = .ok (a,s) →
        (Part.num (.cut lo hi (.at_ q))).make s ρ (some (p,a)) = .ok (v,s') →
        AtCore (B.M.cx k) g ρ s' (openSinglePart (B.M.cx k) (reset w i) p (.num (.cut lo hi (.at_ q)))).2.f → Live B.M.S g k ρ s' (B.M.dead k i) →
        AssignAfterContracts (B.M.cx k) g k ρ s' (openSinglePart (B.M.cx k) (reset w i) p (.num (.cut lo hi (.at_ q)))).2
          x v {}
  check : assignSiteCheck (B.M.cx k).f fn e (B.M.dead k i)
        (openSinglePart (B.M.cx k) (reset w i) p (.num (.cut lo hi (.at_ q)))).2.f = true ∧
        arenaNamesCheck (openSinglePart (B.M.cx k) (reset w i) p (.num (.cut lo hi (.at_ q)))).2.f = true
  okGets : Ok (B.M.cx k) (openSingleStored (B.M.cx k) (reset w i) p x (.num (.cut lo hi (.at_ q))))
  okClean : Ok (B.M.cx k) (cleanJ e.gone (B.M.cx k) (openSingleStored (B.M.cx k) (reset w i) p x (.num (.cut lo hi (.at_ q))))).2
  clean : ∀ g' s ρ', CoreCleanRule B.M.S (B.M.cx k) k rest g' ρ' s
        (openSingleStored (B.M.cx k) (reset w i) p x (.num (.cut lo hi (.at_ q)))) e.gone (B.M.dead k i)
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : ∀ ρ', CoreGuardRule (B.M.cx k) ρ' e (judgeAfter (B.M.cx k) i w).f
  selected : ∀ ρ', CoreSelectedRule (B.M.cx k) i w ρ' e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem singleNumOpen_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : SingleNumOpenSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge : ∀ ρ', CoreEdgeRule B.M.toForm rest k i w g ρ' :=
    fun _ => scoped_core_edge ih ent scope site.facts site.next
  exact event_open_single_num_checked_core site.hf site.he site.hw site.hj site.gone ha h.2.1 site.world site.scalar site.plain site.hT site.hP site.type site.okThere site.start site.known site.numTy site.okPart site.assign site.check site.okGets site.okClean site.clean site.dead site.guard site.selected edge

structure ManyNumOpenSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  P : Place → Prop
  r : Root
  tag : Nat
  lo : Nat → Int
  hi : Nat → Int
  ls : List Loc
  l : List (Nat × Nat)
  t : Ty
  b : Bool
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .open_ ⟨r,[]⟩ (numOpenNames (variantNames r tag lo hi l)) false
  hj : ((B.M.cx k).f.evs.getD i default).what = .open_ ⟨r,[]⟩ (numOpenNames (variantNames r tag lo hi l)) false
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  hT : ThereCoreFor (B.M.cx k) g ρ P
  hP : P ⟨r,[]⟩
  type : ReadType (B.M.cx k) g ρ ⟨r,[]⟩ t b
  okThere : Ok (B.M.cx k) (there ⟨r,[]⟩ false (B.M.cx k) (reset w i)).2
  start : OpenStartReady pr g k ρ st ⟨r,[]⟩ (there ⟨r,[]⟩ false (B.M.cx k) (reset w i)).1 t b
  root : RootUsable r (there ⟨r,[]⟩ false (B.M.cx k) (reset w i)).2
  off : RootNoWriteBack r (there ⟨r,[]⟩ false (B.M.cx k) (reset w i)).2
  asked : (there ⟨r,[]⟩ false (B.M.cx k) (reset w i)).2.f.asked = some (⟨r,[]⟩,[tag],ls)
  held : (there ⟨r,[]⟩ false (B.M.cx k) (reset w i)).2.held = []
  plain : ∀ p ∈ variantNames r tag lo hi l, marky (B.M.cx k).D ((B.M.cx k).f.types.getD p.1 .void) = false
  distinct : (l.map Prod.fst).Nodup
  empty : ∀ p ∈ l, ((there ⟨r,[]⟩ false (B.M.cx k) (reset w i)).2.f.vs.getD p.1 {}).has = .none
  scalar : ∀ p ∈ l, (shares (B.M.cx k).D (handTy (B.M.cx k) p.1) || views (B.M.cx k).D (handTy (B.M.cx k) p.1)) = false
  separate : ∀ p ∈ l, r ≠ .var p.1 ∧ .var p.1 ∉ ls
  rules : ∀ a s, st.find ρ (knownE st ⟨r,[]⟩) ⟨r,[]⟩ = .ok (a,s) →
        NumOpenCoreRules B.M.S (B.M.cx k) g k (B.M.dead k i) r tag a lo hi l (there ⟨r,[]⟩ false (B.M.cx k) (reset w i)).2
  okSerial : Ok (B.M.cx k) (variantOpenMid (B.M.cx k) i w r tag l)
  okClean : Ok (B.M.cx k) (cleanJ e.gone (B.M.cx k) (variantOpenMid (B.M.cx k) i w r tag l)).2
  clean : ∀ g' s ρ', CoreCleanRule B.M.S (B.M.cx k) k rest g' ρ' s (variantOpenMid (B.M.cx k) i w r tag l) e.gone (B.M.dead k i)
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : ∀ ρ', CoreGuardRule (B.M.cx k) ρ' e (judgeAfter (B.M.cx k) i w).f
  selected : ∀ ρ', CoreSelectedRule (B.M.cx k) i w ρ' e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem manyNumOpen_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : ManyNumOpenSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge : ∀ ρ', CoreEdgeRule B.M.toForm rest k i w g ρ' :=
    fun _ => scoped_core_edge ih ent scope site.facts site.next
  exact event_open_many_numeric_core site.hf site.he site.hw site.hj site.gone ha h.2.1 site.hT site.hP site.type site.okThere site.start site.root site.off site.asked site.held site.plain site.distinct site.empty site.scalar site.separate site.rules site.okSerial site.okClean site.clean site.dead site.guard site.selected edge

structure CopyOpenSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  P : Place → Prop
  x : Nat
  p : Place
  q : Place
  t : Ty
  source : Ty
  b : Bool
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .open_ p [(x,.take q false)] false
  hj : ((B.M.cx k).f.evs.getD i default).what = .open_ p [(x,.take q false)] false
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  world : g.S.ty k x = handTy (B.M.cx k) x
  dest : source = handTy (B.M.cx k) x
  kind : nicheDestination source = true
  plain : marky (B.M.cx k).D ((B.M.cx k).f.types.getD x .void) = false
  hT : ThereCoreFor (B.M.cx k) g ρ P
  hP : P p
  type : ReadType (B.M.cx k) g ρ p t b
  okThere : Ok (B.M.cx k) (there p false (B.M.cx k) (reset w i)).2
  start : OpenStartReady pr g k ρ st p (there p false (B.M.cx k) (reset w i)).1 t b
  known : ∀ a s, st.find ρ (knownE st p) p = .ok (a,s) →
        OpenKnownRead g ρ s p a q (there q true (B.M.cx k) (there p false (B.M.cx k) (reset w i)).2).1 source
  nonwhole : ∀ y, q ≠ ⟨.var y,[]⟩
  noOwn : (B.M.cx k).D.own source = false
  metaReady : (views (B.M.cx k).D source || shares (B.M.cx k).D source || fns (B.M.cx k).D source) = true
  readyMeta : ∀ a s, st.find ρ (knownE st p) p = .ok (a,s) →
        OpenCopyMetaReady (B.M.cx k) g ρ s p q a (there p false (B.M.cx k) (reset w i)).2
  okNamed : Ok (B.M.cx k) (there q true (B.M.cx k) (there p false (B.M.cx k) (reset w i)).2).2
  okPart : Ok (B.M.cx k) (openSinglePart (B.M.cx k) (reset w i) p (.take q false)).2
  assign : ∀ a s v s', st.find ρ (knownE st p) p = .ok (a,s) →
        (Part.take q false).make s ρ (some (p,a)) = .ok (v,s') →
        AtCore (B.M.cx k) g ρ s' (openSinglePart (B.M.cx k) (reset w i) p (.take q false)).2.f → Live B.M.S g k ρ s' (B.M.dead k i) →
        AssignAfterContracts (B.M.cx k) g k ρ s' (openSinglePart (B.M.cx k) (reset w i) p (.take q false)).2
          x v { (openSinglePart (B.M.cx k) (reset w i) p (.take q false)).1 with marks := [] }
  check : assignSiteCheck (B.M.cx k).f fn e (B.M.dead k i)
        (openSinglePart (B.M.cx k) (reset w i) p (.take q false)).2.f = true ∧
        arenaNamesCheck (openSinglePart (B.M.cx k) (reset w i) p (.take q false)).2.f = true
  okGets : Ok (B.M.cx k) (openSingleStored (B.M.cx k) (reset w i) p x (.take q false))
  okClean : Ok (B.M.cx k) (cleanJ e.gone (B.M.cx k) (openSingleStored (B.M.cx k) (reset w i) p x (.take q false))).2
  clean : ∀ g' s ρ', CoreCleanRule B.M.S (B.M.cx k) k rest g' ρ' s
        (openSingleStored (B.M.cx k) (reset w i) p x (.take q false)) e.gone (B.M.dead k i)
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : ∀ ρ', CoreGuardRule (B.M.cx k) ρ' e (judgeAfter (B.M.cx k) i w).f
  selected : ∀ ρ', CoreSelectedRule (B.M.cx k) i w ρ' e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem copyOpen_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : CopyOpenSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge : ∀ ρ', CoreEdgeRule B.M.toForm rest k i w g ρ' :=
    fun _ => scoped_core_edge ih ent scope site.facts site.next
  exact event_open_single_copy_checked_core site.hf site.he site.hw site.hj site.gone ha h.2.1 site.world site.dest site.kind site.plain site.hT site.hP site.type site.okThere site.start site.known site.nonwhole site.noOwn site.metaReady site.readyMeta site.okNamed site.okPart site.assign site.check site.okGets site.okClean site.clean site.dead site.guard site.selected edge

/-- The three implemented open families. Coverage is an I obligation;
the constructor only holds the local premises for the chosen family. -/
inductive OpenSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) : Type
  | singleNumOpen : SingleNumOpenSite B pr rest k i ρ st g w → OpenSite B pr rest k i ρ st g w
  | manyNumOpen : ManyNumOpenSite B pr rest k i ρ st g w → OpenSite B pr rest k i ρ st g w
  | copyOpen : CopyOpenSite B pr rest k i ρ st g w → OpenSite B pr rest k i ρ st g w

theorem open_name_event {B : ScopedBoundary} {pr : Prog} (steady : Steady B pr)
    (sites : EventSites B pr .open_ (OpenSite B pr)) : Theorems.event pr B.inv .open_ := by
  apply site_name_event steady sites
  intro rest n k i ρ st g w ih ent scope h site
  cases site with
  | singleNumOpen site => exact singleNumOpen_induction ih ent scope h site
  | manyNumOpen site => exact manyNumOpen_induction ih ent scope h site
  | copyOpen site => exact copyOpen_induction ih ent scope h site

#print axioms singleNumOpen_induction
#print axioms manyNumOpen_induction
#print axioms copyOpen_induction
#print axioms open_name_event
end Ku.Event.Revised
