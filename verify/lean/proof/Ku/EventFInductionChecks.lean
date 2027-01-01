import Ku.EventFInduction
import Ku.EventPastCheck
import Ku.EventPastSize
import Ku.EventPastChange
import Ku.EventPastTag
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 3000000

structure CheckSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  P : Place → Prop
  a : NumE
  n : NumE
  le : Bool
  sure : Bool
  ν : Num.Key → Int
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .check a n le sure
  hjNode : ((B.M.cx k).f.evs.getD i default).what = .check a n le sure
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  thereCore : ThereCoreFor (B.M.cx k) g ρ P
  pa : NumPlaces P a
  pn : NumPlaces P n
  num : CheckNumbers (B.M.cx k) g ρ st (reset w i) a n le sure ν
  okClean : Ok (B.M.cx k) ((cleanJ e.gone (B.M.cx k)) ((checkThen a n le sure (pure ()) (B.M.cx k)) (reset w i)).2).2
  clean : ∀ s, CoreCleanRule B.M.S (B.M.cx k) k rest g ρ s ((checkThen a n le sure (pure ()) (B.M.cx k)) (reset w i)).2 e.gone (B.M.dead k i)
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : CoreGuardRule (B.M.cx k) ρ e (judgeAfter (B.M.cx k) i w).f
  selected : CoreSelectedRule (B.M.cx k) i w ρ e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem check_name_event {B : ScopedBoundary} {pr : Prog} (steady : Steady B pr)
    (sites : EventSites B pr .check (CheckSite B pr)) : Theorems.event pr B.inv .check := by
  apply site_name_event steady sites
  intro rest fuel k i ρ st g w ih ent scope h site
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge := scoped_core_edge ih ent scope site.facts site.next (g := g) (ρ := ρ)
  exact event_check_core_of (w := w) (w0 := reset w i) site.hf site.he site.hw ha h.2.1 rfl rfl site.hjNode site.gone site.thereCore site.pa site.pn site.num site.okClean site.clean site.dead site.guard site.selected edge

structure SizeSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  P : Place → Prop
  x : Nat
  n : NumE
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .size x n
  hj : ((B.M.cx k).f.evs.getD i default).what = .size x n
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  hT : ThereCoreFor (B.M.cx k) g ρ P
  hP : NumPlaces P n
  rules : SizeRules (B.M.cx k) g ρ st (reset w i) x n
  okClean : Ok (B.M.cx k) (cleanJ e.gone (B.M.cx k) (sizeW (B.M.cx k) (reset w i) x n)).2
  clean : ∀ s, CoreCleanRule B.M.S (B.M.cx k) k rest g ρ s (sizeW (B.M.cx k) (reset w i) x n) e.gone (B.M.dead k i)
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : CoreGuardRule (B.M.cx k) ρ e (judgeAfter (B.M.cx k) i w).f
  selected : CoreSelectedRule (B.M.cx k) i w ρ e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem size_name_event {B : ScopedBoundary} {pr : Prog} (steady : Steady B pr)
    (sites : EventSites B pr .size (SizeSite B pr)) : Theorems.event pr B.inv .size := by
  apply site_name_event steady sites
  intro rest fuel k i ρ st g w ih ent scope h site
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge := scoped_core_edge ih ent scope site.facts site.next (g := g) (ρ := ρ)
  exact event_size_core site.hf site.he site.hw site.hj site.gone ha h.2.1 site.hT site.hP site.rules site.okClean site.clean site.dead site.guard site.selected edge

structure ChangeSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  P : Place → Prop
  room : Nat
  p : Place
  n : NumE
  t : Ty
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .change p n
  hj : ((B.M.cx k).f.evs.getD i default).what = .change p n
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  hT : ThereCoreFor (B.M.cx k) g ρ P
  hp : P p
  hn : NumPlaces P n
  ty : ReadType (B.M.cx k) g ρ p (.list room t) false
  numTy : NumTy (B.M.cx k) g ρ n
  okFind : Ok (B.M.cx k) (changeFind (B.M.cx k) (reset w i) p).2
  okNum : Ok (B.M.cx k) (changeNum (B.M.cx k) (reset w i) p n)
  okWrites : Ok (B.M.cx k) (changeW (B.M.cx k) (reset w i) p n)
  shapeSub : ∀ k, n = .bin 1 (.len p) (.lit k) → MorePlace p
  arena : ∀ z s a s', n.eval st ρ = .ok (z,s) → s.place ρ p = .ok (a,s') →
        a.way = [] → NoArenaAt s' a.o
  aside : ∀ z s a s' l old s'', n.eval st ρ = .ok (z,s) →
        s.place ρ p = .ok (a,s') → s'.read a = .ok (.list l old) →
        let z' := changeZ n z l.length
        s'.write a (.list l z'.toNat) = .ok s'' →
        Aside g ρ s'' (changeW (B.M.cx k) (reset w i) p n).f
  okClean : Ok (B.M.cx k) (cleanJ e.gone (B.M.cx k) (changeW (B.M.cx k) (reset w i) p n)).2
  clean : ∀ s, CoreCleanRule B.M.S (B.M.cx k) k rest g ρ s (changeW (B.M.cx k) (reset w i) p n) e.gone (B.M.dead k i)
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : CoreGuardRule (B.M.cx k) ρ e (judgeAfter (B.M.cx k) i w).f
  selected : CoreSelectedRule (B.M.cx k) i w ρ e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem change_name_event {B : ScopedBoundary} {pr : Prog} (steady : Steady B pr)
    (sites : EventSites B pr .change (ChangeSite B pr)) : Theorems.event pr B.inv .change := by
  apply site_name_event steady sites
  intro rest fuel k i ρ st g w ih ent scope h site
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge := scoped_core_edge ih ent scope site.facts site.next (g := g) (ρ := ρ)
  exact change_event_core site.hf site.he site.hw site.hj site.gone ha h.2.1 site.hT site.hp site.hn site.ty site.numTy site.okFind site.okNum site.okWrites site.shapeSub site.arena site.aside site.okClean site.clean site.dead site.guard site.selected edge

structure TagSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  P : Place → Prop
  p : Place
  j : Nat
  ts : List Ty
  ls : List (List Nat)
  q : Ty × Bool × Bool
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .tag p
  hb : e.by_ = .tag ls
  hjNode : ((B.M.cx k).f.evs.getD i default).what = .tag p
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  hT : ThereCoreFor (B.M.cx k) g ρ P
  hp : P p
  ty : ReadType (B.M.cx k) g ρ p (.enum j ts) false
  shape : Shape.place B.M.S k p = some q
  ok : Ok (B.M.cx k) ((there p false (B.M.cx k)) (reset w i)).2
  empty : e.gone = []
  restEmpty : EmptyVarsRule rest
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  selected : TagSelectedCoreRule (B.M.cx k) i w ρ e p ls
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem tag_name_event {B : ScopedBoundary} {pr : Prog} (steady : Steady B pr)
    (sites : EventSites B pr .tag (TagSite B pr)) : Theorems.event pr B.inv .tag := by
  apply site_name_event steady sites
  intro rest fuel k i ρ st g w ih ent scope h site
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge := scoped_core_edge ih ent scope site.facts site.next (g := g) (ρ := ρ)
  exact event_tag_core_of (w := w) (w0 := reset w i) site.hf site.he site.hw site.hb rfl rfl site.hjNode site.gone ha h.2.1 site.hT site.hp site.ty site.shape site.ok site.empty site.restEmpty site.dead site.selected edge

#print axioms check_name_event
#print axioms size_name_event
#print axioms change_name_event
#print axioms tag_name_event
end Ku.Event.Revised
