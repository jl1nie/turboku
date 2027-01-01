import Ku.EventFInduction
import Ku.EventPastAim
import Ku.EventPastLook
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 3000000

structure AimNoToSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  p : Place
  t : Ty
  b : Bool
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .aim p
  hj : ((B.M.cx k).f.evs.getD i default).what = .aim p
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  ty : ReadType (B.M.cx k) g ρ p t b
  noTo : .to ∉ p.way
  ok : Ok (B.M.cx k) (aimJ p (B.M.cx k) (reset w i)).2
  okClean : Ok (B.M.cx k) ((cleanJ e.gone (B.M.cx k)) (aimJ p (B.M.cx k) (reset w i)).2).2
  clean : ∀ s, CoreCleanRule B.M.S (B.M.cx k) k rest g ρ s (aimJ p (B.M.cx k) (reset w i)).2 e.gone (B.M.dead k i)
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : CoreGuardRule (B.M.cx k) ρ e (judgeAfter (B.M.cx k) i w).f
  selected : CoreSelectedRule (B.M.cx k) i w ρ e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem aimNoTo_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : AimNoToSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge := scoped_core_edge ih ent scope site.facts site.next (g := g) (ρ := ρ)
  exact event_aim_core_no_to (w := w) (w0 := reset w i) site.hf site.he site.hw rfl rfl site.hj site.gone ha h.2.1 site.ty site.noTo site.ok site.okClean site.clean site.dead site.guard site.selected edge

structure AimBeforeResetSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  p : Place
  t : Ty
  b : Bool
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .aim p
  hj : ((B.M.cx k).f.evs.getD i default).what = .aim p
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  ty : ReadType (B.M.cx k) g ρ p t b
  old : (reset w i).f.old = false
  ok : Ok (B.M.cx k) (aimJ p (B.M.cx k) (reset w i)).2
  okClean : Ok (B.M.cx k) ((cleanJ e.gone (B.M.cx k)) (aimJ p (B.M.cx k) (reset w i)).2).2
  clean : ∀ s, CoreCleanRule B.M.S (B.M.cx k) k rest g ρ s (aimJ p (B.M.cx k) (reset w i)).2 e.gone (B.M.dead k i)
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : CoreGuardRule (B.M.cx k) ρ e (judgeAfter (B.M.cx k) i w).f
  selected : CoreSelectedRule (B.M.cx k) i w ρ e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem aimBeforeReset_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : AimBeforeResetSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge := scoped_core_edge ih ent scope site.facts site.next (g := g) (ρ := ρ)
  exact event_aim_core_before_reset (w := w) (w0 := reset w i) site.hf site.he site.hw rfl rfl site.hj site.gone ha h.2.1 site.ty site.old site.ok site.okClean site.clean site.dead site.guard site.selected edge

structure LookShallowSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  P : Place → Prop
  p : Place
  t : Ty
  b : Bool
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .look p false
  hj : ((B.M.cx k).f.evs.getD i default).what = .look p false
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  hT : ThereCoreFor (B.M.cx k) g ρ P
  hP : P p
  ty : ReadType (B.M.cx k) g ρ p t b
  ok : Ok (B.M.cx k) ((there p false (B.M.cx k)) (reset w i)).2
  okClean : Ok (B.M.cx k) ((cleanJ e.gone (B.M.cx k)) ((there p false (B.M.cx k)) (reset w i)).2).2
  clean : ∀ (a : Base.At) (s : St), CoreCleanRule B.M.S (B.M.cx k) k rest g ρ (s.saw a) ((there p false (B.M.cx k)) (reset w i)).2 e.gone (B.M.dead k i)
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : CoreGuardRule (B.M.cx k) ρ e (judgeAfter (B.M.cx k) i w).f
  selected : CoreSelectedRule (B.M.cx k) i w ρ e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem lookShallow_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : LookShallowSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge := scoped_core_edge ih ent scope site.facts site.next (g := g) (ρ := ρ)
  exact look_shallow_core (w := w) (w0 := reset w i) site.hf site.he site.hw rfl rfl site.hj site.gone ha h.2.1 site.hT site.hP site.ty site.ok site.okClean site.clean site.dead site.guard site.selected edge

structure LookDeepSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  P : Place → Prop
  p : Place
  t : Ty
  b : Bool
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .look p true
  hj : ((B.M.cx k).f.evs.getD i default).what = .look p true
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  hT : ThereCoreFor (B.M.cx k) g ρ P
  hP : P p
  ty : ReadType (B.M.cx k) g ρ p t b
  ok : Ok (B.M.cx k) ((deepLookJ p (B.M.cx k)) (reset w i)).2
  ready : DeepRule st ρ p
  okClean : Ok (B.M.cx k) ((cleanJ e.gone (B.M.cx k)) ((deepLookJ p (B.M.cx k)) (reset w i)).2).2
  clean : ∀ (a : Base.At) (s : St) (v : Val),
        CoreCleanRule B.M.S (B.M.cx k) k rest g ρ (s.sees a v) ((deepLookJ p (B.M.cx k)) (reset w i)).2 e.gone (B.M.dead k i)
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : CoreGuardRule (B.M.cx k) ρ e (judgeAfter (B.M.cx k) i w).f
  selected : CoreSelectedRule (B.M.cx k) i w ρ e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem lookDeep_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : LookDeepSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge := scoped_core_edge ih ent scope site.facts site.next (g := g) (ρ := ρ)
  exact event_look_deep_core (w := w) (w0 := reset w i) site.hf site.he site.hw rfl rfl site.hj site.gone ha h.2.1 site.hT site.hP site.ty site.ok site.ready site.okClean site.clean site.dead site.guard site.selected edge

inductive AimSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) : Type
  | aimNoTo : AimNoToSite B pr rest k i ρ st g w → AimSite B pr rest k i ρ st g w
  | aimBeforeReset : AimBeforeResetSite B pr rest k i ρ st g w → AimSite B pr rest k i ρ st g w

theorem aim_name_event {B : ScopedBoundary} {pr : Prog} (steady : Steady B pr)
    (sites : EventSites B pr .aim (AimSite B pr)) : Theorems.event pr B.inv .aim := by
  apply site_name_event steady sites
  intro rest n k i ρ st g w ih ent scope h site
  cases site with
  | aimNoTo site => exact aimNoTo_induction ih ent scope h site
  | aimBeforeReset site => exact aimBeforeReset_induction ih ent scope h site
inductive LookSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) : Type
  | lookShallow : LookShallowSite B pr rest k i ρ st g w → LookSite B pr rest k i ρ st g w
  | lookDeep : LookDeepSite B pr rest k i ρ st g w → LookSite B pr rest k i ρ st g w

theorem look_name_event {B : ScopedBoundary} {pr : Prog} (steady : Steady B pr)
    (sites : EventSites B pr .look (LookSite B pr)) : Theorems.event pr B.inv .look := by
  apply site_name_event steady sites
  intro rest n k i ρ st g w ih ent scope h site
  cases site with
  | lookShallow site => exact lookShallow_induction ih ent scope h site
  | lookDeep site => exact lookDeep_induction ih ent scope h site
#print axioms aimNoTo_induction
#print axioms aimBeforeReset_induction
#print axioms lookShallow_induction
#print axioms lookDeep_induction
#print axioms aim_name_event
#print axioms look_name_event
end Ku.Event.Revised
