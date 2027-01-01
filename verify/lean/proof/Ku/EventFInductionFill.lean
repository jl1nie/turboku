import Ku.EventFInduction
import Ku.EventPastFillNested
import Ku.EventPastFillRoot
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 3000000

structure NestedFillSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  x : Nat
  p : Place
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .fill p x
  hj : ((B.M.cx k).f.evs.getD i default).what = .fill p x
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  agree : pr.solo k x = (B.M.cx k).D.own (handTy (B.M.cx k) x)
  move : pr.solo k x = true → HandMoveRule (B.M.cx k) g ρ st (reset w i) x
  okHand : Ok (B.M.cx k) (fillH (B.M.cx k) i x w).2
  ty : ReadType (B.M.cx k) g ρ p (handTy (B.M.cx k) x) false
  okFind : Ok (B.M.cx k) (fillFind (B.M.cx k) (fillH (B.M.cx k) i x w).2 p).2
  okStores : Ok (B.M.cx k) (fillPost (B.M.cx k) (fillH (B.M.cx k) i x w).2 p (fillH (B.M.cx k) i x w).1)
  side : ∀ v s, st.hand ρ x (pr.solo k x) = .ok (v,s) →
        AtCore (B.M.cx k) g ρ s (fillH (B.M.cx k) i x w).2.f → Live B.M.S g k ρ s (B.M.dead k i) →
        FillNestedCoreSide (B.M.cx k) g ρ s (fillH (B.M.cx k) i x w).2 p (handTy (B.M.cx k) x) (fillH (B.M.cx k) i x w).1 v
  okClean : Ok (B.M.cx k) (cleanJ e.gone (B.M.cx k) (fillPost (B.M.cx k) (fillH (B.M.cx k) i x w).2 p (fillH (B.M.cx k) i x w).1)).2
  clean : ∀ s, CoreCleanRule B.M.S (B.M.cx k) k rest g ρ s
        (fillPost (B.M.cx k) (fillH (B.M.cx k) i x w).2 p (fillH (B.M.cx k) i x w).1) e.gone (B.M.dead k i)
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : CoreGuardRule (B.M.cx k) ρ e (judgeAfter (B.M.cx k) i w).f
  selected : CoreSelectedRule (B.M.cx k) i w ρ e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem nestedFill_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : NestedFillSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge := scoped_core_edge ih ent scope site.facts site.next (g := g) (ρ := ρ)
  exact event_fill_nested_core site.hf site.he site.hw site.hj site.gone ha h.2.1 site.agree site.move site.okHand site.ty site.okFind site.okStores site.side site.okClean site.clean site.dead site.guard site.selected edge

structure PendingFillSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  x : Nat
  y : Nat
  t : Ty
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = some y
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .fill (pendingPlace y) x
  hj : ((B.M.cx k).f.evs.getD i default).what = .fill (pendingPlace y) x
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  ne : x ≠ y
  sourceFull : (w.f.vs.getD x {}).has = .full
  targetTy : handTy (B.M.cx k) y = .ref t
  sourceTy : handTy (B.M.cx k) x = t
  agree : pr.solo k x = (B.M.cx k).D.own (handTy (B.M.cx k) x)
  move : pr.solo k x = true → MaskMoveRule (B.M.cx k) g ρ st (reset w i) x y
  okHand : Ok (B.M.cx k) (fillH (B.M.cx k) i x w).2
  okFind : Ok (B.M.cx k) (fillP (B.M.cx k) i x y w).2
  okStore : Ok (B.M.cx k) (fillW (B.M.cx k) i x y w)
  pendingFull : ((fillH (B.M.cx k) i x w).2.f.vs.getD y {}).has = .full
  loan_mem : loan .node true ∈ ((fillP (B.M.cx k) i x y w).2.f.vs.getD y {}).loans
  asked : (fillP (B.M.cx k) i x y w).2.f.asked = none
  rely : Rely (B.M.cx k) g ρ
  apart : Apart (B.M.cx k) g ρ (loan .node true) (turns g.S.D t)
  noArena : ∀ o born v s0, st.hand ρ x (pr.solo k x) = .ok (v,s0) → s0.var ρ y = .ok (.ref o [] true none born true) → NoArenaAt s0 o
  aside : ∀ o born v s0 s, s0.var ρ y = .ok (.ref o [] true none born true) →
        st.hand ρ x (pr.solo k x) = .ok (v,s0) → s0.write {o := o} v = .ok s →
        Aside g ρ s (mask y (fillW (B.M.cx k) i x y w).f)
  okClean : Ok (B.M.cx k) ((cleanJ e.gone (B.M.cx k) (fillW (B.M.cx k) i x y w)).2)
  clean : ∀ s, CoreCleanRule B.M.S (B.M.cx k) k rest g ρ s (fillW (B.M.cx k) i x y w) e.gone (B.M.dead k i)
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  hb : e.by_ = .any
  hjb : ((B.M.cx k).f.evs.getD i default).by_ = .any
  ht : ((B.M.cx k).f.evs.getD i default).to = e.to
  ends : (judgeAfter (B.M.cx k) i w).ends = false
  plan : ∀ u ∈ e.to, B.M.pending k u = none
  facts : MaskEdgeFacts B.M k i w

theorem pendingFill_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : PendingFillSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha : PendingCore (B.M.cx k) g ρ st w.f site.y := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge := scoped_mask_edge ih ent scope site.facts (g := g) (ρ := ρ)
  have fresh := h.2.2 site.y site.pending
  exact event_fill_node_core site.hf site.he site.hw site.hj site.gone ha h.2.1 fresh site.ne site.sourceFull site.targetTy site.sourceTy site.agree site.move site.okHand site.okFind site.okStore site.pendingFull site.loan_mem site.asked site.rely site.apart site.noArena site.aside site.okClean site.clean site.dead site.hb site.hjb site.ht site.ends site.plan edge

inductive FillSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) : Type
  | nested : NestedFillSite B pr rest k i ρ st g w → FillSite B pr rest k i ρ st g w
  | pending : PendingFillSite B pr rest k i ρ st g w → FillSite B pr rest k i ρ st g w

theorem fill_name_event {B : ScopedBoundary} {pr : Prog} (steady : Steady B pr)
    (sites : EventSites B pr .fill (FillSite B pr)) : Theorems.event pr B.inv .fill := by
  apply site_name_event steady sites
  intro rest n k i ρ st g w ih ent scope h site
  cases site with
  | nested site => exact nestedFill_induction ih ent scope h site
  | pending site => exact pendingFill_induction ih ent scope h site

#print axioms nestedFill_induction
#print axioms pendingFill_induction
#print axioms fill_name_event
end Ku.Event.Revised
