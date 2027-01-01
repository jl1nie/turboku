import Ku.FPut
import Ku.EventPastPutArenaEvent
import Ku.EventPastPutElemEvent
import Ku.EventPastPutOrdinaryRootEvent
/-! # `put`: every form of it that is shown, as one event -/
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- Into what a reference leads to as a whole (`*p = v`) or a global, or a part of a thing. -/
structure RootPutSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  x : Nat
  p : Place
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .put p x
  fresh : e.anew = false
  hj : ((B.M.cx k).f.evs.getD i default).what = .put p x
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  kind : PutNotBareVar p
  last : ∀ i, p.way.getLast? ≠ some (.elem i)
  agree : pr.solo k x = (B.M.cx k).D.own (handTy (B.M.cx k) x)
  move : pr.solo k x = true → HandMoveRule (B.M.cx k) g ρ st (reset w i) x
  okHand : Ok (B.M.cx k) (putHand (B.M.cx k) (reset w i) x).2
  okClean : Ok (B.M.cx k) (putCleanW (B.M.cx k) (reset w i) x e.gone)
  clean : ∀ v s, st.hand ρ x (pr.solo k x) = .ok (v,s) →
      PutCarryCleanCore B.M.S (B.M.cx k) k rest g ρ s (putHand (B.M.cx k) (reset w i) x).2
        e.gone v (handTy (B.M.cx k) x) (putHand (B.M.cx k) (reset w i) x).1 (B.M.dead k i)
  arena : arenaTy (B.M.cx k).D (handTy (B.M.cx k) x) = false
  okFind : let wc := putCleanW (B.M.cx k) (reset w i) x e.gone
      Ok (B.M.cx k) (find p false (B.M.cx k) wc).2
  okPrep : let c := B.M.cx k; let wc := putCleanW c (reset w i) x e.gone
      let (r,fw) := find p false c wc; Ok c (putPrepW c r fw)
  okWrites : let c := B.M.cx k; let wc := putCleanW c (reset w i) x e.gone
      let (r,fw) := find p false c wc
      Ok c (putWritesW c r (putHand c (reset w i) x).1 (putPrepW c r fw))
  okStores : let c := B.M.cx k; let wc := putCleanW c (reset w i) x e.gone
      let (r,fw) := find p false c wc
      let bw := putBaseW c p r (putWritesW c r (putHand c (reset w i) x).1 (putPrepW c r fw))
      Ok c (putStoresW c r (putHand c (reset w i) x).1 bw.1 bw.2)
  side : ∀ g' s s' v z, Grown g g' →
      st.hand ρ x (pr.solo k x) = .ok (v,s) → rest (.vars e.gone ρ) s = .ok (z,s') →
      AtCore (B.M.cx k) g' ρ s' (putCleanW (B.M.cx k) (reset w i) x e.gone).f →
      Live B.M.S g' k ρ s' (B.M.dead k i) →
      Said g' ρ s' v (handTy (B.M.cx k) x) (putHand (B.M.cx k) (reset w i) x).1.v →
      Fits g'.S false g'.T v (handTy (B.M.cx k) x) →
      PutOrdinaryRootCoreSide (B.M.cx k) g' ρ s' (putCleanW (B.M.cx k) (reset w i) x e.gone)
        p (handTy (B.M.cx k) x) v (putHand (B.M.cx k) (reset w i) x).1
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : CoreGuardRule (B.M.cx k) ρ e (judgeAfter (B.M.cx k) i w).f
  selected : CoreSelectedRule (B.M.cx k) i w ρ e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem rootPut_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : RootPutSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge := scoped_core_edge ih ent scope site.facts site.next (g := g) (ρ := ρ)
  exact put_ordinary_root_event_core site.hf site.he site.hw site.fresh site.hj site.gone ha h.2.1 site.kind site.last site.agree site.move site.okHand site.okClean site.clean site.arena site.okFind site.okPrep site.okWrites site.okStores site.side site.dead site.guard site.selected edge

/-- Into an element (`a[i] = v`) -/
structure ElemPutSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  x : Nat
  p : Place
  idx : Idx
  t : Ty
  bare : Bool
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .put (elemPlace p idx) x
  fresh : e.anew = false
  hj : ((B.M.cx k).f.evs.getD i default).what = .put (elemPlace p idx) x
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  notNear : idx ≠ .near
  agree : pr.solo k x = (B.M.cx k).D.own (handTy (B.M.cx k) x)
  move : pr.solo k x = true → HandMoveRule (B.M.cx k) g ρ st (reset w i) x
  okHand : Ok (B.M.cx k) (putHand (B.M.cx k) (reset w i) x).2
  okClean : Ok (B.M.cx k) (putCleanW (B.M.cx k) (reset w i) x e.gone)
  clean : ∀ v s, st.hand ρ x (pr.solo k x) = .ok (v,s) →
      PutCarryCleanCore B.M.S (B.M.cx k) k rest g ρ s (putHand (B.M.cx k) (reset w i) x).2
        e.gone v (handTy (B.M.cx k) x) (putHand (B.M.cx k) (reset w i) x).1 (B.M.dead k i)
  arena : arenaTy (B.M.cx k).D (handTy (B.M.cx k) x) = false
  okFind : let wc := putCleanW (B.M.cx k) (reset w i) x e.gone
      Ok (B.M.cx k) (find p false (B.M.cx k) wc).2
  okPrep : let c := B.M.cx k; let wc := putCleanW c (reset w i) x e.gone
      let (r,fw) := find (elemPlace p idx) false c wc; Ok c (putPrepW c r fw)
  okWrites : let c := B.M.cx k; let wc := putCleanW c (reset w i) x e.gone
      let (r,fw) := find (elemPlace p idx) false c wc
      Ok c (putWritesW c r (putHand c (reset w i) x).1 (putPrepW c r fw))
  okStores : let c := B.M.cx k; let wc := putCleanW c (reset w i) x e.gone
      let (r,fw) := find (elemPlace p idx) false c wc
      let bw := putBaseW c (elemPlace p idx) r (putWritesW c r (putHand c (reset w i) x).1 (putPrepW c r fw))
      Ok c (putStoresW c r (putHand c (reset w i) x).1 bw.1 bw.2)
  side : ∀ g' s s' v z, Grown g g' →
      st.hand ρ x (pr.solo k x) = .ok (v,s) → rest (.vars e.gone ρ) s = .ok (z,s') →
      AtCore (B.M.cx k) g' ρ s' (putCleanW (B.M.cx k) (reset w i) x e.gone).f →
      Live B.M.S g' k ρ s' (B.M.dead k i) →
      Said g' ρ s' v (handTy (B.M.cx k) x) (putHand (B.M.cx k) (reset w i) x).1.v →
      Fits g'.S false g'.T v (handTy (B.M.cx k) x) →
      PutElemCoreSide (B.M.cx k) g' ρ s' (putCleanW (B.M.cx k) (reset w i) x e.gone)
        p idx t (handTy (B.M.cx k) x) bare v (putHand (B.M.cx k) (reset w i) x).1
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : CoreGuardRule (B.M.cx k) ρ e (judgeAfter (B.M.cx k) i w).f
  selected : CoreSelectedRule (B.M.cx k) i w ρ e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem elemPut_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : ElemPutSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge := scoped_core_edge ih ent scope site.facts site.next (g := g) (ρ := ρ)
  exact put_elem_event_core site.hf site.he site.hw site.fresh site.hj site.gone ha h.2.1 site.notNear site.agree site.move site.okHand site.okClean site.clean site.arena site.okFind site.okPrep site.okWrites site.okStores site.side site.dead site.guard site.selected edge

/-- An arena, into a global or through a reference: the one that is there begins again. -/
structure ArenaPutSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  x : Nat
  p : Place
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .put p x
  hj : ((B.M.cx k).f.evs.getD i default).what = .put p x
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  kind : PutNotBareVar p
  last : ∀ i, p.way.getLast? ≠ some (.elem i)
  agree : pr.solo k x = (B.M.cx k).D.own (handTy (B.M.cx k) x)
  move : pr.solo k x = true → HandMoveRule (B.M.cx k) g ρ st (reset w i) x
  okHand : Ok (B.M.cx k) (putHand (B.M.cx k) (reset w i) x).2
  okClean : Ok (B.M.cx k) (putCleanW (B.M.cx k) (reset w i) x e.gone)
  clean : ∀ v s, st.hand ρ x (pr.solo k x) = .ok (v,s) →
      PutCarryCleanCore B.M.S (B.M.cx k) k rest g ρ s (putHand (B.M.cx k) (reset w i) x).2
        e.gone v (handTy (B.M.cx k) x) (putHand (B.M.cx k) (reset w i) x).1 (B.M.dead k i)
  arena : arenaTy (B.M.cx k).D (handTy (B.M.cx k) x) = true
  notOwn : (B.M.cx k).D.own (handTy (B.M.cx k) x) = false
  okFind : let wc := putCleanW (B.M.cx k) (reset w i) x e.gone
      Ok (B.M.cx k) (find p false (B.M.cx k) wc).2
  okPrep : let c := B.M.cx k; let wc := putCleanW c (reset w i) x e.gone
      let (r,fw) := find p false c wc; Ok c (putPrepW c r fw)
  okWrites : let c := B.M.cx k; let wc := putCleanW c (reset w i) x e.gone
      let (r,fw) := find p false c wc
      Ok c (putWritesW c r (putHand c (reset w i) x).1 (putPrepW c r fw))
  okStores : let c := B.M.cx k; let wc := putCleanW c (reset w i) x e.gone
      let (r,fw) := find p false c wc
      let bw := putBaseW c p r (putWritesW c r (putHand c (reset w i) x).1 (putPrepW c r fw))
      Ok c (putStoresW c r (putHand c (reset w i) x).1 bw.1 bw.2)
  side : ∀ g' s s' v z, Grown g g' →
      st.hand ρ x (pr.solo k x) = .ok (v,s) → rest (.vars e.gone ρ) s = .ok (z,s') →
      AtCore (B.M.cx k) g' ρ s' (putCleanW (B.M.cx k) (reset w i) x e.gone).f →
      Live B.M.S g' k ρ s' (B.M.dead k i) →
      Said g' ρ s' v (handTy (B.M.cx k) x) (putHand (B.M.cx k) (reset w i) x).1.v →
      Fits g'.S false g'.T v (handTy (B.M.cx k) x) →
      PutArenaRootCoreSide (B.M.cx k) g' ρ s' (putCleanW (B.M.cx k) (reset w i) x e.gone)
        p (handTy (B.M.cx k) x) v (putHand (B.M.cx k) (reset w i) x).1
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : CoreGuardRule (B.M.cx k) ρ e (judgeAfter (B.M.cx k) i w).f
  selected : CoreSelectedRule (B.M.cx k) i w ρ e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem arenaPut_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : ArenaPutSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge := scoped_core_edge ih ent scope site.facts site.next (g := g) (ρ := ρ)
  exact put_arena_root_event_core site.hf site.he site.hw site.hj site.gone ha h.2.1 site.kind site.last site.agree site.move site.okHand site.okClean site.clean site.arena site.notOwn site.okFind site.okPrep site.okWrites site.okStores site.side site.dead site.guard site.selected edge

inductive PutSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) : Type
  | minePut : MinePutSite B pr rest k i ρ st g w → PutSite B pr rest k i ρ st g w
  | capturePut : CapturePutSite B pr rest k i ρ st g w → PutSite B pr rest k i ρ st g w
  | lastPut : LastPutSite B pr rest k i ρ st g w → PutSite B pr rest k i ρ st g w
  | rootPut : RootPutSite B pr rest k i ρ st g w → PutSite B pr rest k i ρ st g w
  | elemPut : ElemPutSite B pr rest k i ρ st g w → PutSite B pr rest k i ρ st g w
  | arenaPut : ArenaPutSite B pr rest k i ρ st g w → PutSite B pr rest k i ρ st g w

theorem put_name_event {B : ScopedBoundary} {pr : Prog} (steady : Steady B pr)
    (sites : EventSites B pr .put (PutSite B pr)) : B.Keeps pr .put := by
  apply site_name_event steady sites
  intro rest n k i ρ st g w ih ent scope h site
  cases site with
  | minePut site => exact minePut_induction ih ent scope h site
  | capturePut site => exact capturePut_induction ih ent scope h site
  | lastPut site => exact lastPut_induction ih ent scope h site
  | rootPut site => exact rootPut_induction ih ent scope h site
  | elemPut site => exact elemPut_induction ih ent scope h site
  | arenaPut site => exact arenaPut_induction ih ent scope h site

end Ku.Event.Revised
