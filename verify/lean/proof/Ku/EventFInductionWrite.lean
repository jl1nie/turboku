import Ku.EventFInduction
import Ku.EventPastPutWholeEvent
import Ku.EventPastPutLastEvent
import Ku.EventPastPutOrdinaryEvent
import Ku.EventPastSwapOther
import Ku.EventPastSwapWholeEvent
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 3000000

structure MinePutSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  x : Nat
  y : Nat
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .put ⟨.var y,[]⟩ x
  fresh : e.anew = false
  hj : ((B.M.cx k).f.evs.getD i default).what = .put ⟨.var y,[]⟩ x
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  machineMine : y ∈ fn.mine
  agree : pr.solo k x = (B.M.cx k).D.own (handTy (B.M.cx k) x)
  move : pr.solo k x = true → HandMoveRule (B.M.cx k) g ρ st (reset w i) x
  sameTy : handTy (B.M.cx k) x = handTy (B.M.cx k) y
  okHand : Ok (B.M.cx k) (putHand (B.M.cx k) (reset w i) x).2
  okClean : Ok (B.M.cx k) (putCleanW (B.M.cx k) (reset w i) x e.gone)
  clean : ∀ v s, st.hand ρ x (pr.solo k x) = .ok (v,s) →
        PutCarryCleanCore B.M.S (B.M.cx k) k rest g ρ s (putHand (B.M.cx k) (reset w i) x).2
          e.gone v (handTy (B.M.cx k) x) (putHand (B.M.cx k) (reset w i) x).1 (B.M.dead k i)
  arena : arenaTy (B.M.cx k).D (handTy (B.M.cx k) y) = false
  okGets : Ok (B.M.cx k) (gets y (putHand (B.M.cx k) (reset w i) x).1
        (B.M.cx k) (putCleanW (B.M.cx k) (reset w i) x e.gone)).2
  side : ∀ g' s s' v z, Grown g g' →
        st.hand ρ x (pr.solo k x) = .ok (v,s) → rest (.vars e.gone ρ) s = .ok (z,s') →
        AtCore (B.M.cx k) g' ρ s' (putCleanW (B.M.cx k) (reset w i) x e.gone).f →
        Live B.M.S g' k ρ s' (B.M.dead k i) →
        Said g' ρ s' v (handTy (B.M.cx k) x) (putHand (B.M.cx k) (reset w i) x).1.v →
        Fits g'.S false g'.T v (handTy (B.M.cx k) x) →
        PutWholeSide (B.M.cx k) g' k ρ s' (putCleanW (B.M.cx k) (reset w i) x e.gone)
          (B.M.dead k i) y x v (putHand (B.M.cx k) (reset w i) x).1 w.f.nums
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : CoreGuardRule (B.M.cx k) ρ e (judgeAfter (B.M.cx k) i w).f
  selected : CoreSelectedRule (B.M.cx k) i w ρ e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem minePut_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : MinePutSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge := scoped_core_edge ih ent scope site.facts site.next (g := g) (ρ := ρ)
  exact put_whole_mine_event_core site.hf site.he site.hw site.fresh site.hj site.gone ha h.2.1 site.machineMine site.agree site.move site.sameTy site.okHand site.okClean site.clean site.arena site.okGets site.side site.dead site.guard site.selected edge

structure CapturePutSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  x : Nat
  y : Nat
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .put ⟨.var y,[]⟩ x
  fresh : e.anew = false
  hj : ((B.M.cx k).f.evs.getD i default).what = .put ⟨.var y,[]⟩ x
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  keptFull : pr.solo k y && !(fn.mine.contains y) →
        ((putHand (B.M.cx k) (reset w i) x).2.f.vs.getD y {}).has = .full
  agree : pr.solo k x = (B.M.cx k).D.own (handTy (B.M.cx k) x)
  move : pr.solo k x = true → HandMoveRule (B.M.cx k) g ρ st (reset w i) x
  sameTy : handTy (B.M.cx k) x = handTy (B.M.cx k) y
  okHand : Ok (B.M.cx k) (putHand (B.M.cx k) (reset w i) x).2
  okClean : Ok (B.M.cx k) (putCleanW (B.M.cx k) (reset w i) x e.gone)
  clean : ∀ v s, st.hand ρ x (pr.solo k x) = .ok (v,s) →
        PutCarryCleanCore B.M.S (B.M.cx k) k rest g ρ s (putHand (B.M.cx k) (reset w i) x).2
          e.gone v (handTy (B.M.cx k) x) (putHand (B.M.cx k) (reset w i) x).1 (B.M.dead k i)
  arena : arenaTy (B.M.cx k).D (handTy (B.M.cx k) y) = false
  okGets : Ok (B.M.cx k) (gets y (putHand (B.M.cx k) (reset w i) x).1
        (B.M.cx k) (putCleanW (B.M.cx k) (reset w i) x e.gone)).2
  okStore : Ok (B.M.cx k) (wholePutPost (B.M.cx k) (reset w i) y x e.gone)
  side : ∀ g' s s' v z, Grown g g' →
        st.hand ρ x (pr.solo k x) = .ok (v,s) → rest (.vars e.gone ρ) s = .ok (z,s') →
        AtCore (B.M.cx k) g' ρ s' (putCleanW (B.M.cx k) (reset w i) x e.gone).f →
        Live B.M.S g' k ρ s' (B.M.dead k i) →
        Said g' ρ s' v (handTy (B.M.cx k) x) (putHand (B.M.cx k) (reset w i) x).1.v →
        Fits g'.S false g'.T v (handTy (B.M.cx k) x) →
        PutCaptureCoreSide (B.M.cx k) g' k ρ s' (putCleanW (B.M.cx k) (reset w i) x e.gone)
          (B.M.dead k i) y x v (putHand (B.M.cx k) (reset w i) x).1 w.f.nums
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : CoreGuardRule (B.M.cx k) ρ e (judgeAfter (B.M.cx k) i w).f
  selected : CoreSelectedRule (B.M.cx k) i w ρ e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem capturePut_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : CapturePutSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge := scoped_core_edge ih ent scope site.facts site.next (g := g) (ρ := ρ)
  exact put_whole_capture_event_core site.hf site.he site.hw site.fresh site.hj site.gone ha h.2.1 site.keptFull site.agree site.move site.sameTy site.okHand site.okClean site.clean site.arena site.okGets site.okStore site.side site.dead site.guard site.selected edge

structure OtherSwapSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  P : Place → Prop
  x : Nat
  old : Nat
  p : Place
  t : Ty
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .swap old p x
  fresh : e.anew = false
  hj : ((B.M.cx k).f.evs.getD i default).what = .swap old p x
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  agree : pr.solo k x = (B.M.cx k).D.own (handTy (B.M.cx k) x)
  move : pr.solo k x = true → HandMoveRule (B.M.cx k) g ρ st (reset w i) x
  okHand : Ok (B.M.cx k) (swapHandW (B.M.cx k) (reset w i) x).2
  other : swapWhole (B.M.cx k) p = none
  arena : arenaTy (B.M.cx k).D (swapThereW (B.M.cx k) (reset w i) x p).1.ty = false
  sameTy : handTy (B.M.cx k) x = t
  hT : ThereCoreFor (B.M.cx k) g ρ P
  hP : P p
  typeRead : ReadType (B.M.cx k) g ρ p t false
  okThere : Ok (B.M.cx k) (swapThereW (B.M.cx k) (reset w i) x p).2
  okWas : Ok (B.M.cx k) (swapWasW (B.M.cx k) (reset w i) x p).2
  codes : ∀ a s0 s v u, st.hand ρ x (pr.solo k x) = .ok (v,s0) → readP s0 ρ p = .ok (a,s,u) → Found' g ρ s a (swapThereW (B.M.cx k) (reset w i) x p).1 t false →
        s.read a = .ok u →
        SwapOldCodes g ρ s u
          (gatherJ (swapThereW (B.M.cx k) (reset w i) x p).1.at_ ([],[]) (B.M.cx k)
            (swapThereW (B.M.cx k) (reset w i) x p).2).1
  gatherReady : ∀ a s0 s v u, st.hand ρ x (pr.solo k x) = .ok (v,s0) → readP s0 ρ p = .ok (a,s,u) → Found' g ρ s a (swapThereW (B.M.cx k) (reset w i) x p).1 t false →
        s.read a = .ok u → SwapGatherReady g ρ s (swapThereW (B.M.cx k) (reset w i) x p).2.f
          (swapThereW (B.M.cx k) (reset w i) x p).1 a u
  okWrite : Ok (B.M.cx k) (swapWritten (B.M.cx k) (swapThereW (B.M.cx k) (reset w i) x p).1
        (swapHandW (B.M.cx k) (reset w i) x).1 (swapWasW (B.M.cx k) (reset w i) x p).1 (swapWasW (B.M.cx k) (reset w i) x p).2)
  okStore : Ok (B.M.cx k) (swapStored (B.M.cx k) (swapThereW (B.M.cx k) (reset w i) x p).1
        (swapHandW (B.M.cx k) (reset w i) x).1 (swapWasW (B.M.cx k) (reset w i) x p).1 (swapWasW (B.M.cx k) (reset w i) x p).2)
  okMark : Ok (B.M.cx k) (swapMarked (B.M.cx k) (swapThereW (B.M.cx k) (reset w i) x p).1
        (swapHandW (B.M.cx k) (reset w i) x).1 (swapWasW (B.M.cx k) (reset w i) x p).1 (swapWasW (B.M.cx k) (reset w i) x p).2 old)
  okBind : Ok (B.M.cx k) (swapMidW (B.M.cx k) (reset w i) old x p)
  side : ∀ a s0 s v u, st.hand ρ x (pr.solo k x) = .ok (v,s0) → readP s0 ρ p = .ok (a,s,u) →
        s.read a = .ok u → Found' g ρ s a (swapThereW (B.M.cx k) (reset w i) x p).1 t false →
        AtCore (B.M.cx k) g ρ s (swapWasW (B.M.cx k) (reset w i) x p).2.f →
        Live B.M.S g k ρ s (B.M.dead k i) →
        Said g ρ s v t (swapHandW (B.M.cx k) (reset w i) x).1.v → Fits g.S false g.T v t →
        Said g ρ s u t (swapWasW (B.M.cx k) (reset w i) x p).1.v → Fits g.S false g.T u t →
        SwapOtherCoreSide (B.M.cx k) g k ρ s a (swapThereW (B.M.cx k) (reset w i) x p).1 t
          (B.M.dead k i) (swapWasW (B.M.cx k) (reset w i) x p).2
          (swapHandW (B.M.cx k) (reset w i) x).1 (swapWasW (B.M.cx k) (reset w i) x p).1 old v u
  okClean : Ok (B.M.cx k) (cleanJ e.gone (B.M.cx k) (swapMidW (B.M.cx k) (reset w i) old x p)).2
  clean : ∀ g' r s, Grown g g' →
        AtCore (B.M.cx k) g' r s (swapMidW (B.M.cx k) (reset w i) old x p).f →
        Live B.M.S g' k r s (B.M.dead k i) →
        CoreCleanRule B.M.S (B.M.cx k) k rest g' r s (swapMidW (B.M.cx k) (reset w i) old x p) e.gone (B.M.dead k i)
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : ∀ r, CoreGuardRule (B.M.cx k) r e (judgeAfter (B.M.cx k) i w).f
  selected : ∀ r, CoreSelectedRule (B.M.cx k) i w r e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem otherSwap_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : OtherSwapSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge : ∀ ρ', CoreEdgeRule B.M.toForm rest k i w g ρ' :=
    fun _ => scoped_core_edge ih ent scope site.facts site.next
  exact swap_other_event_core site.hf site.he site.hw site.fresh site.hj site.gone ha h.2.1 site.agree site.move site.okHand site.other site.arena site.sameTy site.hT site.hP site.typeRead site.okThere site.okWas site.codes site.gatherReady site.okWrite site.okStore site.okMark site.okBind site.side site.okClean site.clean site.dead site.guard site.selected edge

structure WholeSwapSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  x : Nat
  old : Nat
  y : Nat
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .swap old ⟨.var y,[]⟩ x
  fresh : e.anew = false
  hj : ((B.M.cx k).f.evs.getD i default).what = .swap old ⟨.var y,[]⟩ x
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  agree : pr.solo k x = (B.M.cx k).D.own (handTy (B.M.cx k) x)
  move : pr.solo k x = true → HandMoveRule (B.M.cx k) g ρ st (reset w i) x
  okHand : Ok (B.M.cx k) (swapHandW (B.M.cx k) (reset w i) x).2
  mine : (B.M.cx k).f.mine.getD y true = true
  arena : arenaTy (B.M.cx k).D (swapThereW (B.M.cx k) (reset w i) x ⟨.var y,[]⟩).1.ty = false
  sameTy : handTy (B.M.cx k) x = handTy (B.M.cx k) y
  typeRead : ReadType (B.M.cx k) g ρ ⟨.var y,[]⟩ (handTy (B.M.cx k) y) false
  okThere : Ok (B.M.cx k) (swapThereW (B.M.cx k) (reset w i) x ⟨.var y,[]⟩).2
  okWas : Ok (B.M.cx k) (swapWasWholeW (B.M.cx k) (reset w i) x y).2
  ghostRule : ∀ s0 s v u a, st.hand ρ x (pr.solo k x) = .ok (v,s0) → readP s0 ρ ⟨.var y,[]⟩ = .ok (a,s,u) → AtCore (B.M.cx k) g ρ s (swapThereW (B.M.cx k) (reset w i) x ⟨.var y,[]⟩).2.f →
        Live B.M.S g k ρ s (B.M.dead k i) →
        SwapGhostRule (B.M.cx k) g ρ s (swapThereW (B.M.cx k) (reset w i) x ⟨.var y,[]⟩).2 y
          (swapHandW (B.M.cx k) (reset w i) x).1
  okGet : Ok (B.M.cx k) (swapReplacedW (B.M.cx k) (swapWasWholeW (B.M.cx k) (reset w i) x y).2
        y old (swapHandW (B.M.cx k) (reset w i) x).1 (swapWasWholeW (B.M.cx k) (reset w i) x y).1)
  okBind : Ok (B.M.cx k) (swapMidWholeW (B.M.cx k) (reset w i) old x y)
  side : ∀ s0 s o b v u, st.hand ρ x (pr.solo k x) = .ok (v,s0) →
        readP s0 ρ ⟨.var y,[]⟩ = .ok ({o := o},s,u) → ρ.lookup y = some o → s.objs[o]? = some b →
        AtCore (B.M.cx k) g ρ (swapGhost s o b) (swapWasWholeW (B.M.cx k) (reset w i) x y).2.f →
        Live B.M.S g k ρ (swapGhost s o b) (B.M.dead k i) →
        Fits g.S false g.T v (handTy (B.M.cx k) y) → Fits g.S false g.T b.val (handTy (B.M.cx k) y) →
        Said g ρ (swapGhost s o b) v (handTy (B.M.cx k) y) (swapHandW (B.M.cx k) (reset w i) x).1.v →
        Said g ρ (swapGhost s o b) b.val (handTy (B.M.cx k) y) (swapWasWholeW (B.M.cx k) (reset w i) x y).1.v →
        SwapWholeCoreSide (B.M.cx k) g k ρ s (swapWasWholeW (B.M.cx k) (reset w i) x y).2
          (B.M.dead k i) y old o b v (swapHandW (B.M.cx k) (reset w i) x).1 (swapWasWholeW (B.M.cx k) (reset w i) x y).1
  okClean : Ok (B.M.cx k) (cleanJ e.gone (B.M.cx k) (swapMidWholeW (B.M.cx k) (reset w i) old x y)).2
  clean : ∀ g' r s, Grown g g' →
        AtCore (B.M.cx k) g' r s (swapMidWholeW (B.M.cx k) (reset w i) old x y).f →
        Live B.M.S g' k r s (B.M.dead k i) →
        CoreCleanRule B.M.S (B.M.cx k) k rest g' r s (swapMidWholeW (B.M.cx k) (reset w i) old x y) e.gone (B.M.dead k i)
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : ∀ r, CoreGuardRule (B.M.cx k) r e (judgeAfter (B.M.cx k) i w).f
  selected : ∀ r, CoreSelectedRule (B.M.cx k) i w r e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem wholeSwap_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : WholeSwapSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge : ∀ ρ', CoreEdgeRule B.M.toForm rest k i w g ρ' :=
    fun _ => scoped_core_edge ih ent scope site.facts site.next
  exact swap_whole_event_core site.hf site.he site.hw site.fresh site.hj site.gone ha h.2.1 site.agree site.move site.okHand site.mine site.arena site.sameTy site.typeRead site.okThere site.okWas site.ghostRule site.okGet site.okBind site.side site.okClean site.clean site.dead site.guard site.selected edge

structure LastPutSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  room : Nat
  x : Nat
  p : Place
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .put (lastPlace p) x
  fresh : e.anew = false
  hj : ((B.M.cx k).f.evs.getD i default).what = .put (lastPlace p) x
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  shape : MorePlace p
  agree : pr.solo k x = (B.M.cx k).D.own (handTy (B.M.cx k) x)
  move : pr.solo k x = true → HandMoveRule (B.M.cx k) g ρ st (reset w i) x
  okHand : Ok (B.M.cx k) (putHand (B.M.cx k) (reset w i) x).2
  okClean : Ok (B.M.cx k) (putCleanW (B.M.cx k) (reset w i) x e.gone)
  clean : ∀ v s, st.hand ρ x (pr.solo k x) = .ok (v,s) →
        PutCarryCleanCore B.M.S (B.M.cx k) k rest g ρ s (putHand (B.M.cx k) (reset w i) x).2
          e.gone v (handTy (B.M.cx k) x) (putHand (B.M.cx k) (reset w i) x).1 (B.M.dead k i)
  arena : arenaTy (B.M.cx k).D (handTy (B.M.cx k) x) = false
  okFind : let wc := putCleanW (B.M.cx k) (reset w i) x e.gone
        Ok (B.M.cx k) (find (lastPlace p) false (B.M.cx k) wc).2
  okPrep : let c := B.M.cx k; let wc := putCleanW c (reset w i) x e.gone
        let (r,fw) := find (lastPlace p) false c wc; Ok c (putPrepW c r fw)
  okWrites : let c := B.M.cx k; let wc := putCleanW c (reset w i) x e.gone
        let (r,fw) := find (lastPlace p) false c wc
        Ok c (putWritesW c r (putHand c (reset w i) x).1 (putPrepW c r fw))
  okStores : let c := B.M.cx k; let wc := putCleanW c (reset w i) x e.gone
        let (r,fw) := find (lastPlace p) false c wc
        let bw := putBaseW c (lastPlace p) r (putWritesW c r (putHand c (reset w i) x).1 (putPrepW c r fw))
        Ok c (putStoresW c r (putHand c (reset w i) x).1 bw.1 bw.2)
  side : ∀ g' s s' v z, Grown g g' →
        st.hand ρ x (pr.solo k x) = .ok (v,s) → rest (.vars e.gone ρ) s = .ok (z,s') →
        AtCore (B.M.cx k) g' ρ s' (putCleanW (B.M.cx k) (reset w i) x e.gone).f →
        Live B.M.S g' k ρ s' (B.M.dead k i) →
        Said g' ρ s' v (handTy (B.M.cx k) x) (putHand (B.M.cx k) (reset w i) x).1.v →
        Fits g'.S false g'.T v (handTy (B.M.cx k) x) →
        PutLastCoreSide (B.M.cx k) g' ρ s' (putCleanW (B.M.cx k) (reset w i) x e.gone)
          p room (handTy (B.M.cx k) x) v (putHand (B.M.cx k) (reset w i) x).1
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : CoreGuardRule (B.M.cx k) ρ e (judgeAfter (B.M.cx k) i w).f
  selected : CoreSelectedRule (B.M.cx k) i w ρ e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem lastPut_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : LastPutSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge := scoped_core_edge ih ent scope site.facts site.next (g := g) (ρ := ρ)
  exact put_last_event_core site.hf site.he site.hw site.fresh site.hj site.gone ha h.2.1 site.shape site.agree site.move site.okHand site.okClean site.clean site.arena site.okFind site.okPrep site.okWrites site.okStores site.side site.dead site.guard site.selected edge

structure OrdinaryPutSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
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
  nested : p.way ≠ []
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
        PutOrdinaryCoreSide (B.M.cx k) g' ρ s' (putCleanW (B.M.cx k) (reset w i) x e.gone)
          p (handTy (B.M.cx k) x) v (putHand (B.M.cx k) (reset w i) x).1
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : CoreGuardRule (B.M.cx k) ρ e (judgeAfter (B.M.cx k) i w).f
  selected : CoreSelectedRule (B.M.cx k) i w ρ e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem ordinaryPut_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : OrdinaryPutSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge := scoped_core_edge ih ent scope site.facts site.next (g := g) (ρ := ρ)
  exact put_ordinary_event_core site.hf site.he site.hw site.fresh site.hj site.gone ha h.2.1 site.nested site.last site.agree site.move site.okHand site.okClean site.clean site.arena site.okFind site.okPrep site.okWrites site.okStores site.side site.dead site.guard site.selected edge

inductive PutSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) : Type
  | minePut : MinePutSite B pr rest k i ρ st g w → PutSite B pr rest k i ρ st g w
  | capturePut : CapturePutSite B pr rest k i ρ st g w → PutSite B pr rest k i ρ st g w
  | lastPut : LastPutSite B pr rest k i ρ st g w → PutSite B pr rest k i ρ st g w
  | ordinaryPut : OrdinaryPutSite B pr rest k i ρ st g w → PutSite B pr rest k i ρ st g w

theorem put_name_event {B : ScopedBoundary} {pr : Prog} (steady : Steady B pr)
    (sites : EventSites B pr .put (PutSite B pr)) : Theorems.event pr B.inv .put := by
  apply site_name_event steady sites
  intro rest n k i ρ st g w ih ent scope h site
  cases site with
  | minePut site => exact minePut_induction ih ent scope h site
  | capturePut site => exact capturePut_induction ih ent scope h site
  | lastPut site => exact lastPut_induction ih ent scope h site
  | ordinaryPut site => exact ordinaryPut_induction ih ent scope h site
inductive SwapSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) : Type
  | otherSwap : OtherSwapSite B pr rest k i ρ st g w → SwapSite B pr rest k i ρ st g w
  | wholeSwap : WholeSwapSite B pr rest k i ρ st g w → SwapSite B pr rest k i ρ st g w

theorem swap_name_event {B : ScopedBoundary} {pr : Prog} (steady : Steady B pr)
    (sites : EventSites B pr .swap (SwapSite B pr)) : Theorems.event pr B.inv .swap := by
  apply site_name_event steady sites
  intro rest n k i ρ st g w ih ent scope h site
  cases site with
  | otherSwap site => exact otherSwap_induction ih ent scope h site
  | wholeSwap site => exact wholeSwap_induction ih ent scope h site
#print axioms ordinaryPut_induction
#print axioms lastPut_induction
#print axioms minePut_induction
#print axioms capturePut_induction
#print axioms otherSwap_induction
#print axioms wholeSwap_induction
#print axioms put_name_event
#print axioms swap_name_event
end Ku.Event.Revised
