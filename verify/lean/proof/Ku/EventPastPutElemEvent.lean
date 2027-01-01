import Ku.EventPastPutElemAfter
import Ku.EventPastPutWholeEvent
import Ku.EventPutElemLive
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2500000

structure PutElemCoreSide (c : Cx) (g : Call) (ρ : Env) (st : St) (w : W)
    (p : Place) (i : Idx) (t u : Ty) (bare : Bool) (v : Val) (G : Judge.Got) : Prop where
  ty : ReadType c g ρ p t bare
  elemTy : stepTy g.S.D (t,bare) (.elem i) = some (u,false)
  idxTy : okIdx c i
  ready : IdxReady w.f i
  findReady : FindReady w.f p
  rootFull : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full
  rely : Rely c g ρ
  apart : ∀ q ∈ (find (elemPlace p i) false c w).1.at_, Apart c g ρ q (turns g.S.D u)
  node : ∀ a s, st.place ρ (elemPlace p i) true = .ok (a,s) → (g.T a.o).node = true → ∀ r ∈ refs v, There st r ∧ Firm g r
  aside : ∀ a s s', st.place ρ (elemPlace p i) true = .ok (a,s) →
    (s.loses (match s.read a with | .ok u => u | _ => .none)).write a v = .ok s' →
    Aside g ρ s' (ordinaryPutAfterClean c w (elemPlace p i) G).f

theorem put_elem_event_core {pr : Prog} {rest : Rest} {fuel k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {M : Form} {g : Call}
    {w : W} {p : Place} {idx : Idx} {t : Ty} {bare : Bool}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .put (elemPlace p idx) x)
    (fresh : e.anew = false)
    (hj : ((M.cx k).f.evs.getD i default).what = .put (elemPlace p idx) x)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (notNear : idx ≠ .near)
    (agree : pr.solo k x = (M.cx k).D.own (handTy (M.cx k) x))
    (move : pr.solo k x = true → HandMoveRule (M.cx k) g ρ st (reset w i) x)
    (okHand : Ok (M.cx k) (putHand (M.cx k) (reset w i) x).2)
    (okClean : Ok (M.cx k) (putCleanW (M.cx k) (reset w i) x e.gone))
    (clean : ∀ v s, st.hand ρ x (pr.solo k x) = .ok (v,s) →
      PutCarryCleanCore M.S (M.cx k) k rest g ρ s (putHand (M.cx k) (reset w i) x).2
        e.gone v (handTy (M.cx k) x) (putHand (M.cx k) (reset w i) x).1 (M.dead k i))
    (arena : arenaTy (M.cx k).D (handTy (M.cx k) x) = false)
    (okFind : let wc := putCleanW (M.cx k) (reset w i) x e.gone
      Ok (M.cx k) (find p false (M.cx k) wc).2)
    (okPrep : let c := M.cx k; let wc := putCleanW c (reset w i) x e.gone
      let (r,fw) := find (elemPlace p idx) false c wc; Ok c (putPrepW c r fw))
    (okWrites : let c := M.cx k; let wc := putCleanW c (reset w i) x e.gone
      let (r,fw) := find (elemPlace p idx) false c wc
      Ok c (putWritesW c r (putHand c (reset w i) x).1 (putPrepW c r fw)))
    (okStores : let c := M.cx k; let wc := putCleanW c (reset w i) x e.gone
      let (r,fw) := find (elemPlace p idx) false c wc
      let bw := putBaseW c (elemPlace p idx) r (putWritesW c r (putHand c (reset w i) x).1 (putPrepW c r fw))
      Ok c (putStoresW c r (putHand c (reset w i) x).1 bw.1 bw.2))
    (side : ∀ g' s s' v z, Grown g g' →
      st.hand ρ x (pr.solo k x) = .ok (v,s) → rest (.vars e.gone ρ) s = .ok (z,s') →
      AtCore (M.cx k) g' ρ s' (putCleanW (M.cx k) (reset w i) x e.gone).f →
      Live M.S g' k ρ s' (M.dead k i) →
      Said g' ρ s' v (handTy (M.cx k) x) (putHand (M.cx k) (reset w i) x).1.v →
      Fits g'.S false g'.T v (handTy (M.cx k) x) →
      PutElemCoreSide (M.cx k) g' ρ s' (putCleanW (M.cx k) (reset w i) x e.gone)
        p idx t (handTy (M.cx k) x) bare v (putHand (M.cx k) (reset w i) x).1)
    (dead : DeadEdges M k e (M.dead k i))
    (guard : CoreGuardRule (M.cx k) ρ e (judgeAfter (M.cx k) i w).f)
    (selected : CoreSelectedRule (M.cx k) i w ρ e)
    (edge : CoreEdgeRule M rest k i w g ρ) :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [Ku.Event.put_machine hf he hw fresh]
  refine Safe.bind (hand_live_core (w := reset w i) h live agree okHand move) fun (v,s) hh hs => ?_
  obtain ⟨hat,hlive,hsaid,hfull,hfit,hnone⟩ := hs
  simp only [ordinary_kept (p := elemPlace p idx) (by simp [elemPlace]),bind,Got.bind]
  refine Safe.bind (clean v s hh hat hlive hsaid hfit hfull okClean) fun (z,s') hc ⟨g',hg,hat',hlive',hsaid',hfit'⟩ => ?_
  let r := side g' s s' v z hg hh hc hat' hlive' hsaid' hfit'
  let suffix :=  elem_put_after_clean_core hat' hlive' r.ty r.elemTy r.idxTy r.ready notNear r.findReady r.rootFull hfit' hsaid' hfull r.rely
    okFind arena okPrep okWrites okStores r.apart r.node r.aside
  have eq : judgeAfter (M.cx k) i w = ordinaryPutAfterClean (M.cx k) (putCleanW (M.cx k) (reset w i) x e.gone) (elemPlace p idx) (putHand (M.cx k) (reset w i) x).1 := by
    rw [put_after hj (by simp [elemPlace]) gone,ordinaryPut_after]
  have cont : ∀ s'', AtCore (M.cx k) g' ρ s'' (ordinaryPutAfterClean (M.cx k) (putCleanW (M.cx k) (reset w i) x e.gone) (elemPlace p idx) (putHand (M.cx k) (reset w i) x).1).f →
      Live M.S g' k ρ s'' (M.dead k i) → Safe (onE rest k e s'' ρ) fun (v,s) => M.Ret k g v s := by
    intro s'' hat'' hlive''
    exact on_core_live_dead hg ((congrArg W.f eq).symm ▸ hat'') hlive'' dead guard selected edge
      (by intro q hbad; rw [hw] at hbad; cases hbad)
  have hlocal := Safe.bind suffix (fun s'' _ ⟨hat'',hlive''⟩ => cont s'' hat'' hlive'')
  cases hp : s'.place ρ (elemPlace p idx) true with
  | bad why => simpa [bind,Got.bind,hp] using hlocal
  | stop => trivial
  | ok as =>
    cases as with
    | mk a s0 =>
      cases hr : s0.read a <;> simpa only [bind,Got.bind,hp,hr] using hlocal

#print axioms put_elem_event_core
end Ku.Event.Revised
