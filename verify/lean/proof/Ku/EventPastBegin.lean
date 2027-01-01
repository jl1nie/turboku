import Ku.EventPastSet
import Ku.EventLiveBegin
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000

theorem begin_more_none {c : Cx} {x : Nat} {v : Val} :
    Tri c (fun _ => True) (beginJ x v) fun _ w => w.f.more = none := by
  unfold beginJ
  refine by_seq (tri_upd (fun _ _ => trivial)) fun _ => ?_
  refine by_seq (tri_upd (fun _ _ => trivial)) fun _ => ?_
  have h : Tri c (fun _ => True) (act {loc := .var x} .gone) fun _ w => w.f.more = none :=
    tri_act (F := fun _ => True) (G := fun f => f.more = none)
      (fun _ _ _ => by simp [Cx.actOn])
  exact tri_bind h fun _ => tri_upd fun _ h => h

theorem event_begin_core {pr : Prog} {rest : Rest} {fuel k i x : Nat}
    {fn : Fun} {e : Ev} {v : Val} {ρ : Env} {st : St} {M : Form} {g : Call} {w : W}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .begin_ x v) (hj : ((M.cx k).f.evs.getD i default).what = .begin_ x v)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (init : v = beginValue g.S.D (g.S.ty k x))
    (zeroCheck : (Mean.hasArray g.S.D (g.S.ty k x) && !Mean.unmade g.S.D Defs.deep (g.S.ty k x)) = true → zeroReady g.S.D Defs.deep (g.S.ty k x) = true)
    (world : g.S.ty k x = handTy (M.cx k) x)
    (mine : g.mine x = true) (hx : x < w.f.vs.size)
    (outs : NoVarOuts w.f)
    (oldAside : Aside (newVarG g k x) ρ st w.f)
    (ok : Ok (M.cx k) ((beginJ x v (M.cx k)) (reset w i)).2)
    (aside : Aside (newVarG g k x) (newEnv ρ st x) (newSt st v) ((beginJ x v (M.cx k)) (reset w i)).2.f)
    (okClean : Ok (M.cx k) ((cleanJ e.gone (M.cx k)) ((beginJ x v (M.cx k)) (reset w i)).2).2)
    (clean : CoreCleanRule M.S (M.cx k) k rest (newVarG g k x) (newEnv ρ st x) (newSt st v)
      ((beginJ x v (M.cx k)) (reset w i)).2 e.gone ((M.dead k i).filter (· != x)))
    (dead : DeadEdges M k e ((M.dead k i).filter (· != x)))
    (guard : CoreGuardRule (M.cx k) (newEnv ρ st x) e (judgeAfter (M.cx k) i w).f)
    (selected : CoreSelectedRule (M.cx k) i w (newEnv ρ st x) e)
    (edge : CoreEdgeRule M rest k i w g (newEnv ρ st x)) :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  obtain ⟨fitWeak,fit⟩ := begin_value_fits (T := g.T) zeroCheck
  rw [← init] at fitWeak fit
  have ready : ScalarReady (g.S.ty k x) v := by
    rw [init]
    exact begin_value_scalar _ _
  obtain ⟨hr,hcode⟩ := begin_value_refs_codes g.S.D (g.S.ty k x)
  rw [← init] at hr hcode
  let U := g.T.push ⟨g.S.ty k x,false,false⟩
  have le : Objs.le g.T U := Objs.le_push
  have oldCov := grown_cov le live.fine.mem h.cov (fun p a h => live.asked_bound h) oldAside
  have oldTyp := h.typ.grow (U := U) le live.fine.mem (fun x o h => (live.fine.env x o h).1)
    (fun x d r h => Nat.lt_of_lt_of_le (live.outs_before x d r h) live.base_le)
    (Nat.le_trans live.globals_le live.base_le) (push_kinds_core h.typ _ (by simp))
  have oldTab := grown_tab le live.fine.mem h.tab
  have bound' : NewBoundary (newVarG g k x) ρ st :=
    ⟨live.toLiveBase.boundary.vars,live.toLiveBase.boundary.outs,live.toLiveBase.boundary.globs⟩
  have kind : U st.objs.length = ⟨g.S.ty k x,false,false⟩ := by rw [live.fine.mem.size]; simp [U,Objs.push]
  have slot : NewSlot (M.cx k) (newVarG g k x) st x v := by
    refine ⟨?_,?_,?_,?_⟩
    · change (U st.objs.length).ty = handTy (M.cx k) x; rw [kind,world]
    · change (U st.objs.length).node = false; rw [kind]
    · change (U st.objs.length).text = false; rw [kind]
    · intro hn; change Fits g.S false U v (U st.objs.length).ty; rw [kind]; exact fits_le le (fit hn)
  have grow : Grown g (newVarG g k x) := ⟨U,rfl,le⟩
  have hl := live.new_env grow (new_fine_push live.fine fitWeak) mine ready
  have begun := (tri_begin (c := M.cx k) (f := w.f) (H := w.held) (x := x) (v := v)).spec (reset w i) ⟨rfl,rfl⟩ ok
  rw [begin_machine hf he hw]
  exact done_core_live_dead (w := w) (i := i) grow
    ⟨new_begin_rebind oldCov hx bound' hr hcode begun.1 (noVar_off outs) aside,
      new_typ_core oldTyp slot,new_tab oldTab bound',More.none (begin_more_none.spec (reset w i) trivial ok)⟩ hl okClean clean
    (congrArg W.f (begin_after hj gone).symm) dead guard selected edge
    (by intro p hp; rw [hw] at hp; cases hp)

#print axioms begin_more_none
#print axioms event_begin_core
end Ku.Event.Revised
