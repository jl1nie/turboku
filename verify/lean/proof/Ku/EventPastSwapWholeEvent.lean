import Ku.EventPastSwapWhole
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 3000000

theorem swap_whole_event_core {pr : Prog} {rest : Rest} {fuel k i x old y : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {M : Form} {g : Call} {w : W}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .swap old ⟨.var y,[]⟩ x)
    (fresh : e.anew = false)
    (hj : ((M.cx k).f.evs.getD i default).what = .swap old ⟨.var y,[]⟩ x)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (agree : pr.solo k x = (M.cx k).D.own (handTy (M.cx k) x))
    (move : pr.solo k x = true → HandMoveRule (M.cx k) g ρ st (reset w i) x)
    (okHand : Ok (M.cx k) (swapHandW (M.cx k) (reset w i) x).2)
    (mine : (M.cx k).f.mine.getD y true = true)
    (arena : arenaTy (M.cx k).D (swapThereW (M.cx k) (reset w i) x ⟨.var y,[]⟩).1.ty = false)
    (sameTy : handTy (M.cx k) x = handTy (M.cx k) y)
    (typeRead : ReadType (M.cx k) g ρ ⟨.var y,[]⟩ (handTy (M.cx k) y) false)
    (okThere : Ok (M.cx k) (swapThereW (M.cx k) (reset w i) x ⟨.var y,[]⟩).2)
    (okWas : Ok (M.cx k) (swapWasWholeW (M.cx k) (reset w i) x y).2)
    (ghostRule : ∀ s0 s v u a, st.hand ρ x (pr.solo k x) = .ok (v,s0) → readP s0 ρ ⟨.var y,[]⟩ = .ok (a,s,u) → AtCore (M.cx k) g ρ s (swapThereW (M.cx k) (reset w i) x ⟨.var y,[]⟩).2.f →
      Live M.S g k ρ s (M.dead k i) →
      SwapGhostRule (M.cx k) g ρ s (swapThereW (M.cx k) (reset w i) x ⟨.var y,[]⟩).2 y
        (swapHandW (M.cx k) (reset w i) x).1)
    (okGet : Ok (M.cx k) (swapReplacedW (M.cx k) (swapWasWholeW (M.cx k) (reset w i) x y).2
      y old (swapHandW (M.cx k) (reset w i) x).1 (swapWasWholeW (M.cx k) (reset w i) x y).1))
    (okBind : Ok (M.cx k) (swapMidWholeW (M.cx k) (reset w i) old x y))
    (side : ∀ s0 s o b v u, st.hand ρ x (pr.solo k x) = .ok (v,s0) →
      readP s0 ρ ⟨.var y,[]⟩ = .ok ({o := o},s,u) → ρ.lookup y = some o → s.objs[o]? = some b →
      AtCore (M.cx k) g ρ (swapGhost s o b) (swapWasWholeW (M.cx k) (reset w i) x y).2.f →
      Live M.S g k ρ (swapGhost s o b) (M.dead k i) →
      Fits g.S false g.T v (handTy (M.cx k) y) → Fits g.S false g.T b.val (handTy (M.cx k) y) →
      Said g ρ (swapGhost s o b) v (handTy (M.cx k) y) (swapHandW (M.cx k) (reset w i) x).1.v →
      Said g ρ (swapGhost s o b) b.val (handTy (M.cx k) y) (swapWasWholeW (M.cx k) (reset w i) x y).1.v →
      SwapWholeCoreSide (M.cx k) g k ρ s (swapWasWholeW (M.cx k) (reset w i) x y).2
        (M.dead k i) y old o b v (swapHandW (M.cx k) (reset w i) x).1 (swapWasWholeW (M.cx k) (reset w i) x y).1)
    (okClean : Ok (M.cx k) (cleanJ e.gone (M.cx k) (swapMidWholeW (M.cx k) (reset w i) old x y)).2)
    (clean : ∀ g' r s, Grown g g' →
      AtCore (M.cx k) g' r s (swapMidWholeW (M.cx k) (reset w i) old x y).f →
      Live M.S g' k r s (M.dead k i) →
      CoreCleanRule M.S (M.cx k) k rest g' r s (swapMidWholeW (M.cx k) (reset w i) old x y) e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : ∀ r, CoreGuardRule (M.cx k) r e (judgeAfter (M.cx k) i w).f)
    (selected : ∀ r, CoreSelectedRule (M.cx k) i w r e)
    (edge : ∀ r, CoreEdgeRule M rest k i w g r) :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [Ku.Event.swap_machine hf he hw fresh]
  refine Safe.bind (hand_live_core (w := reset w i) h live agree okHand move) fun (v,s) hh hs => ?_
  obtain ⟨hat,hlive,hsaid,hfull,hfit,hne⟩ := hs
  dsimp only
  rw [swap_machine_read]
  let c := M.cx k
  let G := (swapHandW c (reset w i) x).1
  let was := swapWasWholeW c (reset w i) x y
  refine Safe.bind (swap_read_prefix_core hat hlive there_core_no_to (by simp) typeRead okThere) fun (a,s',u) hr ⟨same,hat',hlive',found,read,hnone,atNone,ty,oldfit⟩ => ?_
  obtain ⟨o,ho⟩ := typeRead.1
  obtain ⟨rfl,rfl,oldRead⟩ := readP_var_success ho hr
  have nb : u.isNone = false := by cases u <;> first | rfl | exact (hnone rfl).elim
  simp only [nb,Bool.false_eq_true,ite_false]
  let gr := ghostRule s' s' v u {o := o} hh hr hat' hlive'
  have mine' : g.mine y = true := (hat'.typ.mine y).trans mine
  have newReady : ScalarReady (handTy c y) v := sameTy ▸ hand_scalar_ready_core h live hh
  have wr := swap_whole_after_read_core (S := M.S) (c := c) (g := g) (k := k) (ρ := ρ) (st := s')
    (d := M.dead k i) (w := (swapThereW c (reset w i) x ⟨.var y,[]⟩).2)
    (y := y) (old := old) (o := o) (v := v) (u := u) (G := G)
    hat' hlive' ho oldRead mine' (sameTy ▸ hfit) newReady (sameTy ▸ Ku.Event.same_said same hsaid) hfull gr
    okWas okGet okBind (fun b hb ha hl oldFit oldSaid newSaid => side s' s' o b v u hh hr ho hb ha hl (sameTy ▸ hfit) oldFit newSaid oldSaid)
  refine Safe.bind wr fun (sFinal,rFinal) hset ⟨g',grow,_,after',hliveFinal⟩ => ?_
  have eq := swap_after_whole hj gone mine arena
  exact done_core_live_dead grow after' hliveFinal okClean (clean g' rFinal sFinal grow after' hliveFinal)
    (congrArg W.f eq).symm dead (guard rFinal) (selected rFinal) (edge rFinal)
    (by intro p hn; rw [hw] at hn; cases hn)


#print axioms swap_whole_event_core
end Ku.Event.Revised
