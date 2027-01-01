import Ku.EventSwapWholeAfterRead
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1500000

theorem readP_var_eq {st : St} {ρ : Env} {y o : Nat} {v : Val}
    (ho : ρ.lookup y = some o) (hr : st.var ρ y = .ok v) :
    readP st ρ ⟨.var y,[]⟩ = .ok ({o := o},st,v) := by
  have hr0 : st.read {o := o} = .ok v := by simpa [St.var,Env.obj,ho,bind,Got.bind] using hr
  simp [readP,St.place,St.at_,Env.obj,ho,hr0,bind,Got.bind,pure]

theorem readP_var_success {st s : St} {ρ : Env} {y o : Nat} {a : Base.At} {u : Val}
    (ho : ρ.lookup y = some o)
    (h : readP st ρ ⟨.var y,[]⟩ = .ok (a,s,u)) :
    a = {o := o} ∧ s = st ∧ st.var ρ y = .ok u := by
  unfold readP at h
  simp only [St.place,St.at_,Env.obj,ho,bind,Got.bind] at h
  cases hr : st.read {o := o} with
  | bad z => rw [hr] at h; cases h
  | stop => rw [hr] at h; cases h
  | ok v =>
    rw [hr] at h
    have eq := Base.Got.ok.inj h
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    exact ⟨rfl,rfl,by simp [St.var,Env.obj,ho,hr,bind,Got.bind]⟩

/-- The whole-variable nonarena case of the actual swap event. The
ghost slot is used only in the proof and is eliminated by its exact
write equality before invoking the actual continuation. -/
theorem swap_whole_event_live {pr : Prog} {rest : Rest} {fuel k i x old y : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {M : Form} {g : Call} {w : W}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .swap old ⟨.var y,[]⟩ x)
    (fresh : e.anew = false)
    (hj : ((M.cx k).f.evs.getD i default).what = .swap old ⟨.var y,[]⟩ x)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtMore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (agree : pr.solo k x = (M.cx k).D.own (handTy (M.cx k) x))
    (move : pr.solo k x = true → HandMoveRule (M.cx k) g ρ st (reset w i) x)
    (okHand : Ok (M.cx k) (swapHandW (M.cx k) (reset w i) x).2)
    (mine : (M.cx k).f.mine.getD y true = true)
    (arena : arenaTy (M.cx k).D (swapThereW (M.cx k) (reset w i) x ⟨.var y,[]⟩).1.ty = false)
    (sameTy : handTy (M.cx k) x = handTy (M.cx k) y)
    (typeRead : ReadType (M.cx k) g ρ ⟨.var y,[]⟩ (handTy (M.cx k) y) false)
    (okThere : Ok (M.cx k) (swapThereW (M.cx k) (reset w i) x ⟨.var y,[]⟩).2)
    (okWas : Ok (M.cx k) (swapWasWholeW (M.cx k) (reset w i) x y).2)
    (ghostRule : ∀ s, AtMore (M.cx k) g ρ s (swapThereW (M.cx k) (reset w i) x ⟨.var y,[]⟩).2.f →
      Live M.S g k ρ s (M.dead k i) →
      SwapGhostRule (M.cx k) g ρ s (swapThereW (M.cx k) (reset w i) x ⟨.var y,[]⟩).2 y
        (swapHandW (M.cx k) (reset w i) x).1)
    (okGet : Ok (M.cx k) (swapReplacedW (M.cx k) (swapWasWholeW (M.cx k) (reset w i) x y).2
      y old (swapHandW (M.cx k) (reset w i) x).1 (swapWasWholeW (M.cx k) (reset w i) x y).1))
    (okBind : Ok (M.cx k) (swapMidWholeW (M.cx k) (reset w i) old x y))
    (side : ∀ s o b v, ρ.lookup y = some o →
      AtMore (M.cx k) g ρ (swapGhost s o b) (swapWasWholeW (M.cx k) (reset w i) x y).2.f →
      Live M.S g k ρ (swapGhost s o b) (M.dead k i) →
      SwapWholeSide (M.cx k) g k ρ s (swapWasWholeW (M.cx k) (reset w i) x y).2
        (M.dead k i) y old o b v (swapHandW (M.cx k) (reset w i) x).1 (swapWasWholeW (M.cx k) (reset w i) x y).1)
    (okClean : Ok (M.cx k) (cleanJ e.gone (M.cx k) (swapMidWholeW (M.cx k) (reset w i) old x y)).2)
    (clean : ∀ g' r s, Grown g g' →
      AtMore (M.cx k) g' r s (swapMidWholeW (M.cx k) (reset w i) old x y).f →
      Live M.S g' k r s (M.dead k i) →
      MoreCleanRule M.S (M.cx k) k rest g' r s (swapMidWholeW (M.cx k) (reset w i) old x y) e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : ∀ r, GuardRule (M.cx k) r e (judgeAfter (M.cx k) i w).f)
    (selected : ∀ r, SelectedRule (M.cx k) i w r e)
    (edge : ∀ r, MoreEdgeRule M rest k i w g r) :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [Ku.Event.swap_machine hf he hw fresh]
  refine Safe.bind (hand_live_more (w := reset w i) h live agree okHand move) fun (v,s) hh hs => ?_
  obtain ⟨hat,hlive,hsaid,hfull,hfit,hne⟩ := hs
  dsimp only
  rw [swap_machine_read]
  let c := M.cx k
  let G := (swapHandW c (reset w i) x).1
  let was := swapWasWholeW c (reset w i) x y
  refine Safe.bind (swap_read_prefix hat hlive typeRead okThere) fun (a,s',u) hr ⟨same,hat',hlive',found,read,hnone,atNone,ty,oldfit⟩ => ?_
  obtain ⟨o,ho⟩ := typeRead.1
  obtain ⟨rfl,rfl,oldRead⟩ := readP_var_success ho hr
  have nb : u.isNone = false := by cases u <;> first | rfl | exact (hnone rfl).elim
  simp only [nb,Bool.false_eq_true,ite_false]
  let gr := ghostRule s' hat' hlive'
  have mine' : g.mine y = true := (hat'.typ.mine y).trans mine
  have newReady : ScalarReady (handTy c y) v := sameTy ▸ hand_scalar_ready h.toAt live hh
  have wr := swap_whole_after_read (S := M.S) (c := c) (g := g) (k := k) (ρ := ρ) (st := s')
    (d := M.dead k i) (w := (swapThereW c (reset w i) x ⟨.var y,[]⟩).2)
    (y := y) (old := old) (o := o) (v := v) (u := u) (G := G)
    hat' hlive' ho oldRead mine' (sameTy ▸ hfit) newReady (sameTy ▸ Ku.Event.same_said same hsaid) hfull gr
    okWas okGet okBind (fun b _ ha hl => side s' o b v ho ha hl)
  refine Safe.bind wr fun (sFinal,rFinal) hset ⟨g',grow,_,after',hliveFinal⟩ => ?_
  have eq := swap_after_whole hj gone mine arena
  exact done_more_live_dead grow after' hliveFinal okClean (clean g' rFinal sFinal grow after' hliveFinal)
    (congrArg W.f eq).symm dead (guard rFinal) (selected rFinal) (edge rFinal)
    (by intro p hn; rw [hw] at hn; cases hn)

#print axioms readP_var_success
#print axioms readP_var_eq
#print axioms swap_whole_event_live
end Ku.Event.Revised
