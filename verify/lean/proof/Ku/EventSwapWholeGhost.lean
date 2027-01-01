import Ku.EventSwapHeld
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def swapHeldW (w : W) (G : Judge.Got) : W :=
  {w with held := w.held ++ [G.v]}

theorem swapWasWhole_eq (c : Cx) (w : W) (y : Nat) (G : Judge.Got) :
    swapWasWholeJ ⟨.var y,[]⟩ G c w =
      (let taken := take ⟨.var y,[]⟩ true false c (swapHeldW w G)
       (taken.1,{taken.2 with held := w.held})) := rfl

/-- G/H/I local obligations for the ghost invalidation. The carried
new value's Off is *not* assumed here: Judge.held checks it during
actual moveOut. Old value's self-borrow restriction is explicit. -/
structure SwapGhostRule (c : Cx) (g : Call) (ρ : Env) (st : St) (w : W)
    (y : Nat) (G : Judge.Got) : Prop where
  lone : ∀ o, ρ.lookup y = some o → Lone g ρ y o
  oldOff : Off y (swapWasWholeJ ⟨.var y,[]⟩ G c w).1.v.loans
  aside : ∀ o b, ρ.lookup y = some o → st.objs[o]? = some b →
    Aside g ρ (swapGhost st o b) (swapWasWholeJ ⟨.var y,[]⟩ G c w).2.f

theorem swap_whole_ghost {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {d : List Nat} {w : W} {y : Nat}
    {v : Val} {G : Judge.Got} {t : Ty}
    (at_ : AtMore c g ρ st w.f) (live : Live S g k ρ st d)
    (newSaid : Said g ρ st v t G.v)
    (rule : SwapGhostRule c g ρ st w y G)
    (ok : Ok c (swapWasWholeJ ⟨.var y,[]⟩ G c w).2) :
    ∃ o b, ρ.lookup y = some o ∧ st.objs[o]? = some b ∧ b.live = true ∧
      st.var ρ y = .ok b.val ∧ b.val ≠ .none ∧
      Fits g.S false g.T b.val (handTy c y) ∧
      AtMore c g ρ (swapGhost st o b) (swapWasWholeJ ⟨.var y,[]⟩ G c w).2.f ∧
      Live S g k ρ (swapGhost st o b) d ∧
      Said g ρ (swapGhost st o b) b.val (handTy c y) (swapWasWholeJ ⟨.var y,[]⟩ G c w).1.v ∧
      (swapWasWholeJ ⟨.var y,[]⟩ G c w).1.v.has = .full ∧
      Said g ρ (swapGhost st o b) v t G.v := by
  let wH := swapHeldW w G
  let taken := take ⟨.var y,[]⟩ true false c wH
  have okTake : Ok c taken.2 := by
    rw [swapWasWhole_eq] at ok
    exact ok
  have okHand := swapTake_hand_ok okTake
  have before : Before c g ρ st wH := ⟨at_.cov,at_.typ,at_.tab⟩
  obtain ⟨o,b,ho,hb,hl,hr,hn,hfit,hcov,hs,hfull⟩ :=
    hand_said_before before (hand_full_ok okHand) okHand
  have he : taken.2 = (moveOut y false c (handMeta c wH y).2).2 := swapTake_state c wH y
  have okM : Ok c (moveOut y false c (handMeta c wH y).2).2 := he ▸ okTake
  have held : (handMeta c wH y).2.held = w.held ++ [G.v] :=
    handMeta_held (handMeta_ok okHand)
  have went := (tri_moveOut (c := c) (f := (handMeta c wH y).2.f)
    (H := w.held ++ [G.v]) (x := y) (over := false)).spec _ ⟨rfl,held⟩ okM
  have fEq : (swapWasWholeJ ⟨.var y,[]⟩ G c w).2.f = (moveOut y false c (handMeta c wH y).2).2.f := by
    rw [swapWasWhole_eq]; change taken.2.f = _; exact congrArg W.f he
  have Aeq : (swapWasWholeJ ⟨.var y,[]⟩ G c w).1.v = (hand y c wH).1.v := by
    rw [swapWasWhole_eq]; exact swapTake_value c wH y
  have offNew : Off y G.v.loans := went.2.2 G.v (by simp)
  have left := swapGhost_left hb
  have cov : Cov g ρ (swapGhost st o b) (swapWasWholeJ ⟨.var y,[]⟩ G c w).2.f := by
    rw [fEq]
    exact gone_cov hcov left (rule.lone o ho) at_.tab went.1 (fEq ▸ rule.aside o b ho hb)
  obtain ⟨typ,tab⟩ := swapGhost_typ_tab at_.typ at_.tab live.fine.mem ho (live.local_bound ho) hb
  have more : (swapWasWholeJ ⟨.var y,[]⟩ G c w).2.f.more = none := by
    rw [fEq]
    exact (tri_move_more_none (c := c) (x := y) (over := false)).spec _ trivial okM
  have oldGhost : Said g ρ (swapGhost st o b) b.val (handTy c y) (swapWasWholeJ ⟨.var y,[]⟩ G c w).1.v :=
    Ku.Event.said_after_move (Aeq.symm ▸ hs) left (rule.lone o ho) at_.tab rule.oldOff
  exact ⟨o,b,ho,hb,hl,hr,hn,hfit,AtMore.no_more ⟨cov,typ,tab⟩ more,swapGhost_live live hb,
    oldGhost,Aeq.symm ▸ hfull,Ku.Event.said_after_move newSaid left (rule.lone o ho) at_.tab offNew⟩

theorem swap_whole_more_none {c : Cx} {w : W} {y : Nat} {G : Judge.Got}
    (ok : Ok c (swapWasWholeJ ⟨.var y,[]⟩ G c w).2) :
    (swapWasWholeJ ⟨.var y,[]⟩ G c w).2.f.more = none := by
  rw [swapWasWhole_eq] at ok ⊢
  have ht : Ok c (take ⟨.var y,[]⟩ true false c (swapHeldW w G)).2 := ok
  rw [swapTake_state] at ht
  change (take ⟨.var y,[]⟩ true false c (swapHeldW w G)).2.f.more = _
  rw [swapTake_state]
  exact (tri_move_more_none (c := c) (x := y) (over := false)).spec _ trivial ht

#print axioms swap_whole_more_none
#print axioms swapWasWhole_eq
#print axioms swap_whole_ghost
end Ku.Event.Revised
