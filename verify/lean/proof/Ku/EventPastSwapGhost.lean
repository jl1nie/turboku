import Ku.EventPastSwapOther
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2500000

theorem swapGhost_typ_tab_core {c : Cx} {g : Call} {ρ : Env} {st : St} {o x : Nat} {b : Obj}
    (h : TypCore c g ρ st) (tab : Tab c g ρ st)
    (mem : Mem g.S g.T st) (hx : ρ.lookup x = some o)
    (local_ : g.globs ≤ o) (hb : st.objs[o]? = some b) :
    TypCore c g ρ (swapGhost st o b) ∧ Tab c g ρ (swapGhost st o b) := by
  let s := swapGhost st o b
  have newMem := swapGhost_mem mem hb
  have left := swapGhost_left hb
  have last := swapGhost_lasts hb
  have typed : Typed g.S g.T s := by
    refine ⟨?_,newMem.node,fun i z hz ht => (newMem.text i z hz ht).1⟩
    intro i z hz
    by_cases e : i = o
    · subst i
      change (swapGhost st o b).objs[o]? = some z at hz
      rw [swapGhost_slot hb] at hz
      cases hz
      exact .inl rfl
    · rw [left.else_ e] at hz
      exact h.typed.fits i z hz
  have typ : TypCore c g ρ s := by
    refine {h with typed := typed,full := ?_,first := ?_}
    · intro n hn
      obtain ⟨b,hb,hl,hv⟩ := h.full n hn
      exact ⟨b,by rw [left.else_ (by omega)]; exact hb,hl,hv⟩
    · obtain ⟨b,hb,hl⟩ := h.first
      obtain ⟨b',hb',_,_,_⟩ := left.objs 0 b hb
      exact ⟨b',hb',(last 0 b b' hb hb').trans hl⟩
  have tab' : Tab c g ρ s := by
    refine {tab with globs := ?_,nodes := ?_}
    · intro n v hv r hr
      obtain ⟨j,b,hi,hb,hl,hv⟩ := hv
      have hn : j ≠ o := by obtain ⟨rfl,hj⟩ := hi; omega
      rw [left.else_ hn] at hb
      exact tab.globs n v ⟨j,b,hi,hb,hl,hv⟩ r hr
    · intro v hv r hr
      obtain ⟨j,b,hi,hb,hl,hv⟩ := hv
      have hn : j ≠ o := by
        intro e
        obtain ⟨b',hb',ha⟩ := hi
        have no : (g.T j).node = true := (newMem.node j b' hb').mpr (by simpa using ha)
        rw [e,(h.vars x o hx).2] at no; cases no
      have old := left_ofNode_back (r := ⟨j,[],false,none,0,false⟩) left hi
      rw [left.else_ hn] at hb
      exact tab.nodes v ⟨j,b,old,hb,hl,hv⟩ r hr
  exact ⟨typ,tab'⟩


theorem swap_whole_ghost_core {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {d : List Nat} {w : W} {y : Nat}
    {v : Val} {G : Judge.Got} {t : Ty}
    (at_ : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (newSaid : Said g ρ st v t G.v)
    (rule : SwapGhostRule c g ρ st w y G)
    (ok : Ok c (swapWasWholeJ ⟨.var y,[]⟩ G c w).2) :
    ∃ o b, ρ.lookup y = some o ∧ st.objs[o]? = some b ∧ b.live = true ∧
      st.var ρ y = .ok b.val ∧ b.val ≠ .none ∧
      Fits g.S false g.T b.val (handTy c y) ∧
      AtCore c g ρ (swapGhost st o b) (swapWasWholeJ ⟨.var y,[]⟩ G c w).2.f ∧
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
  obtain ⟨o,b,ho,hb,hl,hr,hn,hfit,hcov,hs,hfull⟩ :=
    hand_said_before_core (w := wH) at_ (hand_full_ok okHand) okHand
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
  obtain ⟨typ,tab⟩ := swapGhost_typ_tab_core at_.typ at_.tab live.fine.mem ho (live.local_bound ho) hb
  have more : (swapWasWholeJ ⟨.var y,[]⟩ G c w).2.f.more = none := by
    rw [fEq]
    exact (tri_move_more_none (c := c) (x := y) (over := false)).spec _ trivial okM
  have oldGhost : Said g ρ (swapGhost st o b) b.val (handTy c y) (swapWasWholeJ ⟨.var y,[]⟩ G c w).1.v :=
    Ku.Event.said_after_move (Aeq.symm ▸ hs) left (rule.lone o ho) at_.tab rule.oldOff
  exact ⟨o,b,ho,hb,hl,hr,hn,hfit,⟨cov,typ,tab,More.none more⟩,swapGhost_live live hb,
    oldGhost,Aeq.symm ▸ hfull,Ku.Event.said_after_move newSaid left (rule.lone o ho) at_.tab offNew⟩


#print axioms swapGhost_typ_tab_core
#print axioms swap_whole_ghost_core
end Ku.Event.Revised
