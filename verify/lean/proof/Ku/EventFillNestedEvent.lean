import Ku.EventFillNestedLive
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem fill_after_general {c : Cx} {i : Nat} {w : W} {e : Ev} {x : Nat} {p : Place}
    (hj : (c.f.evs.getD i default).what = .fill p x)
    (gone : c.f.gone.map (·.getD i []) = some e.gone) :
    judgeAfter c i w = (cleanJ e.gone c (fillPost c (hand x c (reset w i)).2
      p (hand x c (reset w i)).1)).2 := by
  unfold judgeAfter reset
  rw [gone,fill_judge hj e.gone]
  unfold fillPost fillFind
  simp only [bind,ReaderT.bind,StateT.bind,ReaderT.run,StateT.run]
  generalize h0 : hand x c {w with gone := [],ends := false,now := i} = h
  obtain ⟨G,s⟩ := h
  generalize h1 : find p false c s = z
  obtain ⟨r,s'⟩ := z
  generalize h2 : fillStores r G p c s' = z'
  obtain ⟨_,s''⟩ := z'
  simp only [h1,h2]

structure FillNestedSide (c : Cx) (g : Call) (ρ : Env) (st : St) (w : W)
    (p : Place) (t : Ty) (G : Judge.Got) (v : Val) : Prop where
  rootFull : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full
  nested : ∀ a s, st.place ρ p = .ok (a,s) → a.way ≠ []
  rely : Rely c g ρ
  free : FillFree c (fillFind c w p).1.at_ (turns g.S.D t) (fillFind c w p).2.f
  apart : ∀ q ∈ (fillFind c w p).1.at_, Apart c g ρ q (turns g.S.D t)
  freeV : ∀ q ∈ (fillFind c w p).1.at_, Free c q (turns g.S.D t) G.v.loans
  node : ∀ a s, st.place ρ p = .ok (a,s) → (g.T a.o).node = true → ∀ r ∈ refs v, There s r ∧ Firm g r
  outSafe : ∀ a s, st.place ρ p = .ok (a,s) → WriteOutSafe c g s a v
  aside : ∀ a s s', st.place ρ p = .ok (a,s) → s.write a v = .ok s' → Aside g ρ s' (fillPost c w p G).f
  more : w.f.more = none

theorem event_fill_nested_live {M : Form} {pr : Prog} {rest : Rest} {fuel k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {g : Call} {w : W} {p : Place}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .fill p x)
    (hj : ((M.cx k).f.evs.getD i default).what = .fill p x)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtMore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (agree : pr.solo k x = (M.cx k).D.own (handTy (M.cx k) x))
    (move : pr.solo k x = true → HandMoveRule (M.cx k) g ρ st (reset w i) x)
    (okHand : Ok (M.cx k) (fillH (M.cx k) i x w).2)
    (ty : ReadType (M.cx k) g ρ p (handTy (M.cx k) x) false)
    (okFind : Ok (M.cx k) (fillFind (M.cx k) (fillH (M.cx k) i x w).2 p).2)
    (okStores : Ok (M.cx k) (fillPost (M.cx k) (fillH (M.cx k) i x w).2 p (fillH (M.cx k) i x w).1))
    (side : ∀ v s, st.hand ρ x (pr.solo k x) = .ok (v,s) →
      AtMore (M.cx k) g ρ s (fillH (M.cx k) i x w).2.f → Live M.S g k ρ s (M.dead k i) →
      FillNestedSide (M.cx k) g ρ s (fillH (M.cx k) i x w).2 p (handTy (M.cx k) x) (fillH (M.cx k) i x w).1 v)
    (okClean : Ok (M.cx k) (cleanJ e.gone (M.cx k) (fillPost (M.cx k) (fillH (M.cx k) i x w).2 p (fillH (M.cx k) i x w).1)).2)
    (clean : ∀ s, MoreCleanRule M.S (M.cx k) k rest g ρ s
      (fillPost (M.cx k) (fillH (M.cx k) i x w).2 p (fillH (M.cx k) i x w).1) e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : GuardRule (M.cx k) ρ e (judgeAfter (M.cx k) i w).f)
    (selected : SelectedRule (M.cx k) i w ρ e)
    (edge : MoreEdgeRule M rest k i w g ρ) :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [fill_machine hf he hw]
  refine Safe.bind (hand_live_more (w := reset w i) h live agree okHand move) fun (v,s) hh ⟨ha,hl,hs,hfull,hfit,_⟩ => ?_
  let ss := side v s hh ha hl
  have wr := fill_nested_place_live ha hl ty ss.rootFull hs hfit hfull okFind okStores ss.nested
    ss.rely ss.free ss.apart ss.freeV ss.node ss.outSafe ss.aside ss.more
  have eq := fill_after_general (w := w) hj gone
  dsimp only
  exact Ku.Event.Safe.bind_then_pair
    (r := s.place ρ p) (f := fun a s => s.write a v) (g := fun s => doneE rest k e s ρ)
    (P := fun s => AtMore (M.cx k) g ρ s (fillPost (M.cx k) (fillH (M.cx k) i x w).2 p (fillH (M.cx k) i x w).1).f ∧ Live M.S g k ρ s (M.dead k i))
    wr fun s' ⟨ha',hl'⟩ =>
    done_more_live_dead (Grown.refl g) ha' hl' okClean (clean s') (congrArg W.f eq).symm dead guard selected edge
      (by intro q hn; rw [hw] at hn; cases hn)

#print axioms fill_after_general
#print axioms event_fill_nested_live
end Ku.Event.Revised
