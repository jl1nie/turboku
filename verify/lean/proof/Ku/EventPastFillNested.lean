import Ku.EventPastFillSwap
import Ku.EventPastHand
import Ku.EventFillNestedEvent
import Ku.EventFindBeforeReset
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2000000

/-- Old=false permits any typed path; otherwise the currently proved
reader covers paths without dereference. The remaining E case is
old=true with actual .to, not an assumption about the poststate. -/
def FindReady (f : Fact) (p : Place) : Prop := .to ∉ p.way ∨ f.old = false

theorem tri_find_core_ready {c : Cx} {g : Call} {ρ : Env} {st : St}
    {f : Fact} {p : Place} {t : Ty} {b : Bool}
    (hb : Tab c g ρ st) (ht : TypCore c g ρ st) (hc : Cov g ρ st f)
    (ty : ReadType c g ρ p t b) (ready : FindReady f p)
    (full : ∀ x, p.root = .var x → (f.vs.getD x {}).has = .full) :
    Tri c (fun w => w.f = f) (find p) fun r w => w.f = f ∧ Finds g ρ st p r t b := by
  obtain ⟨hr,hs,hi⟩ := ty
  rcases ready with h | h
  · exact tri_find_no_to hb ht hc hr hs h hi full
  · exact tri_find_before_reset hb ht hc hr hs h hi full

theorem fill_nested_place_core {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {d : List Nat} {w : W} {v : Val} {G : Judge.Got}
    {p : Place} {t : Ty}
    (at_ : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (ty : ReadType c g ρ p t false) (readReady : FindReady w.f p)
    (rootFull : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full)
    (said : Said g ρ st v t G.v) (fit : Fits g.S false g.T v t) (full : G.v.has = .full)
    (okFind : Ok c (fillFind c w p).2)
    (okStores : Ok c (fillPost c w p G))
    (nested : ∀ a s, st.place ρ p = .ok (a,s) → a.way ≠ [])
    (rely : Rely c g ρ)
    (free : FillFree c (fillFind c w p).1.at_ (turns g.S.D t) (fillFind c w p).2.f)
    (apart : ∀ q ∈ (fillFind c w p).1.at_, Apart c g ρ q (turns g.S.D t))
    (freeV : ∀ q ∈ (fillFind c w p).1.at_, Free c q (turns g.S.D t) G.v.loans)
    (node : ∀ a s, st.place ρ p = .ok (a,s) → (g.T a.o).node = true → ∀ r ∈ refs v, There s r ∧ Firm g r)
    (aside : ∀ a s s', st.place ρ p = .ok (a,s) → s.write a v = .ok s' → Aside g ρ s' (fillPost c w p G).f)
    (more : w.f.more = none) :
    Safe ((st.place ρ p).bind fun (a,s) => s.write a v) fun s =>
      AtCore c g ρ s (fillPost c w p G).f ∧ Live S g k ρ s d := by
  obtain ⟨hfact,hfind⟩ := (tri_find_core_ready at_.tab at_.typ at_.cov ty readReady rootFull).spec w rfl okFind
  rcases hfind with hstop | ⟨a,s,hs,he,hfound⟩
  · simp [hstop,Got.bind,Safe]
  · rcases hfound with found | ⟨hfalse,_⟩
    · obtain ⟨u,hu,_,hty⟩ := found.here
      obtain ⟨q,hq,way⟩ := found.loan
      have aty := here_ty found.here
      have rty := found.ty
      have hat : AtCore c g ρ s (fillFind c w p).2.f := hfact.symm ▸ at_.same hs
      have hm : (fillFind c w p).2.f.more = none := by rw [show (fillFind c w p).2.f = w.f from hfact]; exact more
      obtain ⟨s',hw,after,later⟩ := fill_nested_write_core
        (w := (fillFind c w p).2) (r := (fillFind c w p).1) (p := p)
        hat (live.same hs) hu (nested a s he) (rty.symm ▸ aty)
        (rty.symm ▸ fit) way (rty.symm ▸ apart q hq) (node a s he)
        rely hq (rty.symm ▸ Ku.Event.same_said hs said) full (rty.symm ▸ free)
        (rty.symm ▸ freeV q hq) okStores (aside a s · he) hm
      rw [he,Got.bind]
      dsimp only
      rw [hw]
      exact ⟨after,later⟩
    · cases hfalse

structure FillNestedCoreSide (c : Cx) (g : Call) (ρ : Env) (st : St) (w : W)
    (p : Place) (t : Ty) (G : Judge.Got) (v : Val) : Prop where
  readReady : FindReady w.f p
  rootFull : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full
  nested : ∀ a s, st.place ρ p = .ok (a,s) → a.way ≠ []
  rely : Rely c g ρ
  free : FillFree c (fillFind c w p).1.at_ (turns g.S.D t) (fillFind c w p).2.f
  apart : ∀ q ∈ (fillFind c w p).1.at_, Apart c g ρ q (turns g.S.D t)
  freeV : ∀ q ∈ (fillFind c w p).1.at_, Free c q (turns g.S.D t) G.v.loans
  node : ∀ a s, st.place ρ p = .ok (a,s) → (g.T a.o).node = true → ∀ r ∈ refs v, There s r ∧ Firm g r
  aside : ∀ a s s', st.place ρ p = .ok (a,s) → s.write a v = .ok s' → Aside g ρ s' (fillPost c w p G).f
  more : w.f.more = none

theorem event_fill_nested_core {M : Form} {pr : Prog} {rest : Rest} {fuel k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {g : Call} {w : W} {p : Place}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .fill p x)
    (hj : ((M.cx k).f.evs.getD i default).what = .fill p x)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (agree : pr.solo k x = (M.cx k).D.own (handTy (M.cx k) x))
    (move : pr.solo k x = true → HandMoveRule (M.cx k) g ρ st (reset w i) x)
    (okHand : Ok (M.cx k) (fillH (M.cx k) i x w).2)
    (ty : ReadType (M.cx k) g ρ p (handTy (M.cx k) x) false)
    (okFind : Ok (M.cx k) (fillFind (M.cx k) (fillH (M.cx k) i x w).2 p).2)
    (okStores : Ok (M.cx k) (fillPost (M.cx k) (fillH (M.cx k) i x w).2 p (fillH (M.cx k) i x w).1))
    (side : ∀ v s, st.hand ρ x (pr.solo k x) = .ok (v,s) →
      AtCore (M.cx k) g ρ s (fillH (M.cx k) i x w).2.f → Live M.S g k ρ s (M.dead k i) →
      FillNestedCoreSide (M.cx k) g ρ s (fillH (M.cx k) i x w).2 p (handTy (M.cx k) x) (fillH (M.cx k) i x w).1 v)
    (okClean : Ok (M.cx k) (cleanJ e.gone (M.cx k) (fillPost (M.cx k) (fillH (M.cx k) i x w).2 p (fillH (M.cx k) i x w).1)).2)
    (clean : ∀ s, CoreCleanRule M.S (M.cx k) k rest g ρ s
      (fillPost (M.cx k) (fillH (M.cx k) i x w).2 p (fillH (M.cx k) i x w).1) e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : CoreGuardRule (M.cx k) ρ e (judgeAfter (M.cx k) i w).f)
    (selected : CoreSelectedRule (M.cx k) i w ρ e)
    (edge : CoreEdgeRule M rest k i w g ρ) :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [fill_machine hf he hw]
  refine Safe.bind (hand_live_core (w := reset w i) h live agree okHand move) fun (v,s) hh ⟨ha,hl,hs,hfull,hfit,_⟩ => ?_
  let ss := side v s hh ha hl
  have wr := fill_nested_place_core ha hl ty ss.readReady ss.rootFull hs hfit hfull okFind okStores ss.nested
    ss.rely ss.free ss.apart ss.freeV ss.node ss.aside ss.more
  have eq := fill_after_general (w := w) hj gone
  dsimp only
  exact Ku.Event.Safe.bind_then_pair
    (r := s.place ρ p) (f := fun a s => s.write a v) (g := fun s => doneE rest k e s ρ)
    (P := fun s => AtCore (M.cx k) g ρ s (fillPost (M.cx k) (fillH (M.cx k) i x w).2 p (fillH (M.cx k) i x w).1).f ∧ Live M.S g k ρ s (M.dead k i))
    wr fun s' ⟨ha',hl'⟩ =>
    done_core_live_dead (Grown.refl g) ha' hl' okClean (clean s') (congrArg W.f eq).symm dead guard selected edge
      (by intro q hn; rw [hw] at hn; cases hn)

#print axioms tri_find_core_ready
#print axioms fill_nested_place_core
#print axioms event_fill_nested_core
end Ku.Event.Revised
