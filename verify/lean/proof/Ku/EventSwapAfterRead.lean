import Ku.EventSwapMarks
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def swapMarked (c : Cx) (r : Found) (G was : Judge.Got) (w : W) (old : Nat) :=
  (swapMarksJ old r G c (swapStored c r G was w)).2

def swapBound (c : Cx) (r : Found) (G was : Judge.Got) (w : W) (old : Nat) :=
  (swapBindJ old was none c (swapMarked c r G was w old)).2

/-- Non-whole swap after actual read and old-value metadata gathering.
No final At or Live is assumed: the local mark stage (if any) and the
ordinary destination assignment contracts are used independently. -/
theorem swap_other_after_read {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {d : List Nat} {a : Base.At} {r : Found}
    {t : Ty} {v u : Val} {q : Loan} {G was : Judge.Got} {w : W} {old : Nat}
    (at_ : AtMore c g ρ st w.f) (live : Live S g k ρ st d)
    (read : st.read a = .ok u) (hn : u ≠ .none)
    (ty : tyAt g.S.D (g.T a.o).ty a.way = some t)
    (ht : r.ty = t) (fit : Fits g.S false g.T v t)
    (oldfit : Fits g.S false g.T u t) (oldsaid : Said g ρ st u t was.v)
    (oldfull : was.v.has = .full)
    (way : Way g ρ q false a.o a.way) (hq : q ∈ r.at_)
    (apart : Apart c g ρ q (turns g.S.D t))
    (node : (g.T a.o).node = true → ∀ r ∈ refs v, There st r ∧ Firm g r)
    (rely : Rely c g ρ) (said : Said g ρ st v t G.v) (full : G.v.has = .full)
    (noArena : a.way = [] → NoArenaAt st a.o)
    (ready : a.way = [] → ∀ x, ρ.lookup x = some a.o → ScalarReady (g.T a.o).ty v)
    (okW : Ok c (swapWritten c r G was w))
    (okS : Ok c (swapStored c r G was w))
    (okM : Ok c (swapMarked c r G was w old))
    (okB : Ok c (swapBound c r G was w old))
    (outSafe : WriteOutSafe c g st a v)
    (aside : ∀ s, st.write a v = .ok s → Aside g ρ s (swapStored c r G was w).f)
    (mark : ∀ s, st.write a v = .ok s →
      SwapMarkRule c g ρ s (swapStored c r G was w) old r G was u)
    (oldTy : g.S.ty k old = t)
    (oldWorld : g.S.ty k old = handTy c old)
    (oldReady : ScalarReady (g.S.ty k old) u)
    (assign : ∀ s, st.write a v = .ok s →
      AssignDeadRule c g k ρ s (swapMarked c r G was w old) old u was d) :
    Safe (do let s ← st.write a v; Base.set s ρ old u) fun (s,ρ') =>
      ∃ g', Grown g g' ∧ s.var ρ' old = .ok u ∧
        AtMore c g' ρ' s (swapBound c r G was w old).f ∧ Live S g' k ρ' s d := by
  have step : ∃ s, st.write a v = .ok s ∧ AtMore c g ρ s (swapStored c r G was w).f ∧
      Live S g k ρ s d ∧ Said g ρ s u t was.v := by
    by_cases root : a.way = []
    · exact swap_root_write at_.toAt live read root hn (noArena root) (ready root)
        ty ht fit oldfit oldsaid way hq apart node rely said full okW okS outSafe aside
    · exact swap_nested_write at_.toAt live read root ty ht fit oldfit oldsaid way hq apart node rely said full okW okS outSafe aside
  obtain ⟨s,hw,after,hl,hs⟩ := step
  have hm : (swapStored c r G was w).f.more = none := by
    have ne : r.at_ ≠ [] := by intro h; rw [h] at hq; cases hq
    have eq : swapStored c r G was w = putStoresW c r G {} (swapWritten c r G was w) := by
      unfold swapStored putStoresW; rw [swap_stores_eq]
    rw [eq] at okS ⊢
    rw [put_stores_more okS]
    exact swap_writes_more_none ne okW
  obtain ⟨am,more,carried⟩ := mark s hw after hm (ht.symm ▸ hs) okM
  simp only [hw,bind,Got.bind]
  exact swap_bind_old am hl more (oldTy.symm ▸ oldfit) oldReady oldWorld
    ((oldTy.symm.trans oldWorld) ▸ (ht ▸ carried)) oldfull (assign s hw) okB

#print axioms swap_other_after_read
end Ku.Event.Revised
