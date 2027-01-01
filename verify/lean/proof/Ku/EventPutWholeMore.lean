import Ku.EventPutWholeLocal
import Ku.EventGetsMore
import Ku.EventMoreEmptyFrame
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000
theorem whole_put_after_clean_more {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env}
    {st : St} {w : W} {d : List Nat} {y x : Nat} {v : Val} {G : Judge.Got} {known : Num.State}
    (h : AtMore c g ρ st w.f) (live : Live S g k ρ st d)
    (fit : Fits g.S false g.T v (g.S.ty k y)) (ready : ScalarReady (g.S.ty k y) v)
    (world : g.S.ty k y = handTy c y)
    (said : Said g ρ st v (handTy c y) G.v) (full : G.v.has = .full)
    (dest : ExistingSlot c g ρ st y d) (mine : g.mine y = true)
    (arena : arenaTy c.D (handTy c y) = false)
    (ok : Ok c (gets y G c w).2)
    (aside : ∀ s, Base.set st ρ y v = .ok (s,ρ) → Aside g ρ s (gets y G c w).2.f)
    (numbers : ∀ s, Base.set st ρ y v = .ok (s,ρ) →
      ∃ ν, numOf ρ s ν ∧ Num.Holds (countsAs known y x c (gets y G c w).2).2.f.nums ν)
    (literal : ∀ z, putLit (countsAs known y x c (gets y G c w).2).2 x = some z → v = .int z)
    :
    Safe (do
      let (a,s) ← st.place ρ ⟨.var y,[]⟩ true
      let was := match s.read a with | .ok u => u | _ => .none
      (s.loses was).write a v) fun s =>
        AtMore c g ρ s (wholePutTail c known y x G c w).2.f ∧ Live S g k ρ s d := by
  obtain ⟨o,b,ho,hb,hl⟩ := dest.place live mine
  suffices hh : Safe ((Base.set st ρ y v).bind (fun (s,_) => .ok s))
      (fun s => AtMore c g ρ s (wholePutTail c known y x G c w).2.f ∧ Live S g k ρ s d) by
    exact (whole_put_set_eq (v := v) ho hb hl).symm ▸ hh
  refine Safe.bind (existing_set_at_dead h.toAt live fit ready world said full dest mine ok aside) fun (s,r) he hs => ?_
  obtain ⟨rfl,hval,hlive,hat⟩ := hs
  let wc := (countsAs known y x c (gets y G c w).2).2
  have hn : wc.f = {(gets y G c w).2.f with nums := wc.f.nums} := countsAs_only
  have hat' : At c g r s wc.f := hn.symm ▸ at_nums hat (numbers s he)
  have hflag := says_at hat' (fun z hz => by rw [literal z hz] at hval; exact hval)
  have mineC : c.f.mine.getD y true = true := (hat.typ.mine y).symm.trans mine
  have e : (wholePutTail c known y x G c w).2 = (says y (putLit wc x) c wc).2 := by
    change (wholePutRest c y x G c wc).2 = _
    exact whole_put_rest_mine mineC arena
  have ha : At c g r s (wholePutTail c known y x G c w).2.f := by
    rw [e,says_fact]
    exact hflag
  have postMore : (wholePutTail c known y x G c w).2.f.more = getsMore w.f y := by
    rw [e,says_fact]
    cases hz : putLit wc x <;> simp only [sayFact,hz]
    all_goals change wc.f.more = _
    all_goals rw [hn]; exact gets_more_fact ok
  by_cases old : (w.f.vs.getD y {}).has = .none
  · have hv : b.val = .none := (h.toAt.cov.vars y o b ho hb hl).empty old
    have read : st.read {o := o} = .ok .none := by
      simp [St.read,St.obj,hb,hl,hv,bind,Got.bind,Val.get]
    have setEq := he
    simp only [Base.set,ho,St.var,Env.obj,bind,Got.bind,read,St.loses,Val.owned,List.isEmpty_nil,ite_true] at setEq
    obtain ⟨s',write,equal⟩ := Got.bind_ok (show (st.write {o := o} v).bind (fun s => .ok (s,r)) = .ok (s,r) from by
      simpa [Got.bind] using setEq)
    cases equal
    have lasts := whole_write_lasts write (dest.arena o ho)
    have keep : (wholePutTail c known y x G c w).2.f.more = w.f.more := by
      rw [postMore,getsMore,ite_eq_left old]
    exact ⟨⟨ha,More.write_empty_root h.more live.fine.mem.size.symm read write lasts (.inl keep)⟩,hlive⟩
  · have none : (wholePutTail c known y x G c w).2.f.more = Option.none := by rw [postMore,getsMore,ite_eq_right old]
    exact ⟨AtMore.no_more ha none,hlive⟩

#print axioms whole_put_after_clean_more
end Ku.Event.Revised
