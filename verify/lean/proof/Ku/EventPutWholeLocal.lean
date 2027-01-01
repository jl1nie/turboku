import Ku.EventPutWholeRest
import Ku.EventPutWholeFacts
import Ku.EventPutLastLive
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000

/-- The actual bare-variable put write (after cleanup) coincides with
the existing C/E assignment to an already live slot. -/
theorem whole_put_set_eq {st : St} {ρ : Env} {y : Nat} {v : Val} {o : Nat} {b : Obj}
    (ho : ρ.lookup y = some o) (hb : st.objs[o]? = some b) (hl : b.live = true) :
    (do
      let (a,s) ← st.place ρ ⟨.var y,[]⟩ true
      let was := match s.read a with | .ok u => u | _ => .none
      (s.loses was).write a v) =
      (Base.set st ρ y v).bind (fun (s,_) => .ok s) := by
  have read : st.read {o := o} = .ok b.val := by
    simp [St.read,St.obj,hb,hl,bind,Got.bind,Val.get]
  simp only [St.place,Env.obj,ho,St.at_,bind,Got.bind,Base.set,St.var,read]
  cases he : (st.loses b.val).write {o := o} v <;> rfl

/-- Actual ordinary whole put to a local variable with no arena reset.
C set_keeps and E gets establish At/Live, and the numerical/flag
updates are interpreted from their actual next judge state. -/
theorem whole_put_after_clean {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env}
    {st : St} {w : W} {d : List Nat} {y x : Nat} {v : Val} {G : Judge.Got} {known : Num.State}
    (h : At c g ρ st w.f) (live : Live S g k ρ st d)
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
    (moreNone : (wholePutTail c known y x G c w).2.f.more = none) :
    Safe (do
      let (a,s) ← st.place ρ ⟨.var y,[]⟩ true
      let was := match s.read a with | .ok u => u | _ => .none
      (s.loses was).write a v) fun s =>
        AtMore c g ρ s (wholePutTail c known y x G c w).2.f ∧ Live S g k ρ s d := by
  obtain ⟨o,b,ho,hb,hl⟩ := dest.place live mine
  rw [whole_put_set_eq ho hb hl]
  refine Safe.bind (existing_set_at_dead h live fit ready world said full dest mine ok aside) fun (s,r) he hs => ?_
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
  exact ⟨AtMore.no_more ha moreNone,hlive⟩

#print axioms whole_put_set_eq
#print axioms whole_put_after_clean
end Ku.Event.Revised
