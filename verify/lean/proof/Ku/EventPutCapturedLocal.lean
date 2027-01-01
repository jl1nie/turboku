import Ku.EventPutCapturedSet
import Ku.EventPutCaptureRest
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000

theorem captured_put_after_clean {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env}
    {st : St} {w : W} {d : List Nat} {y x : Nat} {v : Val} {G : Judge.Got} {known : Num.State}
    (h : AtMore c g ρ st w.f) (live : Live S g k ρ st d)
    (fit : Fits g.S false g.T v (g.S.ty k y)) (ready : ScalarReady (g.S.ty k y) v)
    (world : g.S.ty k y = handTy c y)
    (said : Said g ρ st v (handTy c y) G.v) (full : G.v.has = .full)
    (dest : BaseExistingSlot c g ρ st y) (mine : g.mine y = false)
    (arena : arenaTy c.D (handTy c y) = false)
    (outSafe : ∀ o u, ρ.lookup y = some o → st.read {o := o} = .ok u →
      WriteOutSafe c g (st.loses u) {o := o} v)
    (ok : Ok c (gets y G c w).2)
    (aside : ∀ s, Base.set st ρ y v = .ok (s,ρ) → Aside g ρ s (gets y G c w).2.f)
    (numbers : ∀ s, Base.set st ρ y v = .ok (s,ρ) →
      ∃ ν, numOf ρ s ν ∧ Num.Holds (countsAs known y x c (gets y G c w).2).2.f.nums ν)
    (literal : ∀ z, putLit (countsAs known y x c (gets y G c w).2).2 x = some z → v = .int z)
    (okStore : Ok c (wholePutTail c known y x G c w).2)
    (storeAside : ∀ s, Base.set st ρ y v = .ok (s,ρ) → Aside g ρ s (wholePutTail c known y x G c w).2.f) :
    Safe (do
      let (a,s) ← st.place ρ ⟨.var y,[]⟩ true
      let was := match s.read a with | .ok u => u | _ => .none
      (s.loses was).write a v) fun s =>
        AtMore c g ρ s (wholePutTail c known y x G c w).2.f ∧ Live S g k ρ s d := by
  obtain ⟨o,b,ho,hb,hl⟩ := dest.place
  suffices hh : Safe ((Base.set st ρ y v).bind (fun (s,_) => .ok s))
      (fun s => AtMore c g ρ s (wholePutTail c known y x G c w).2.f ∧ Live S g k ρ s d) by
    exact (whole_put_set_eq (v := v) ho hb hl).symm ▸ hh
  refine Safe.bind (existing_capture_set_more h live fit ready world said full dest outSafe ok aside) fun (s,r) he hs => ?_
  obtain ⟨rfl,hval,hat,hlive⟩ := hs
  let wc := (countsAs known y x c (gets y G c w).2).2
  let ws := (says y (putLit wc x) c wc).2
  have hn : wc.f = {(gets y G c w).2.f with nums := wc.f.nums} := countsAs_only
  have hat' : At c g r s wc.f := hn.symm ▸ at_nums hat.toAt (numbers s he)
  have hflag := says_at hat' (fun z hz => by rw [literal z hz] at hval; exact hval)
  have hsays : ws.f = sayFact c wc.f y (putLit wc x) := says_fact
  have hsayAt : At c g r s ws.f := hsays.symm ▸ hflag
  have mineC : c.f.mine.getD y true = false := (hat.toAt.typ.mine y).symm.trans mine
  have eq : (wholePutTail c known y x G c w).2 = (captureStoreJ c y G c ws).2 := by
    change (wholePutRest c y x G c wc).2 = _
    exact whole_put_rest_capture mineC arena
  obtain ⟨sto,remain⟩ := captureStore_relation (c := c) (w := ws) (G := G) (y := y) (by rwa [← eq])
  have cov := weak_store_cov hsayAt.cov sto (eq ▸ storeAside s he)
  have moreEq : (wholePutTail c known y x G c w).2.f.more = (gets y G c w).2.f.more := by
    rw [eq,remain,hsays]
    cases hz : putLit wc x <;> simp only [sayFact]
    all_goals change wc.f.more = _
    all_goals rw [hn]
  have ha : At c g r s (wholePutTail c known y x G c w).2.f :=
    ⟨eq.symm ▸ cov,hsayAt.typ,hsayAt.tab⟩
  exact ⟨⟨ha,fun p hp => hat.more p (moreEq.symm ▸ hp)⟩,hlive⟩

#print axioms captured_put_after_clean
end Ku.Event.Revised
