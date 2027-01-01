import Ku.EventPastHand
import Ku.EventPastDef
import Ku.EventPutCapturedLive
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 3000000

theorem whole_put_after_clean_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env}
    {st : St} {w : W} {d : List Nat} {y x : Nat} {v : Val} {G : Judge.Got} {known : Num.State}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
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
        AtCore c g ρ s (wholePutTail c known y x G c w).2.f ∧ Live S g k ρ s d := by
  obtain ⟨o,b,ho,hb,hl⟩ := dest.place live mine
  suffices hh : Safe ((Base.set st ρ y v).bind (fun (s,_) => .ok s))
      (fun s => AtCore c g ρ s (wholePutTail c known y x G c w).2.f ∧ Live S g k ρ s d) by
    exact (whole_put_set_eq (v := v) ho hb hl).symm ▸ hh
  refine Safe.bind (existing_set_core h live fit ready world said full (dest.base live mine) ok aside) fun (s,r) he hs => ?_
  obtain ⟨rfl,hval,hat,hlive⟩ := hs
  let wc := (countsAs known y x c (gets y G c w).2).2
  have hn : wc.f = {(gets y G c w).2.f with nums := wc.f.nums} := countsAs_only
  have hat' : AtCore c g r s wc.f := hn.symm ▸ at_nums_core hat (numbers s he)
  have hflag := def_says_core hat' (fun z hz => by rw [literal z hz] at hval; exact hval)
  have mineC : c.f.mine.getD y true = true := (hat.typ.mine y).symm.trans mine
  have e : (wholePutTail c known y x G c w).2 = (says y (putLit wc x) c wc).2 := by
    change (wholePutRest c y x G c wc).2 = _
    exact whole_put_rest_mine mineC arena
  have ha : AtCore c g r s (wholePutTail c known y x G c w).2.f := by
    rw [e,says_fact]
    exact hflag
  exact ⟨ha,hlive⟩

def PutCarryCleanCore (S : World) (c : Cx) (k : Nat) (rest : Rest) (g : Call) (ρ : Env)
    (st : St) (w : W) (gone : List (Nat × Bool)) (v : Val) (t : Ty) (G : Judge.Got) (d : List Nat) : Prop :=
  AtCore c g ρ st w.f → Live S g k ρ st d → Said g ρ st v t G.v →
  Fits g.S false g.T v t → G.v.has = .full →
  Ok c (putCleanJ gone G c w).2 →
  Safe (rest (.vars gone ρ) st) fun (_,s) =>
    ∃ g', Grown g g' ∧ AtCore c g' ρ s (putCleanJ gone G c w).2.f ∧
      Live S g' k ρ s d ∧ Said g' ρ s v t G.v ∧ Fits g'.S false g'.T v t

theorem captured_put_after_clean_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env}
    {st : St} {w : W} {d : List Nat} {y x : Nat} {v : Val} {G : Judge.Got} {known : Num.State}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (fit : Fits g.S false g.T v (g.S.ty k y)) (ready : ScalarReady (g.S.ty k y) v)
    (world : g.S.ty k y = handTy c y)
    (said : Said g ρ st v (handTy c y) G.v) (full : G.v.has = .full)
    (dest : BaseExistingSlot c g ρ st y) (mine : g.mine y = false)
    (arena : arenaTy c.D (handTy c y) = false)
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
        AtCore c g ρ s (wholePutTail c known y x G c w).2.f ∧ Live S g k ρ s d := by
  obtain ⟨o,b,ho,hb,hl⟩ := dest.place
  suffices hh : Safe ((Base.set st ρ y v).bind (fun (s,_) => .ok s))
      (fun s => AtCore c g ρ s (wholePutTail c known y x G c w).2.f ∧ Live S g k ρ s d) by
    exact (whole_put_set_eq (v := v) ho hb hl).symm ▸ hh
  refine Safe.bind (existing_set_core h live fit ready world said full dest ok aside) fun (s,r) he hs => ?_
  obtain ⟨rfl,hval,hat,hlive⟩ := hs
  let wc := (countsAs known y x c (gets y G c w).2).2
  let ws := (says y (putLit wc x) c wc).2
  have hn : wc.f = {(gets y G c w).2.f with nums := wc.f.nums} := countsAs_only
  have hat' : AtCore c g r s wc.f := hn.symm ▸ at_nums_core hat (numbers s he)
  have hflag := def_says_core hat' (fun z hz => by rw [literal z hz] at hval; exact hval)
  have hsays : ws.f = sayFact c wc.f y (putLit wc x) := says_fact
  have hsayAt : AtCore c g r s ws.f := hsays.symm ▸ hflag
  have mineC : c.f.mine.getD y true = false := (hat.typ.mine y).symm.trans mine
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
  exact ⟨⟨eq.symm ▸ cov,hsayAt.typ,hsayAt.tab,fun p hp => hat.more p (moreEq.symm ▸ hp)⟩,hlive⟩

structure PutCaptureCoreSide (c : Cx) (g : Call) (k : Nat) (ρ : Env)
    (st : St) (w : W) (d : List Nat) (y x : Nat) (v : Val) (G : Judge.Got) (known : Num.State) : Prop where
  mine : g.mine y = false
  dest : BaseExistingSlot c g ρ st y
  world : g.S.ty k y = handTy c y
  ready : ScalarReady (g.S.ty k y) v
  aside : ∀ s, Base.set st ρ y v = .ok (s,ρ) → Aside g ρ s (gets y G c w).2.f
  numbers : ∀ s, Base.set st ρ y v = .ok (s,ρ) →
    ∃ ν, numOf ρ s ν ∧ Num.Holds (countsAs known y x c (gets y G c w).2).2.f.nums ν
  literal : ∀ z, putLit (countsAs known y x c (gets y G c w).2).2 x = some z → v = .int z
  storeAside : ∀ s, Base.set st ρ y v = .ok (s,ρ) → Aside g ρ s (wholePutTail c known y x G c w).2.f

theorem capture_kept_core {pr : Prog} {st : St} {ρ : Env} {k y : Nat} {fn : Fun}
    {c : Cx} {g : Call} {f : Fact} (hf : pr.funs[k]? = some fn) (h : AtCore c g ρ st f)
    (full : pr.solo k y && !(fn.mine.contains y) → (f.vs.getD y {}).has = .full) :
    st.kept pr ρ k ⟨.var y,[]⟩ = .ok () := by
  unfold St.kept
  rw [hf]
  split
  · rename_i he
    have hfull := full he
    obtain ⟨o,b,ho,hb,hl⟩ := h.cov.there y hfull
    have hval := (h.cov.vars y o b ho hb hl).full hfull
    have read : st.var ρ y = .ok b.val := by simp [St.var,Env.obj,St.read,St.obj,ho,hb,hl,bind,Got.bind,Val.get]
    simp only [read,bind,Got.bind]
    cases hv : b.val <;> simp_all [Val.isNone]
  · rfl

theorem whole_put_core_side {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env}
    {st : St} {w : W} {d : List Nat} {y x : Nat} {v : Val} {G : Judge.Got} {known : Num.State}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (said : Said g ρ st v (handTy c y) G.v) (full : G.v.has = .full)
    (fit : Fits g.S false g.T v (handTy c y))
    (arena : arenaTy c.D (handTy c y) = false)
    (ok : Ok c (gets y G c w).2)
    (r : PutWholeSide c g k ρ st w d y x v G known) :
    Safe (do
      let (a,s) ← st.place ρ ⟨.var y,[]⟩ true
      let was := match s.read a with | .ok u => u | _ => .none
      (s.loses was).write a v) fun s =>
        AtCore c g ρ s (wholePutTail c known y x G c w).2.f ∧ Live S g k ρ s d :=
  whole_put_after_clean_core h live (r.world.symm ▸ fit) r.ready r.world said full r.dest r.mine arena ok r.aside r.numbers r.literal

theorem captured_put_core_side {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env}
    {st : St} {w : W} {d : List Nat} {y x : Nat} {v : Val} {G : Judge.Got} {known : Num.State}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (said : Said g ρ st v (handTy c y) G.v) (full : G.v.has = .full)
    (fit : Fits g.S false g.T v (handTy c y))
    (arena : arenaTy c.D (handTy c y) = false)
    (ok : Ok c (gets y G c w).2)
    (okStore : Ok c (wholePutTail c known y x G c w).2)
    (r : PutCaptureCoreSide c g k ρ st w d y x v G known) :
    Safe (do
      let (a,s) ← st.place ρ ⟨.var y,[]⟩ true
      let was := match s.read a with | .ok u => u | _ => .none
      (s.loses was).write a v) fun s =>
        AtCore c g ρ s (wholePutTail c known y x G c w).2.f ∧ Live S g k ρ s d :=
  captured_put_after_clean_core h live (r.world.symm ▸ fit) r.ready r.world said full r.dest r.mine arena ok r.aside r.numbers r.literal okStore r.storeAside

#print axioms whole_put_core_side
#print axioms captured_put_core_side
#print axioms whole_put_after_clean_core
#print axioms captured_put_after_clean_core
#print axioms capture_kept_core
end Ku.Event.Revised
