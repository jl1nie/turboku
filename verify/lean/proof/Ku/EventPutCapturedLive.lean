import Ku.EventPutCapturedLocal
import Ku.EventPutWholeLive
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 3000000

structure PutCaptureSide (c : Cx) (g : Call) (k : Nat) (ρ : Env)
    (st : St) (w : W) (d : List Nat) (y x : Nat) (v : Val) (G : Judge.Got) (known : Num.State) : Prop where
  mine : g.mine y = false
  dest : BaseExistingSlot c g ρ st y
  world : g.S.ty k y = handTy c y
  ready : ScalarReady (g.S.ty k y) v
  outSafe : ∀ o u, ρ.lookup y = some o → st.read {o := o} = .ok u →
    WriteOutSafe c g (st.loses u) {o := o} v
  aside : ∀ s, Base.set st ρ y v = .ok (s,ρ) → Aside g ρ s (gets y G c w).2.f
  numbers : ∀ s, Base.set st ρ y v = .ok (s,ρ) →
    ∃ ν, numOf ρ s ν ∧ Num.Holds (countsAs known y x c (gets y G c w).2).2.f.nums ν
  literal : ∀ z, putLit (countsAs known y x c (gets y G c w).2).2 x = some z → v = .int z
  storeAside : ∀ s, Base.set st ρ y v = .ok (s,ρ) → Aside g ρ s (wholePutTail c known y x G c w).2.f

theorem capture_kept {pr : Prog} {st : St} {ρ : Env} {k y : Nat} {fn : Fun}
    {c : Cx} {g : Call} {f : Fact} (hf : pr.funs[k]? = some fn) (h : At c g ρ st f)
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

theorem put_whole_capture_event_live {pr : Prog} {rest : Rest} {fuel k i x y : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {M : Form} {g : Call} {w : W}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .put ⟨.var y,[]⟩ x)
    (fresh : e.anew = false)
    (hj : ((M.cx k).f.evs.getD i default).what = .put ⟨.var y,[]⟩ x)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtMore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (keptFull : pr.solo k y && !(fn.mine.contains y) →
      ((putHand (M.cx k) (reset w i) x).2.f.vs.getD y {}).has = .full)
    (agree : pr.solo k x = (M.cx k).D.own (handTy (M.cx k) x))
    (move : pr.solo k x = true → HandMoveRule (M.cx k) g ρ st (reset w i) x)
    (sameTy : handTy (M.cx k) x = handTy (M.cx k) y)
    (okHand : Ok (M.cx k) (putHand (M.cx k) (reset w i) x).2)
    (okClean : Ok (M.cx k) (putCleanW (M.cx k) (reset w i) x e.gone))
    (clean : ∀ v s, st.hand ρ x (pr.solo k x) = .ok (v,s) →
      PutCarryCleanMore M.S (M.cx k) k rest g ρ s (putHand (M.cx k) (reset w i) x).2
        e.gone v (handTy (M.cx k) x) (putHand (M.cx k) (reset w i) x).1 (M.dead k i))
    (arena : arenaTy (M.cx k).D (handTy (M.cx k) y) = false)
    (okGets : Ok (M.cx k) (gets y (putHand (M.cx k) (reset w i) x).1
      (M.cx k) (putCleanW (M.cx k) (reset w i) x e.gone)).2)
    (okStore : Ok (M.cx k) (wholePutPost (M.cx k) (reset w i) y x e.gone))
    (side : ∀ g' s v, Grown g g' →
      At (M.cx k) g' ρ s (putCleanW (M.cx k) (reset w i) x e.gone).f →
      Live M.S g' k ρ s (M.dead k i) →
      PutCaptureSide (M.cx k) g' k ρ s (putCleanW (M.cx k) (reset w i) x e.gone)
        (M.dead k i) y x v (putHand (M.cx k) (reset w i) x).1 w.f.nums)
    (dead : DeadEdges M k e (M.dead k i))
    (guard : GuardRule (M.cx k) ρ e (judgeAfter (M.cx k) i w).f)
    (selected : SelectedRule (M.cx k) i w ρ e)
    (edge : MoreEdgeRule M rest k i w g ρ) :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [Ku.Event.put_machine hf he hw fresh]
  refine Safe.bind (hand_live_more (w := reset w i) h live agree okHand move) fun (v,s) hh hs => ?_
  obtain ⟨hat,hlive,hsaid,hfull,hfit,hnone⟩ := hs
  simp only [capture_kept hf hat.toAt keptFull,bind,Got.bind]
  refine Safe.bind (clean v s hh hat hlive hsaid hfit hfull okClean) fun (_,s') hc ⟨g',hg,hat',hlive',hsaid',hfit'⟩ => ?_
  let r := side g' s' v hg hat'.toAt hlive'
  have fit : Fits g'.S false g'.T v (g'.S.ty k y) := (sameTy.trans r.world.symm) ▸ hfit'
  let c := M.cx k
  let wc := putCleanW c (reset w i) x e.gone
  let G := (putHand c (reset w i) x).1
  have hSaid : Said g' ρ s' v (handTy c y) G.v := sameTy ▸ hsaid'
  have suffix := captured_put_after_clean (S := M.S) (c := c) (g := g') (k := k) (ρ := ρ)
    (st := s') (w := wc) (d := M.dead k i) (y := y) (x := x) (v := v)
    (G := G) (known := w.f.nums) hat' hlive' fit r.ready r.world hSaid hfull r.dest r.mine arena r.outSafe okGets
    r.aside r.numbers r.literal okStore r.storeAside
  have eq : judgeAfter (M.cx k) i w = wholePutPost (M.cx k) (reset w i) y x e.gone := put_whole_after hj gone
  have cont : ∀ s'', AtMore (M.cx k) g' ρ s'' (wholePutPost (M.cx k) (reset w i) y x e.gone).f →
      Live M.S g' k ρ s'' (M.dead k i) → Safe (onE rest k e s'' ρ) fun (v,s) => M.Ret k g v s := by
    intro s'' hat'' hlive''
    exact on_more_live_dead hg ((congrArg W.f eq).symm ▸ hat'') hlive'' dead guard selected edge
      (by intro q hbad; rw [hw] at hbad; cases hbad)
  exact Ku.Event.Safe.bind_then_pair
    (r := s'.place ρ ⟨.var y,[]⟩ true)
    (f := fun a s => (s.loses (match s.read a with | .ok u => u | _ => .none)).write a v)
    (g := fun s => onE rest k e s ρ)
    (P := fun s => AtMore c g' ρ s (wholePutTail c w.f.nums y x G c wc).2.f ∧ Live M.S g' k ρ s (M.dead k i))
    suffix (fun s'' ⟨ha,hl⟩ => cont s'' ha hl)

#print axioms capture_kept
#print axioms put_whole_capture_event_live
end Ku.Event.Revised
