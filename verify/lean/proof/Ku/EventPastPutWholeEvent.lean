import Ku.EventPastPutWhole
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 4000000
theorem put_whole_mine_event_core {pr : Prog} {rest : Rest} {fuel k i x y : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {M : Form} {g : Call} {w : W}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .put ⟨.var y,[]⟩ x)
    (fresh : e.anew = false)
    (hj : ((M.cx k).f.evs.getD i default).what = .put ⟨.var y,[]⟩ x)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (machineMine : y ∈ fn.mine)
    (agree : pr.solo k x = (M.cx k).D.own (handTy (M.cx k) x))
    (move : pr.solo k x = true → HandMoveRule (M.cx k) g ρ st (reset w i) x)
    (sameTy : handTy (M.cx k) x = handTy (M.cx k) y)
    (okHand : Ok (M.cx k) (putHand (M.cx k) (reset w i) x).2)
    (okClean : Ok (M.cx k) (putCleanW (M.cx k) (reset w i) x e.gone))
    (clean : ∀ v s, st.hand ρ x (pr.solo k x) = .ok (v,s) →
      PutCarryCleanCore M.S (M.cx k) k rest g ρ s (putHand (M.cx k) (reset w i) x).2
        e.gone v (handTy (M.cx k) x) (putHand (M.cx k) (reset w i) x).1 (M.dead k i))
    (arena : arenaTy (M.cx k).D (handTy (M.cx k) y) = false)
    (okGets : Ok (M.cx k) (gets y (putHand (M.cx k) (reset w i) x).1
      (M.cx k) (putCleanW (M.cx k) (reset w i) x e.gone)).2)
    (side : ∀ g' s s' v z, Grown g g' →
      st.hand ρ x (pr.solo k x) = .ok (v,s) → rest (.vars e.gone ρ) s = .ok (z,s') →
      AtCore (M.cx k) g' ρ s' (putCleanW (M.cx k) (reset w i) x e.gone).f →
      Live M.S g' k ρ s' (M.dead k i) →
      Said g' ρ s' v (handTy (M.cx k) x) (putHand (M.cx k) (reset w i) x).1.v →
      Fits g'.S false g'.T v (handTy (M.cx k) x) →
      PutWholeSide (M.cx k) g' k ρ s' (putCleanW (M.cx k) (reset w i) x e.gone)
        (M.dead k i) y x v (putHand (M.cx k) (reset w i) x).1 w.f.nums)
    (dead : DeadEdges M k e (M.dead k i))
    (guard : CoreGuardRule (M.cx k) ρ e (judgeAfter (M.cx k) i w).f)
    (selected : CoreSelectedRule (M.cx k) i w ρ e)
    (edge : CoreEdgeRule M rest k i w g ρ) :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [Ku.Event.put_machine hf he hw fresh]
  refine Safe.bind (hand_live_core (w := reset w i) h live agree okHand move) fun (v,s) hh hs => ?_
  obtain ⟨hat,hlive,hsaid,hfull,hfit,hnone⟩ := hs
  change Safe (do
    s.kept pr ρ k ⟨.var y,[]⟩
    let (_,s') ← rest (.vars e.gone ρ) s
    let (a,s'') ← s'.place ρ ⟨.var y,[]⟩ true
    let was := match s''.read a with | .ok u => u | _ => .none
    onE rest k e (← (s''.loses was).write a v) ρ) _
  rw [whole_mine_kept hf machineMine]
  change Safe ((rest (.vars e.gone ρ) s).bind fun (_,s') => do
    let (a,s'') ← s'.place ρ ⟨.var y,[]⟩ true
    let was := match s''.read a with | .ok u => u | _ => .none
    onE rest k e (← (s''.loses was).write a v) ρ) _
  refine Safe.bind (clean v s hh hat hlive hsaid hfit hfull okClean) fun (z,s') hc ⟨g',hg,hat',hlive',hsaid',hfit'⟩ => ?_
  let r := side g' s s' v z hg hh hc hat' hlive' hsaid' hfit'
  have fit : Fits g'.S false g'.T v (g'.S.ty k y) := (sameTy.trans r.world.symm) ▸ hfit'
  let c := M.cx k
  let wc := putCleanW c (reset w i) x e.gone
  let G := (putHand c (reset w i) x).1
  have hSaid : Said g' ρ s' v (handTy c y) G.v := sameTy ▸ hsaid'
  have suffix := whole_put_core_side (S := M.S) (c := c) (g := g') (k := k) (ρ := ρ)
    (st := s') (w := wc) (d := M.dead k i) (y := y) (x := x) (v := v)
    (G := G) (known := w.f.nums) hat' hlive' hSaid hfull (sameTy ▸ hfit') arena okGets r
  have eq : judgeAfter (M.cx k) i w = wholePutPost (M.cx k) (reset w i) y x e.gone := put_whole_after hj gone
  have cont : ∀ s'', AtCore (M.cx k) g' ρ s'' (wholePutPost (M.cx k) (reset w i) y x e.gone).f →
      Live M.S g' k ρ s'' (M.dead k i) → Safe (onE rest k e s'' ρ) fun (v,s) => M.Ret k g v s := by
    intro s'' hat'' hlive''
    exact on_core_live_dead hg ((congrArg W.f eq).symm ▸ hat'') hlive'' dead guard selected edge
      (by intro q hbad; rw [hw] at hbad; cases hbad)
  exact Ku.Event.Safe.bind_then_pair
    (r := s'.place ρ ⟨.var y,[]⟩ true)
    (f := fun a s => (s.loses (match s.read a with | .ok u => u | _ => .none)).write a v)
    (g := fun s => onE rest k e s ρ)
    (P := fun s => AtCore c g' ρ s (wholePutTail c w.f.nums y x G c wc).2.f ∧ Live M.S g' k ρ s (M.dead k i))
    suffix (fun s'' ⟨ha,hl⟩ => cont s'' ha hl)

theorem put_whole_capture_event_core {pr : Prog} {rest : Rest} {fuel k i x y : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {M : Form} {g : Call} {w : W}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .put ⟨.var y,[]⟩ x)
    (fresh : e.anew = false)
    (hj : ((M.cx k).f.evs.getD i default).what = .put ⟨.var y,[]⟩ x)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (keptFull : pr.solo k y && !(fn.mine.contains y) →
      ((putHand (M.cx k) (reset w i) x).2.f.vs.getD y {}).has = .full)
    (agree : pr.solo k x = (M.cx k).D.own (handTy (M.cx k) x))
    (move : pr.solo k x = true → HandMoveRule (M.cx k) g ρ st (reset w i) x)
    (sameTy : handTy (M.cx k) x = handTy (M.cx k) y)
    (okHand : Ok (M.cx k) (putHand (M.cx k) (reset w i) x).2)
    (okClean : Ok (M.cx k) (putCleanW (M.cx k) (reset w i) x e.gone))
    (clean : ∀ v s, st.hand ρ x (pr.solo k x) = .ok (v,s) →
      PutCarryCleanCore M.S (M.cx k) k rest g ρ s (putHand (M.cx k) (reset w i) x).2
        e.gone v (handTy (M.cx k) x) (putHand (M.cx k) (reset w i) x).1 (M.dead k i))
    (arena : arenaTy (M.cx k).D (handTy (M.cx k) y) = false)
    (okGets : Ok (M.cx k) (gets y (putHand (M.cx k) (reset w i) x).1
      (M.cx k) (putCleanW (M.cx k) (reset w i) x e.gone)).2)
    (okStore : Ok (M.cx k) (wholePutPost (M.cx k) (reset w i) y x e.gone))
    (side : ∀ g' s s' v z, Grown g g' →
      st.hand ρ x (pr.solo k x) = .ok (v,s) → rest (.vars e.gone ρ) s = .ok (z,s') →
      AtCore (M.cx k) g' ρ s' (putCleanW (M.cx k) (reset w i) x e.gone).f →
      Live M.S g' k ρ s' (M.dead k i) →
      Said g' ρ s' v (handTy (M.cx k) x) (putHand (M.cx k) (reset w i) x).1.v →
      Fits g'.S false g'.T v (handTy (M.cx k) x) →
      PutCaptureCoreSide (M.cx k) g' k ρ s' (putCleanW (M.cx k) (reset w i) x e.gone)
        (M.dead k i) y x v (putHand (M.cx k) (reset w i) x).1 w.f.nums)
    (dead : DeadEdges M k e (M.dead k i))
    (guard : CoreGuardRule (M.cx k) ρ e (judgeAfter (M.cx k) i w).f)
    (selected : CoreSelectedRule (M.cx k) i w ρ e)
    (edge : CoreEdgeRule M rest k i w g ρ) :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [Ku.Event.put_machine hf he hw fresh]
  refine Safe.bind (hand_live_core (w := reset w i) h live agree okHand move) fun (v,s) hh hs => ?_
  obtain ⟨hat,hlive,hsaid,hfull,hfit,hnone⟩ := hs
  change Safe (do
    s.kept pr ρ k ⟨.var y,[]⟩
    let (_,s') ← rest (.vars e.gone ρ) s
    let (a,s'') ← s'.place ρ ⟨.var y,[]⟩ true
    let was := match s''.read a with | .ok u => u | _ => .none
    onE rest k e (← (s''.loses was).write a v) ρ) _
  rw [capture_kept_core hf hat keptFull]
  change Safe ((rest (.vars e.gone ρ) s).bind fun (_,s') => do
    let (a,s'') ← s'.place ρ ⟨.var y,[]⟩ true
    let was := match s''.read a with | .ok u => u | _ => .none
    onE rest k e (← (s''.loses was).write a v) ρ) _
  refine Safe.bind (clean v s hh hat hlive hsaid hfit hfull okClean) fun (z,s') hc ⟨g',hg,hat',hlive',hsaid',hfit'⟩ => ?_
  let r := side g' s s' v z hg hh hc hat' hlive' hsaid' hfit'
  have fit : Fits g'.S false g'.T v (g'.S.ty k y) := (sameTy.trans r.world.symm) ▸ hfit'
  let c := M.cx k
  let wc := putCleanW c (reset w i) x e.gone
  let G := (putHand c (reset w i) x).1
  have hSaid : Said g' ρ s' v (handTy c y) G.v := sameTy ▸ hsaid'
  have suffix := captured_put_core_side (S := M.S) (c := c) (g := g') (k := k) (ρ := ρ)
    (st := s') (w := wc) (d := M.dead k i) (y := y) (x := x) (v := v)
    (G := G) (known := w.f.nums) hat' hlive' hSaid hfull (sameTy ▸ hfit') arena okGets okStore r
  have eq : judgeAfter (M.cx k) i w = wholePutPost (M.cx k) (reset w i) y x e.gone := put_whole_after hj gone
  have cont : ∀ s'', AtCore (M.cx k) g' ρ s'' (wholePutPost (M.cx k) (reset w i) y x e.gone).f →
      Live M.S g' k ρ s'' (M.dead k i) → Safe (onE rest k e s'' ρ) fun (v,s) => M.Ret k g v s := by
    intro s'' hat'' hlive''
    exact on_core_live_dead hg ((congrArg W.f eq).symm ▸ hat'') hlive'' dead guard selected edge
      (by intro q hbad; rw [hw] at hbad; cases hbad)
  exact Ku.Event.Safe.bind_then_pair
    (r := s'.place ρ ⟨.var y,[]⟩ true)
    (f := fun a s => (s.loses (match s.read a with | .ok u => u | _ => .none)).write a v)
    (g := fun s => onE rest k e s ρ)
    (P := fun s => AtCore c g' ρ s (wholePutTail c w.f.nums y x G c wc).2.f ∧ Live M.S g' k ρ s (M.dead k i))
    suffix (fun s'' ⟨ha,hl⟩ => cont s'' ha hl)

#print axioms put_whole_mine_event_core
#print axioms put_whole_capture_event_core
end Ku.Event.Revised
