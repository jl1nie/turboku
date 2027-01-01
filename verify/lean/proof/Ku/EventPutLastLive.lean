import Ku.EventPutAfterClean
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000

/-- G/H: pre-write cleanup carries the actual hand value. This contract
concerns only the .vars continuation, not the enclosing put or its edge. -/
def PutCarryClean (S : World) (c : Cx) (k : Nat) (rest : Rest) (g : Call) (ρ : Env)
    (st : St) (w : W) (gone : List (Nat × Bool)) (v : Val) (t : Ty) (G : Judge.Got) (d : List Nat) : Prop :=
  At c g ρ st w.f → Live S g k ρ st d → Said g ρ st v t G.v →
  Fits g.S false g.T v t → G.v.has = .full →
  Ok c (putCleanJ gone G c w).2 →
  Safe (rest (.vars gone ρ) st) fun (_,s) =>
    ∃ g', Grown g g' ∧ At c g' ρ s (putCleanJ gone G c w).2.f ∧
      Live S g' k ρ s d ∧ Said g' ρ s v t G.v ∧ Fits g'.S false g'.T v t

/-- G/H/I local facts still needed for the real destination after cleanup.
No AtMore, Live, Cov, Typ or Tab of a post-write state is assumed. -/
structure PutLastSide (c : Cx) (g : Call) (ρ : Env) (st : St) (w : W)
    (p : Place) (room : Nat) (t : Ty) (v : Val) (G : Judge.Got) : Prop where
  ty : ReadType c g ρ p (.list room t) false
  rootFull : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full
  rely : Rely c g ρ
  apart : ∀ q ∈ (find (lastPlace p) false c w).1.at_, Apart c g ρ q (turns g.S.D t)
  node : ∀ a s, st.place ρ (lastPlace p) true = .ok (a,s) → (g.T a.o).node = true → ∀ r ∈ refs v, There st r ∧ Firm g r
  outSafe : ∀ a s, st.place ρ (lastPlace p) true = .ok (a,s) →
    WriteOutSafe c g (s.loses (match s.read a with | .ok u => u | _ => .none)) a v
  aside : ∀ a s s', st.place ρ (lastPlace p) true = .ok (a,s) →
    (s.loses (match s.read a with | .ok u => u | _ => .none)).write a v = .ok s' →
    Aside g ρ s' (putAfterClean c w p G).f

theorem last_kept {pr : Prog} {st : St} {ρ : Env} {k : Nat} {p : Place} :
    st.kept pr ρ k (lastPlace p) = .ok () := by
  cases p with
  | mk root way => cases root <;> cases way <;> rfl

theorem put_last_event_live {pr : Prog} {rest : Rest} {fuel k i room x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {M : Form} {g : Call}
    {w : W} {p : Place}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .put (lastPlace p) x)
    (fresh : e.anew = false)
    (hj : ((M.cx k).f.evs.getD i default).what = .put (lastPlace p) x)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtMore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (shape : MorePlace p)
    (agree : pr.solo k x = (M.cx k).D.own (handTy (M.cx k) x))
    (move : pr.solo k x = true → HandMoveRule (M.cx k) g ρ st (reset w i) x)
    (okHand : Ok (M.cx k) (putHand (M.cx k) (reset w i) x).2)
    (okClean : Ok (M.cx k) (putCleanW (M.cx k) (reset w i) x e.gone))
    (clean : ∀ v s, st.hand ρ x (pr.solo k x) = .ok (v,s) →
      PutCarryClean M.S (M.cx k) k rest g ρ s (putHand (M.cx k) (reset w i) x).2
        e.gone v (handTy (M.cx k) x) (putHand (M.cx k) (reset w i) x).1 (M.dead k i))
    (arena : arenaTy (M.cx k).D (handTy (M.cx k) x) = false)
    (okFind : let wc := putCleanW (M.cx k) (reset w i) x e.gone
      Ok (M.cx k) (find (lastPlace p) false (M.cx k) wc).2)
    (okPrep : let c := M.cx k; let wc := putCleanW c (reset w i) x e.gone
      let (r,fw) := find (lastPlace p) false c wc; Ok c (putPrepW c r fw))
    (okWrites : let c := M.cx k; let wc := putCleanW c (reset w i) x e.gone
      let (r,fw) := find (lastPlace p) false c wc
      Ok c (putWritesW c r (putHand c (reset w i) x).1 (putPrepW c r fw)))
    (okStores : let c := M.cx k; let wc := putCleanW c (reset w i) x e.gone
      let (r,fw) := find (lastPlace p) false c wc
      let bw := putBaseW c (lastPlace p) r (putWritesW c r (putHand c (reset w i) x).1 (putPrepW c r fw))
      Ok c (putStoresW c r (putHand c (reset w i) x).1 bw.1 bw.2))
    (side : ∀ g' s v, Grown g g' →
      At (M.cx k) g' ρ s (putCleanW (M.cx k) (reset w i) x e.gone).f →
      Live M.S g' k ρ s (M.dead k i) →
      PutLastSide (M.cx k) g' ρ s (putCleanW (M.cx k) (reset w i) x e.gone)
        p room (handTy (M.cx k) x) v (putHand (M.cx k) (reset w i) x).1)
    (dead : DeadEdges M k e (M.dead k i))
    (guard : GuardRule (M.cx k) ρ e (judgeAfter (M.cx k) i w).f)
    (selected : SelectedRule (M.cx k) i w ρ e)
    (edge : MoreEdgeRule M rest k i w g ρ) :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [Ku.Event.put_machine hf he hw fresh]
  refine Safe.bind (hand_live (w := reset w i) h.toAt live agree okHand move) fun (v,s) hh hs => ?_
  obtain ⟨hat,hlive,hsaid,hfull,hfit,hnone⟩ := hs
  simp only [last_kept,bind,Got.bind]
  refine Safe.bind (clean v s hh hat hlive hsaid hfit hfull okClean) fun (_,s') hc ⟨g',hg,hat',hlive',hsaid',hfit'⟩ => ?_
  let r := side g' s' v hg hat' hlive'
  let suffix :=  put_last_after_clean hat' hlive' shape r.ty r.rootFull hfit' hnone hsaid' hfull r.rely
    okFind arena okPrep okWrites okStores r.apart r.node r.outSafe r.aside
  have eq : judgeAfter (M.cx k) i w = putAfterClean (M.cx k) (putCleanW (M.cx k) (reset w i) x e.gone) p (putHand (M.cx k) (reset w i) x).1 := by
    rw [put_after hj (by simp [lastPlace]) gone,put_post_last]
  have cont : ∀ s'', AtMore (M.cx k) g' ρ s'' (putAfterClean (M.cx k) (putCleanW (M.cx k) (reset w i) x e.gone) p (putHand (M.cx k) (reset w i) x).1).f →
      Live M.S g' k ρ s'' (M.dead k i) → Safe (onE rest k e s'' ρ) fun (v,s) => M.Ret k g v s := by
    intro s'' hat'' hlive''
    exact on_more_live_dead hg ((congrArg W.f eq).symm ▸ hat'') hlive'' dead guard selected edge
      (by intro q hbad; rw [hw] at hbad; cases hbad)
  have hlocal := Safe.bind suffix (fun s'' _ ⟨hat'',hlive''⟩ => cont s'' hat'' hlive'')
  cases hp : s'.place ρ (lastPlace p) true with
  | bad why => simpa [bind,Got.bind,hp] using hlocal
  | stop => trivial
  | ok as =>
    cases as with
    | mk a s0 =>
      cases hr : s0.read a <;> simpa only [bind,Got.bind,hp,hr] using hlocal

#print axioms last_kept
#print axioms put_last_event_live
end Ku.Event.Revised
