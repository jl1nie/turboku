import Ku.EventSwapTailLink
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000

/-- Stage-local G/H/I conditions. In particular, no post-At or Live for
the swap is included, and the address used by the write must be the
one actually found by the preceding read. -/
structure SwapOtherSide (c : Cx) (g : Call) (k : Nat) (ρ : Env) (st : St)
    (a : Base.At) (r : Found) (t : Ty) (d : List Nat) (w : W)
    (G was : Judge.Got) (old : Nat) (v u : Val) : Prop where
  apart : ∀ q ∈ r.at_, Apart c g ρ q (turns g.S.D t)
  node : (g.T a.o).node = true → ∀ r ∈ refs v, There st r ∧ Firm g r
  rely : Rely c g ρ
  noArena : a.way = [] → NoArenaAt st a.o
  ready : a.way = [] → ∀ x, ρ.lookup x = some a.o → ScalarReady (g.T a.o).ty v
  outSafe : WriteOutSafe c g st a v
  aside : ∀ s, st.write a v = .ok s → Aside g ρ s (swapStored c r G was w).f
  mark : ∀ s, st.write a v = .ok s → SwapMarkRule c g ρ s (swapStored c r G was w) old r G was u
  oldTy : g.S.ty k old = t
  oldWorld : g.S.ty k old = handTy c old
  oldReady : ScalarReady (g.S.ty k old) u
  assign : ∀ s, st.write a v = .ok s →
    AssignDeadRule c g k ρ s (swapMarked c r G was w old) old u was d

theorem swap_machine_read {st : St} {ρ : Env} {p : Place} {v : Val} {old : Nat}
    {rest : Rest} {k : Nat} {e : Ev} :
    (do let (a,s) ← st.place ρ p
        let was ← s.read a
        if was.isNone then .bad .empty
        let (s,r) ← Base.set (← s.write a v) ρ old was
        doneE rest k e s r) =
    (readP st ρ p).bind fun (a,s,was) =>
      if was.isNone then .bad .empty
      else ((s.write a v).bind fun s' => Base.set s' ρ old was).bind fun (s',r) => doneE rest k e s' r := by
  unfold readP
  cases hp : st.place ρ p with
  | bad z => rfl
  | stop => rfl
  | ok result =>
    rcases result with ⟨a,s⟩
    cases hr : s.read a with
    | bad z => simp [bind,Got.bind,hr,pure]
    | stop => simp [bind,Got.bind,hr,pure]
    | ok u =>
      by_cases h : u.isNone = true
      · simp [bind,Got.bind,hr,h,pure]
      · simp only [bind,Got.bind,hr,h,ite_false,pure]
        cases s.write a v <;> rfl

theorem swap_other_event_live {pr : Prog} {rest : Rest} {fuel k i x old : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {M : Form} {g : Call} {w : W} {p : Place} {t : Ty}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .swap old p x)
    (fresh : e.anew = false)
    (hj : ((M.cx k).f.evs.getD i default).what = .swap old p x)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtMore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (agree : pr.solo k x = (M.cx k).D.own (handTy (M.cx k) x))
    (move : pr.solo k x = true → HandMoveRule (M.cx k) g ρ st (reset w i) x)
    (okHand : Ok (M.cx k) (swapHandW (M.cx k) (reset w i) x).2)
    (other : swapWhole (M.cx k) p = none)
    (arena : arenaTy (M.cx k).D (swapThereW (M.cx k) (reset w i) x p).1.ty = false)
    (sameTy : handTy (M.cx k) x = t)
    (typeRead : ReadType (M.cx k) g ρ p t false)
    (okThere : Ok (M.cx k) (swapThereW (M.cx k) (reset w i) x p).2)
    (okWas : Ok (M.cx k) (swapWasW (M.cx k) (reset w i) x p).2)
    (codes : ∀ a s u, Found' g ρ s a (swapThereW (M.cx k) (reset w i) x p).1 t false →
      s.read a = .ok u →
      SwapOldCodes g ρ s u
        (gatherJ (swapThereW (M.cx k) (reset w i) x p).1.at_ ([],[]) (M.cx k)
          (swapThereW (M.cx k) (reset w i) x p).2).1)
    (okWrite : Ok (M.cx k) (swapWritten (M.cx k) (swapThereW (M.cx k) (reset w i) x p).1
      (swapHandW (M.cx k) (reset w i) x).1 (swapWasW (M.cx k) (reset w i) x p).1 (swapWasW (M.cx k) (reset w i) x p).2))
    (okStore : Ok (M.cx k) (swapStored (M.cx k) (swapThereW (M.cx k) (reset w i) x p).1
      (swapHandW (M.cx k) (reset w i) x).1 (swapWasW (M.cx k) (reset w i) x p).1 (swapWasW (M.cx k) (reset w i) x p).2))
    (okMark : Ok (M.cx k) (swapMarked (M.cx k) (swapThereW (M.cx k) (reset w i) x p).1
      (swapHandW (M.cx k) (reset w i) x).1 (swapWasW (M.cx k) (reset w i) x p).1 (swapWasW (M.cx k) (reset w i) x p).2 old))
    (okBind : Ok (M.cx k) (swapMidW (M.cx k) (reset w i) old x p))
    (side : ∀ a s v u, Found' g ρ s a (swapThereW (M.cx k) (reset w i) x p).1 t false →
      AtMore (M.cx k) g ρ s (swapWasW (M.cx k) (reset w i) x p).2.f →
      Live M.S g k ρ s (M.dead k i) →
      SwapOtherSide (M.cx k) g k ρ s a (swapThereW (M.cx k) (reset w i) x p).1 t
        (M.dead k i) (swapWasW (M.cx k) (reset w i) x p).2
        (swapHandW (M.cx k) (reset w i) x).1 (swapWasW (M.cx k) (reset w i) x p).1 old v u)
    (okClean : Ok (M.cx k) (cleanJ e.gone (M.cx k) (swapMidW (M.cx k) (reset w i) old x p)).2)
    (clean : ∀ g' r s, Grown g g' →
      AtMore (M.cx k) g' r s (swapMidW (M.cx k) (reset w i) old x p).f →
      Live M.S g' k r s (M.dead k i) →
      MoreCleanRule M.S (M.cx k) k rest g' r s (swapMidW (M.cx k) (reset w i) old x p) e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : ∀ r, GuardRule (M.cx k) r e (judgeAfter (M.cx k) i w).f)
    (selected : ∀ r, SelectedRule (M.cx k) i w r e)
    (edge : ∀ r, MoreEdgeRule M rest k i w g r) :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [Ku.Event.swap_machine hf he hw fresh]
  refine Safe.bind (hand_live_more (w := reset w i) h live agree okHand move) fun (v,s) hh hs => ?_
  obtain ⟨hat,hlive,hsaid,hfull,hfit,hne⟩ := hs
  dsimp only
  rw [swap_machine_read]
  let c := M.cx k
  let r := swapThereW c (reset w i) x p
  let G := (swapHandW c (reset w i) x).1
  let was := swapWasW c (reset w i) x p
  refine Safe.bind (swap_read_prefix hat hlive typeRead okThere) fun (a,s',u) hr ⟨same,hat',hlive',found,read,hnone,atNone,ty,oldfit⟩ => ?_
  have nb : u.isNone = false := by cases u <;> simp_all [Val.isNone]
  simp only [nb,Bool.false_eq_true,ite_false]
  obtain ⟨feq,oldsaid,oldfull⟩ := swapWas_other_said hat'.toAt found read hnone oldfit (codes a s' u found read) okWas
  have hat'' : AtMore c g ρ s' was.2.f := feq.symm ▸ hat'
  let ss := side a s' v u found hat'' hlive'
  obtain ⟨q,hq,way⟩ := found.loan
  have wr := swap_other_after_read hat'' hlive' read hnone ty found.ty (sameTy ▸ hfit) oldfit oldsaid oldfull way hq
    (ss.apart q hq) ss.node ss.rely (sameTy ▸ Ku.Event.same_said same hsaid) hfull
    ss.noArena ss.ready okWrite okStore okMark okBind ss.outSafe ss.aside ss.mark ss.oldTy ss.oldWorld ss.oldReady ss.assign
  refine Safe.bind wr fun (s'',r') he ⟨g',grow,val,after,hl⟩ => ?_
  have eq := swap_after_other hj gone other arena
  exact done_more_live_dead grow after hl okClean (clean g' r' s'' grow after hl)
    (congrArg W.f eq).symm dead (guard r') (selected r') (edge r')
    (by intro q hbad; rw [hw] at hbad; cases hbad)

#print axioms swap_machine_read
#print axioms swap_other_event_live
end Ku.Event.Revised
