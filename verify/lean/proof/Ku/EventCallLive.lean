import Ku.EventArgsLive
import Ku.EventLiveCallLink
import Ku.EventDefOrdinaryMore
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- The G contract is limited to the actual recursive call. Caller Live
is reconstructed with its frame guarantee, rather than assumed as a
conclusion of the entire calling event. -/
def CallLiveRule (S : World) (c : Cx) (g : Call) (k : Nat) (ρ : Env) (st : St) (w : W)
    (rest : Rest) (own : Nat → Bool) (f : Who) (args : List Nat) (r : Nat) (d : List Nat) : Prop :=
  ∀ vs s j vars ps,
    args.foldlM (argE own ρ) ([],st) = .ok (vs,s) →
    AtMore c g ρ s (argsRun c args w).2.f → Live S g k ρ s d →
    PayloadsGood g ρ s ps → ps.map Payload.val = vs →
    ps.map Payload.got = (argsRun c args w).1 →
    ps.map Payload.ty = args.map (handTy c) →
    whoE s ρ f = .ok (j,vars) →
    ((f = .fn j ∧ vars = []) ∨
      ∃ x, f = .val x ∧ j ∈ ((argsRun c args w).2.f.vs.getD x {}).codes ∧ EnvT g.S g.T j vars) →
    Safe (rest (.call j vs vars) s) fun (v,s') =>
      ∃ g', Grown g g' ∧ Called c g' ρ s' w f args r v ∧
        Typ c g' ρ s' ∧ Tab c g' ρ s' ∧ Fine g'.S g'.T k ρ s' ∧
        s'.asked = s.asked ∧ s'.small = s.small ∧ Settled g' ρ s' ∧ ArenasOk g'.S g'.T s'

theorem event_call_live {pr : Prog} {rest : Rest} {fuel k i r : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {f : Who} {args : List Nat}
    {g : Call} {w : W} {M : Form}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .call r f args)
    (hj : ((M.cx k).f.evs.getD i default).what = .call r f args)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtMore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (world : g.S.ty k r = handTy (M.cx k) r)
    (okArgs : Ok (M.cx k) (argsRun (M.cx k) args (reset w i)).2)
    (argRules : ArgsLiveRules (M.cx k) g ρ (pr.solo k) args st (reset w i) [])
    (whoType : WhoReady (M.cx k) (argsRun (M.cx k) args (reset w i)).2 f)
    (callRule : CallLiveRule M.S (M.cx k) g k ρ st (reset w i) rest (pr.solo k) f args r (M.dead k i))
    (frame : ∀ vs s j vars, args.foldlM (argE (pr.solo k) ρ) ([],st) = .ok (vs,s) →
      whoE s ρ f = .ok (j,vars) → CallFrameRule rest g ρ s j vs vars)
    (assign : ∀ g' v s, Grown g g' → Called (M.cx k) g' ρ s (reset w i) f args r v →
      AssignDeadRule (M.cx k) g' k ρ s (callCleared (M.cx k) (reset w i) f args) r v
        (callG (M.cx k) (reset w i) f args) (M.dead k i))
    (ready : ∀ g' v s, Grown g g' → Called (M.cx k) g' ρ s (reset w i) f args r v →
      ScalarReady (g'.S.ty k r) v)
    (okGets : callComes (M.cx k) (reset w i) f args = true → Ok (M.cx k) (callStored (M.cx k) (reset w i) f args r))
    (more : (callStored (M.cx k) (reset w i) f args r).f.more = none)
    (okClean : callComes (M.cx k) (reset w i) f args = true →
      Ok (M.cx k) (cleanJ e.gone (M.cx k) (callStored (M.cx k) (reset w i) f args r)).2)
    (clean : ∀ g' s ρ', MoreCleanRule M.S (M.cx k) k rest g' ρ' s
      (callStored (M.cx k) (reset w i) f args r) e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : ∀ ρ', GuardRule (M.cx k) ρ' e (judgeAfter (M.cx k) i w).f)
    (selected : ∀ ρ', SelectedRule (M.cx k) i w ρ' e)
    (edge : ∀ ρ', MoreEdgeRule M rest k i w g ρ') :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [call_machine hf he hw]
  have hargs := args_live_more (w := reset w i) (own := pr.solo k) (ps := []) h live (by simp [PayloadsGood]) okArgs argRules
  refine Safe.bind hargs fun (vs,s) hargs' ⟨ha,hl,ps,hps,hvs,hgs,hts⟩ => ?_
  refine Safe.bind (who_safe ⟨ha.cov,ha.typ,ha.tab⟩ whoType) fun (j,vars) hwho hsel => ?_
  have hcall := callRule vs s j vars ps hargs' ha hl hps hvs (by simpa using hgs)
    (by simpa using hts) hwho hsel
  refine Safe.bind hcall fun (v,s') hrun ⟨g',hg,hcalled,ht',hb',fine,asked,small,settled,arenas⟩ => ?_
  have hl' := hl.call_frame hg fine asked small settled (frame vs s j vars hargs' hwho v s' hrun) arenas
  have world' : g'.S.ty k r = handTy (M.cx k) r := by
    obtain ⟨U,rfl,_⟩ := hg; exact world
  have at' : At (M.cx k) g' ρ s' (callCleared (M.cx k) (reset w i) f args).f :=
    ⟨clear_asked_cov hcalled.cov,ht',hb'⟩
  have hs := assign_dead at' hl' (world'.symm ▸ hcalled.fits) (ready g' v s' hg hcalled) world'
    hcalled.said hcalled.full (assign g' v s' hg hcalled) (okGets hcalled.comes)
  exact Safe.bind hs fun (s'',ρ') _ ⟨g'',grow,_,hat,hl''⟩ => by
    have after := (call_after (w := w) hj gone).trans (call_fact_true (gone := e.gone) hcalled.comes)
    exact done_more_live_dead (w := w) (i := i) (mid := callStored (M.cx k) (reset w i) f args r)
      (hg.trans grow) (AtMore.no_more hat more) hl'' (okClean hcalled.comes) (clean g'' s'' ρ') after.symm
      dead (guard ρ') (selected ρ') (edge ρ') (by intro p hp; rw [hw] at hp; cases hp)

#print axioms event_call_live
end Ku.Event.Revised
