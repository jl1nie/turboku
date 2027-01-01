import Ku.EventPastHand
import Ku.EventPastSet
import Ku.EventArgsLive
import Ku.EventCallLive
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2000000

theorem hand_payload_core {c : Cx} {g : Call} {ρ : Env} {st s : St}
    {w : W} {x : Nat} {own : Bool} {v : Val} {p : Payload}
    (h : AtCore c g ρ st w.f) (full : (w.f.vs.getD x {}).has = .full)
    (agree : own = c.D.own (handTy c x))
    (ok : Ok c (hand x c w).2)
    (rule : own = true → HandMoveRule c g ρ st w x)
    (off : own = true → Off x p.got.v.loans)
    (payload : PayloadGood g ρ st p)
    (hh : st.hand ρ x own = .ok (v,s)) : PayloadGood g ρ s p := by
  obtain ⟨o,b,hl,hb,hlive,hr,hne,hfit,_⟩ := hand_said_before_core h full ok
  cases own with
  | false =>
    have howned := plain_no_owned hfit (by rw [h.typ.D,← agree])
    rw [hand_copy hr hne (by simp [howned])] at hh
    cases hh
    exact payload
  | true =>
    have r := rule rfl
    obtain ⟨s',hw,hhand⟩ := hand_write hl hb hlive hne
      (.inr rfl : b.val.owned.isEmpty = false ∨ true = true)
    rw [hhand] at hh
    cases hh
    exact ⟨said_after_move payload.1 (write_left hw (hand_write_lasts hw (r.arena o hl)))
      (r.lone o hl) h.tab (off rfl),payload.2⟩

theorem args_live_core {S : World} {k : Nat} {d : List Nat} {c : Cx} {g : Call} {ρ : Env} {own : Nat → Bool}
    {xs : List Nat} {st : St} {w : W} {ps : List Payload}
    (ha : AtCore c g ρ st w.f) (live : Live S g k ρ st d) (hp : PayloadsGood g ρ st ps)
    (ok : Ok c (argsRun c xs w).2)
    (rules : ArgsLiveRules c g ρ own xs st w ps) :
    Safe (xs.foldlM (argE own ρ) (ps.map Payload.val,st)) fun (vs,s) =>
      AtCore c g ρ s (argsRun c xs w).2.f ∧ Live S g k ρ s d ∧
      ∃ qs, PayloadsGood g ρ s qs ∧ qs.map Payload.val = vs ∧
      qs.map Payload.got = ps.map Payload.got ++ (argsRun c xs w).1 ∧
      qs.map Payload.ty = ps.map Payload.ty ++ xs.map (handTy c) := by
  induction xs generalizing st w ps with
  | nil => exact ⟨ha,live,ps,hp,rfl,by simp [argsRun,pure,ReaderT.pure,StateT.pure],by simp⟩
  | cons x xs ih =>
    rw [argsRun_cons] at ok ⊢
    obtain ⟨r,rs⟩ := rules
    have okHand : Ok c (hand x c w).2 := argsRun_mono xs _ ok
    have hhand := hand_live_core ha live r.agree okHand r.move
    have eq : (x::xs).foldlM (argE own ρ) (ps.map Payload.val,st) =
        (st.hand ρ x (own x)).bind fun (v,s) =>
          xs.foldlM (argE own ρ) (ps.map Payload.val ++ [v],s) := by
      simp only [List.foldlM_cons,argE]
      cases he : st.hand ρ x (own x) with
      | stop => rfl
      | bad z => rfl
      | ok q => cases q; rfl
    rw [eq]
    refine Safe.bind hhand fun (v,s) hh ⟨ha',hl',hsaid,hfull,hfit,_⟩ => ?_
    let p : Payload := {val := v, ty := handTy c x, got := (hand x c w).1}
    have hp' : PayloadsGood g ρ s (ps ++ [p]) := by
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hand_payload_core ha (hand_full_ok okHand) r.agree okHand r.move (fun e => r.frame e q hq) (hp q hq) hh
      · cases List.mem_singleton.mp hq
        exact ⟨hsaid,hfit,hfull⟩
    have htail := ih ha' hl' hp' ok (rs v s hh)
    rw [List.map_append] at htail
    exact htail.map fun (_,s') ⟨ha'',hl'',qs,hqs,hvals,hgots,htys⟩ =>
      ⟨ha'',hl'',qs,hqs,hvals,by cases he : hand x c w; simp_all [p,List.map_append,List.append_assoc],
        by simpa [p,List.map_append,List.append_assoc] using htys⟩

theorem who_safe_core {c : Cx} {g : Call} {ρ : Env} {st : St}
    {w : W} {f : Who} (h : AtCore c g ρ st w.f) (ready : WhoReady c w f) :
    Safe (whoE st ρ f) fun (j,vars) =>
      (f = .fn j ∧ vars = []) ∨
        ∃ x, f = .val x ∧ j ∈ (w.f.vs.getD x {}).codes ∧ EnvT g.S g.T j vars := by
  cases f with
  | fn j => exact .inl ⟨rfl,rfl⟩
  | val x =>
    obtain ⟨full,params,ret,hty⟩ := ready
    obtain ⟨o,b,hl,hb,hbl,hr,hne,hval⟩ := hand_source h.cov full
    have hf : Fits g.S false g.T b.val (handTy c x) := by
      rcases h.typ.typed.fits o b hb with h | h'
      · exact (hne h).elim
      · rw [(h.typ.vars x o hl).1] at h'; exact h'
    have hcode : ∃ j vars, b.val = .code j vars ∧ EnvT g.S g.T j vars := by
      generalize hbv : b.val = v at hf ⊢
      rcases hty with hty | hty <;> rw [hty] at hf <;> cases hf
      · contradiction
      · rename_i h; simp [Ty.int] at h
      · rename_i h; simp [Ty.int] at h
      · rename_i h1 h2 h3 h4 h5
        exact ⟨_,_,rfl,fun x o ho => by first | exact h1 x o (Num.lookup_mem ho) | exact h2 x o (Num.lookup_mem ho) | exact h3 x o (Num.lookup_mem ho) | exact h4 x o (Num.lookup_mem ho) | exact h5 x o (Num.lookup_mem ho)⟩
      · contradiction
      · rename_i h; simp [Ty.int] at h
      · rename_i h; simp [Ty.int] at h
      · rename_i h1 h2 h3 h4 h5
        exact ⟨_,_,rfl,fun x o ho => by first | exact h1 x o (Num.lookup_mem ho) | exact h2 x o (Num.lookup_mem ho) | exact h3 x o (Num.lookup_mem ho) | exact h4 x o (Num.lookup_mem ho) | exact h5 x o (Num.lookup_mem ho)⟩
    obtain ⟨j,vars,he,henv⟩ := hcode
    have hmem : (j,vars) ∈ codesOf b.val := by rw [he]; simp [codesOf]
    have hj := (hval.codes (j,vars) hmem).1
    rw [he] at hr
    rw [who_value hr]
    exact .inr ⟨x,rfl,hj,henv⟩

def CallCoreRule (S : World) (c : Cx) (g : Call) (k : Nat) (ρ : Env) (st : St) (w : W)
    (rest : Rest) (own : Nat → Bool) (f : Who) (args : List Nat) (r : Nat) (d : List Nat) : Prop :=
  ∀ vs s j vars ps,
    args.foldlM (argE own ρ) ([],st) = .ok (vs,s) →
    AtCore c g ρ s (argsRun c args w).2.f → Live S g k ρ s d →
    PayloadsGood g ρ s ps → ps.map Payload.val = vs →
    ps.map Payload.got = (argsRun c args w).1 →
    ps.map Payload.ty = args.map (handTy c) →
    whoE s ρ f = .ok (j,vars) →
    ((f = .fn j ∧ vars = []) ∨
      ∃ x, f = .val x ∧ j ∈ ((argsRun c args w).2.f.vs.getD x {}).codes ∧ EnvT g.S g.T j vars) →
    Safe (rest (.call j vs vars) s) fun (v,s') =>
      ∃ g', Grown g g' ∧ Called c g' ρ s' w f args r v ∧
        TypCore c g' ρ s' ∧ Tab c g' ρ s' ∧ Fine g'.S g'.T k ρ s' ∧
        s'.asked = s.asked ∧ s'.small = s.small ∧ Settled g' ρ s' ∧ ArenasOk g'.S g'.T s' ∧ More g' ρ s' (callW c w f args).f

theorem event_call_core {pr : Prog} {rest : Rest} {fuel k i r : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {f : Who} {args : List Nat}
    {g : Call} {w : W} {M : Form}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .call r f args)
    (hj : ((M.cx k).f.evs.getD i default).what = .call r f args)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (world : g.S.ty k r = handTy (M.cx k) r)
    (okArgs : Ok (M.cx k) (argsRun (M.cx k) args (reset w i)).2)
    (argRules : ArgsLiveRules (M.cx k) g ρ (pr.solo k) args st (reset w i) [])
    (whoType : WhoReady (M.cx k) (argsRun (M.cx k) args (reset w i)).2 f)
    (callRule : CallCoreRule M.S (M.cx k) g k ρ st (reset w i) rest (pr.solo k) f args r (M.dead k i))
    (frame : ∀ vs s j vars, args.foldlM (argE (pr.solo k) ρ) ([],st) = .ok (vs,s) →
      whoE s ρ f = .ok (j,vars) → CallFrameRule rest g ρ s j vs vars)
    (assign : ∀ g' vs s0 j vars v s, Grown g g' →
      args.foldlM (argE (pr.solo k) ρ) ([],st) = .ok (vs,s0) →
      whoE s0 ρ f = .ok (j,vars) → rest (.call j vs vars) s0 = .ok (v,s) →
      AtCore (M.cx k) g' ρ s (callCleared (M.cx k) (reset w i) f args).f →
      Live M.S g' k ρ s (M.dead k i) → Called (M.cx k) g' ρ s (reset w i) f args r v →
      AssignDeadRule (M.cx k) g' k ρ s (callCleared (M.cx k) (reset w i) f args) r v
        (callG (M.cx k) (reset w i) f args) (M.dead k i))
    (ready : ∀ g' vs s0 j vars v s, Grown g g' →
      args.foldlM (argE (pr.solo k) ρ) ([],st) = .ok (vs,s0) →
      whoE s0 ρ f = .ok (j,vars) → rest (.call j vs vars) s0 = .ok (v,s) →
      AtCore (M.cx k) g' ρ s (callCleared (M.cx k) (reset w i) f args).f →
      Live M.S g' k ρ s (M.dead k i) → Called (M.cx k) g' ρ s (reset w i) f args r v →
      ScalarReady (g'.S.ty k r) v)
    (okGets : callComes (M.cx k) (reset w i) f args = true → Ok (M.cx k) (callStored (M.cx k) (reset w i) f args r))
    (okClean : callComes (M.cx k) (reset w i) f args = true →
      Ok (M.cx k) (cleanJ e.gone (M.cx k) (callStored (M.cx k) (reset w i) f args r)).2)
    (clean : ∀ g' s ρ', CoreCleanRule M.S (M.cx k) k rest g' ρ' s
      (callStored (M.cx k) (reset w i) f args r) e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : ∀ ρ', CoreGuardRule (M.cx k) ρ' e (judgeAfter (M.cx k) i w).f)
    (selected : ∀ ρ', CoreSelectedRule (M.cx k) i w ρ' e)
    (edge : ∀ ρ', CoreEdgeRule M rest k i w g ρ') :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [call_machine hf he hw]
  have hargs := args_live_core (w := reset w i) (own := pr.solo k) (ps := []) h live (by simp [PayloadsGood]) okArgs argRules
  refine Safe.bind hargs fun (vs,s) hargs' ⟨ha,hl,ps,hps,hvs,hgs,hts⟩ => ?_
  refine Safe.bind (who_safe_core ha whoType) fun (j,vars) hwho hsel => ?_
  have hcall := callRule vs s j vars ps hargs' ha hl hps hvs (by simpa using hgs)
    (by simpa using hts) hwho hsel
  refine Safe.bind hcall fun (v,s') hrun ⟨g',hg,hcalled,ht',hb',fine,asked,small,settled,arenas,hmore⟩ => ?_
  have hl' := hl.call_frame hg fine asked small settled (frame vs s j vars hargs' hwho v s' hrun) arenas
  have world' : g'.S.ty k r = handTy (M.cx k) r := by
    obtain ⟨U,rfl,_⟩ := hg; exact world
  have at' : AtCore (M.cx k) g' ρ s' (callCleared (M.cx k) (reset w i) f args).f :=
    ⟨clear_asked_cov hcalled.cov,ht',hb',hmore⟩
  have hs := assign_core at' hl' (world'.symm ▸ hcalled.fits) (ready g' vs s j vars v s' hg hargs' hwho hrun at' hl' hcalled) world'
    hcalled.said hcalled.full (assign g' vs s j vars v s' hg hargs' hwho hrun at' hl' hcalled) (okGets hcalled.comes)
  exact Safe.bind hs fun (s'',ρ') _ ⟨g'',grow,_,hat,hl''⟩ => by
    have after := (call_after (w := w) hj gone).trans (call_fact_true (gone := e.gone) hcalled.comes)
    exact done_core_live_dead (w := w) (i := i) (mid := callStored (M.cx k) (reset w i) f args r)
      (hg.trans grow) hat hl'' (okClean hcalled.comes) (clean g'' s'' ρ') after.symm
      dead (guard ρ') (selected ρ') (edge ρ') (by intro p hp; rw [hw] at hp; cases hp)

#print axioms hand_payload_core
#print axioms args_live_core
#print axioms who_safe_core
#print axioms event_call_core
end Ku.Event.Revised
