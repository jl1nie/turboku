import Ku.EventCarry
import Ku.EventCallHead
import Ku.EventWho
import Ku.EventSetFresh

namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def callW (c : Cx) (w : W) (f : Who) (args : List Nat) : W :=
  (callHead f args c w).2
def callG (c : Cx) (w : W) (f : Who) (args : List Nat) : Ku.Judge.Got :=
  (callHead f args c w).1.1
def callComes (c : Cx) (w : W) (f : Who) (args : List Nat) : Bool :=
  (callHead f args c w).1.2
def callCleared (c : Cx) (w : W) (f : Who) (args : List Nat) : W :=
  let u := callW c w f args
  {u with f := {u.f with asked := none}}
def callStored (c : Cx) (w : W) (f : Who) (args : List Nat) (r : Nat) : W :=
  (gets r (callG c w f args) c (callCleared c w f args)).2
def callFact (c : Cx) (w : W) (f : Who) (args : List Nat) (r : Nat)
    (gone : List (Nat × Bool)) : Fact :=
  (callThen f args (fun result => callTail r result gone) c w).2.f

theorem clear_asked_cov {g : Call} {ρ : Env} {st : St} {f : Fact}
    (hc : Cov g ρ st f) : Cov g ρ st {f with asked := none} :=
  {hc with asked := trivial}

theorem call_fact_true {c : Cx} {w : W} {f : Who} {args : List Nat} {r : Nat}
    {gone : List (Nat × Bool)} (h : callComes c w f args = true) :
    callFact c w f args r gone = (cleanJ gone c (callStored c w f args r)).2.f := by
  unfold callFact callStored callCleared callW callG callComes at *
  rw [callThen_seq]
  change (callTail r (callHead f args c w).1 gone c (callHead f args c w).2).2.f = _
  generalize he : callHead f args c w = v at *
  obtain ⟨⟨G,comes⟩,s⟩ := v
  simp only at h
  subst comes
  rfl

/-- G: successful execution of the actual recursive callee corresponds
to the judge's callAll summary. The result still has to be installed
by Base.set/Judge.gets and cleaned up, which are proved here in F. -/
structure Called (c : Cx) (g : Call) (ρ : Env) (s : St) (w : W)
    (f : Who) (args : List Nat) (r : Nat) (v : Val) : Prop where
  cov : Cov g ρ s (callW c w f args).f
  said : Said g ρ s v (handTy c r) (callG c w f args).v
  fits : Fits g.S false g.T v (handTy c r)
  full : (callG c w f args).v.has = .full
  comes : callComes c w f args = true

/-- G's boundary: only the nested .call step, not the calling event.
The actual argument fold and whoE selection are provided by F. -/
def CallRule (c : Cx) (g : Call) (ρ : Env) (st : St) (w : W)
    (rest : Rest) (own : Nat → Bool) (f : Who) (args : List Nat) (r : Nat) : Prop :=
  ∀ vs s j vars ps,
    args.foldlM (argE own ρ) ([],st) = .ok (vs,s) →
    Cov g ρ s (argsRun c args w).2.f →
    PayloadsGood g ρ s ps → ps.map Payload.val = vs →
    ps.map Payload.got = (argsRun c args w).1 →
    ps.map Payload.ty = args.map (handTy c) →
    whoE s ρ f = .ok (j,vars) →
    ((f = .fn j ∧ vars = []) ∨
      ∃ x, f = .val x ∧ j ∈ ((argsRun c args w).2.f.vs.getD x {}).codes ∧ EnvT g.S g.T j vars) →
    Safe (rest (.call j vs vars) s) fun (v,s') =>
      ∃ g', Called c g' ρ s' w f args r v

/-- F's call event: actual ordered argument hand, actual callee lookup,
G's call contract, actual fresh-or-existing set, then cleanup and edge.
Type/table and arena side conditions are named; no whole-event safety
hypothesis is used. -/
theorem event_call {pr : Prog} {rest : Rest} {fuel k i r : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {f : Who} {args : List Nat}
    {c : Cx} {g : Call} {w : W} {Q : Val × St → Prop}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .call r f args) (hc : Cov g ρ st w.f)
    (okArgs : Ok c (argsRun c args w).2)
    (argRules : ArgsRules c g ρ (pr.solo k) args st w [])
    (whoType : WhoReady c (argsRun c args w).2 f)
    (whoState : ∀ vs s, args.foldlM (argE (pr.solo k) ρ) ([],st) = .ok (vs,s) →
      Typ c g ρ s ∧ Tab c g ρ s)
    (callRule : CallRule c g ρ st w rest (pr.solo k) f args r)
    (setRule : ∀ g' v s, Called c g' ρ s w f args r v →
      SetRule c g' ρ s (callCleared c w f args) r v (callG c w f args))
    (okGets : callComes c w f args = true → Ok c (callStored c w f args r))
    (okClean : callComes c w f args = true → Ok c (cleanJ e.gone c (callStored c w f args r)).2)
    (clean : ∀ g' s ρ', CleanRule c rest g' ρ' s (callStored c w f args r) e.gone)
    (guard : ∀ ρ' s, GuardRule ρ' s e)
    (edge : ∀ g' ρ', EdgeRule rest k e g' ρ' (callFact c w f args r e.gone) Q) :
    Safe (step pr rest fuel (.ev k i ρ) st) Q := by
  rw [call_machine hf he hw]
  have hargs := args_cov (own := pr.solo k) (ps := []) hc (by simp [PayloadsGood]) okArgs argRules
  refine Safe.bind hargs fun (vs,s) hargs' ⟨hc',ps,hps,hvs,hgs,hts⟩ => ?_
  obtain ⟨ht,hb⟩ := whoState vs s hargs'
  refine Safe.bind (who_safe ⟨hc',ht,hb⟩ whoType) fun (j,vars) hwho hsel => ?_
  have hcall := callRule vs s j vars ps hargs' hc' hps hvs (by simpa using hgs)
    (by simpa using hts) hwho hsel
  refine Safe.bind hcall fun (v,s') _ ⟨g',hcalled⟩ => ?_
  have hs := set_cov (clear_asked_cov hcalled.cov) (setRule g' v s' hcalled)
    hcalled.fits hcalled.said hcalled.full (okGets hcalled.comes)
  exact Safe.bind hs fun (s'',ρ') _ hcov =>
    done_cov hcov (okClean hcalled.comes) (clean g' s'' ρ') (guard ρ')
      (fun g'' => by
        change EdgeRule rest k e g'' ρ' (cleanJ e.gone c (callStored c w f args r)).2.f Q
        rw [← call_fact_true hcalled.comes]; exact edge g'' ρ')
      (by intro p hp; rw [hw] at hp; cases hp)

#print axioms clear_asked_cov
#print axioms call_fact_true
#print axioms event_call
end Ku.Event

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- G's nested call boundary, not the enclosing event: the same caller
with a grown object table, returned value and all three At components. -/
def CallRule (c : Cx) (g : Call) (ρ : Env) (st : St) (w : W)
    (rest : Rest) (own : Nat → Bool) (f : Who) (args : List Nat) (r : Nat) : Prop :=
  ∀ vs s j vars ps,
    args.foldlM (argE own ρ) ([],st) = .ok (vs,s) →
    At c g ρ s (argsRun c args w).2.f →
    PayloadsGood g ρ s ps → ps.map Payload.val = vs →
    ps.map Payload.got = (argsRun c args w).1 →
    ps.map Payload.ty = args.map (handTy c) →
    whoE s ρ f = .ok (j,vars) →
    ((f = .fn j ∧ vars = []) ∨
      ∃ x, f = .val x ∧ j ∈ ((argsRun c args w).2.f.vs.getD x {}).codes ∧ EnvT g.S g.T j vars) →
    Safe (rest (.call j vs vars) s) fun (v,s') =>
      ∃ g', Grown g g' ∧ Called c g' ρ s' w f args r v ∧
        Typ c g' ρ s' ∧ Tab c g' ρ s'

theorem call_after {c : Cx} {i : Nat} {w : W} {e : Ev} {r : Nat} {f : Who} {args : List Nat}
    (hj : (c.f.evs.getD i default).what = .call r f args)
    (gone : c.f.gone.map (·.getD i []) = some e.gone) :
    (judgeAfter c i w).f = callFact c (reset w i) f args r e.gone := by
  unfold judgeAfter callFact reset
  rw [gone,call_judge hj]
  rfl

theorem event_call {pr : Prog} {rest : Rest} {fuel k i r : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {f : Who} {args : List Nat}
    {c : Cx} {g : Call} {w w0 : W} {M : Form}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .call r f args) (h : At c g ρ st w0.f)
    (ctx : c = M.cx k) (start : w0 = reset w i)
    (hj : (c.f.evs.getD i default).what = .call r f args)
    (gone : c.f.gone.map (·.getD i []) = some e.gone)
    (okArgs : Ok c (argsRun c args w0).2)
    (argRules : ArgsRules c g ρ (pr.solo k) args st w0 [])
    (whoType : WhoReady c (argsRun c args w0).2 f)
    (whoState : ∀ vs s, args.foldlM (argE (pr.solo k) ρ) ([],st) = .ok (vs,s) →
      Typ c g ρ s ∧ Tab c g ρ s)
    (callRule : CallRule c g ρ st w0 rest (pr.solo k) f args r)
    (setRule : ∀ g' v s, Called c g' ρ s w0 f args r v →
      SetRule c g' ρ s (callCleared c w0 f args) r v (callG c w0 f args))
    (setState : ∀ g' v s s' ρ', Called c g' ρ s w0 f args r v →
      Typ c g' ρ s → Tab c g' ρ s → Base.set s ρ r v = .ok (s',ρ') →
      Typ c g' ρ' s' ∧ Tab c g' ρ' s')
    (okGets : callComes c w0 f args = true → Ok c (callStored c w0 f args r))
    (okClean : callComes c w0 f args = true → Ok c (cleanJ e.gone c (callStored c w0 f args r)).2)
    (clean : ∀ g' s ρ', LocalCleanRule c rest g' ρ' s (callStored c w0 f args r) e.gone)
    (guard : ∀ ρ', GuardRule c ρ' e (judgeAfter c i w).f)
    (selected : ∀ ρ', SelectedAtRule c i w ρ' e)
    (edge : ∀ ρ', LocalEdgeRule M rest k i w g ρ') :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  subst c
  subst w0
  rw [call_machine hf he hw]
  have hargs := args_cov (own := pr.solo k) (ps := []) h.cov (by simp [PayloadsGood]) okArgs argRules
  refine Safe.bind hargs fun (vs,s) hargs' ⟨hc',ps,hps,hvs,hgs,hts⟩ => ?_
  obtain ⟨ht,hb⟩ := whoState vs s hargs'
  refine Safe.bind (who_safe ⟨hc',ht,hb⟩ whoType) fun (j,vars) hwho hsel => ?_
  have hcall := callRule vs s j vars ps hargs' ⟨hc',ht,hb⟩ hps hvs (by simpa using hgs)
    (by simpa using hts) hwho hsel
  refine Safe.bind hcall fun (v,s') _ ⟨g',hg,hcalled,ht',hb'⟩ => ?_
  have hs := set_cov (clear_asked_cov hcalled.cov) (setRule g' v s' hcalled)
    hcalled.fits hcalled.said hcalled.full (okGets hcalled.comes)
  exact Safe.bind hs fun (s'',ρ') hset hcov => by
    obtain ⟨htt,hbb⟩ := setState g' v s' s'' ρ' hcalled ht' hb' hset
    have after := (call_after (w := w) hj gone).trans (call_fact_true (gone := e.gone) hcalled.comes)
    exact done_cov_from hg ⟨hcov,htt,hbb⟩ (okClean hcalled.comes) (clean g' s'' ρ') after.symm
      (guard ρ') (selected ρ') (edge ρ') (by intro p hp; rw [hw] at hp; cases hp)
#print axioms call_after
#print axioms event_call
end Ku.Event.Revised
