import Ku.EventScope
import Ku.EventPastCall
import Ku.EventAssignSites
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- I checks the actual Judge code set after preparing arguments. This
is the exact point where whoE resolves the machine function. -/
def whoScopeCheck (xs : List Nat) (w : W) : Who → Bool
  | .fn j => xs.contains j
  | .val x => (w.f.vs.getD x {}).codes.all xs.contains

theorem who_scoped_core {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {f : Who} {xs : List Nat}
    (h : AtCore c g ρ st w.f) (ready : WhoReady c w f)
    (check : whoScopeCheck xs w f = true) :
    Safe (whoE st ρ f) fun (j,vars) => j ∈ xs ∧
      ((f = .fn j ∧ vars = []) ∨
        ∃ x, f = .val x ∧ j ∈ (w.f.vs.getD x {}).codes ∧ EnvT g.S g.T j vars) := by
  apply (who_safe_core h ready).map
  rintro ⟨j,vars⟩ htarget
  refine ⟨?_,htarget⟩
  rcases htarget with ⟨rfl,_⟩ | ⟨x,rfl,hj,_⟩
  · simpa [whoScopeCheck] using check
  · simp only [whoScopeCheck,List.all_eq_true] at check
    simpa using check j hj

/-- Direct calls derive the check from the actual selected event and
the validated function graph, so do not burden the individual event
with an independent call-target premise. -/
theorem direct_call_scope_check {p : Loaded} {xs : List Nat} {k j r : Nat}
    {e : Mean.Node} {args : List Nat} {w : W}
    (check : functionScopeCheck p xs = true) (hk : k ∈ xs)
    (he : e ∈ (p.fs.getD k default).evs.toList)
    (hw : e.what = .call r (.fn j) args) :
    whoScopeCheck xs w (.fn j) = true := by
  have hm := machine_named_in_scope check hk he (j := j) (by simp [hw,machineNamed])
  simpa [whoScopeCheck] using hm

/-- For an actual successful dynamic dispatch, the code-set inspection
gives membership in the same checked scope; this is not a universally
assumed property of all possible machine callees. -/
theorem dynamic_call_scope {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {x j : Nat} {vars : Env} {xs : List Nat}
    (h : AtCore c g ρ st w.f) (ready : WhoReady c w (.val x))
    (check : whoScopeCheck xs w (.val x) = true)
    (actual : whoE st ρ (.val x) = .ok (j,vars)) : j ∈ xs := by
  have hs := who_scoped_core h ready check
  rw [actual] at hs
  exact hs.1

/-- Destructors are called from values rather than source .call events.
Their exact runtime identifiers require the owner-provenance invariant
in G; this check makes that remaining route explicit. -/
def cleanupScopeCheck (xs : List Nat) (l : List Val) : Bool :=
  l.all fun v => match v with | .own k _ => xs.contains k | _ => true

theorem cleanup_scope {xs : List Nat} {l : List Val} {k : Nat} {fields : List Val}
    (check : cleanupScopeCheck xs l = true) (h : .own k fields ∈ l) : k ∈ xs := by
  simp only [cleanupScopeCheck,List.all_eq_true] at check
  simpa using check (.own k fields) h

def ScopedCallCoreRule (xs : List Nat) (S : World) (c : Cx) (g : Call) (k : Nat) (ρ : Env) (st : St) (w : W)
    (rest : Rest) (own : Nat → Bool) (f : Who) (args : List Nat) (r : Nat) (d : List Nat) : Prop :=
  ∀ vs s j vars ps,
    args.foldlM (argE own ρ) ([],st) = .ok (vs,s) →
    AtCore c g ρ s (argsRun c args w).2.f → Live S g k ρ s d →
    PayloadsGood g ρ s ps → ps.map Payload.val = vs →
    ps.map Payload.got = (argsRun c args w).1 →
    ps.map Payload.ty = args.map (handTy c) →
    whoE s ρ f = .ok (j,vars) → j ∈ xs →
    ((f = .fn j ∧ vars = []) ∨
      ∃ x, f = .val x ∧ j ∈ ((argsRun c args w).2.f.vs.getD x {}).codes ∧ EnvT g.S g.T j vars) →
    Safe (rest (.call j vs vars) s) fun (v,s') =>
      ∃ g', Grown g g' ∧ Called c g' ρ s' w f args r v ∧
        TypCore c g' ρ s' ∧ Tab c g' ρ s' ∧ Fine g'.S g'.T k ρ s' ∧
        s'.asked = s.asked ∧ s'.small = s.small ∧ Settled g' ρ s' ∧ ArenasOk g'.S g'.T s' ∧ More g' ρ s' (callW c w f args).f


/-- Existing F call preservation can use a continuation only for the
checked set. The target proof uses the actual who selection produced
by F rather than assuming that every machine function is in scope. -/
theorem call_core_rule_scoped {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {w : W} {rest : Rest} {own : Nat → Bool}
    {f : Who} {args : List Nat} {r : Nat} {d xs : List Nat}
    (check : whoScopeCheck xs (argsRun c args w).2 f = true)
    (rule : ScopedCallCoreRule xs S c g k ρ st w rest own f args r d) :
    CallCoreRule S c g k ρ st w rest own f args r d := by
  intro vs s j vars ps hm ha hl hp hvs hg ht who selected
  have member : j ∈ xs := by
    rcases selected with ⟨rfl,_⟩ | ⟨x,rfl,hj,_⟩
    · simpa [whoScopeCheck] using check
    · simp only [whoScopeCheck,List.all_eq_true] at check
      simpa using check j hj
  exact rule vs s j vars ps hm ha hl hp hvs hg ht who member selected

theorem event_call_scoped_core {pr : Prog} {rest : Rest} {fuel k i r : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {f : Who} {args : List Nat}
    {g : Call} {w : W} {M : Form} {xs : List Nat}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .call r f args)
    (hj : ((M.cx k).f.evs.getD i default).what = .call r f args)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (world : g.S.ty k r = handTy (M.cx k) r)
    (okArgs : Ok (M.cx k) (argsRun (M.cx k) args (reset w i)).2)
    (argRules : ArgsLiveRules (M.cx k) g ρ (pr.solo k) args st (reset w i) [])
    (whoType : WhoReady (M.cx k) (argsRun (M.cx k) args (reset w i)).2 f)
    (callRule : ScopedCallCoreRule xs M.S (M.cx k) g k ρ st (reset w i) rest (pr.solo k) f args r (M.dead k i))
    (scopeCheck : whoScopeCheck xs (argsRun (M.cx k) args (reset w i)).2 f = true)
    (frame : ∀ vs s j vars, args.foldlM (argE (pr.solo k) ρ) ([],st) = .ok (vs,s) →
      whoE s ρ f = .ok (j,vars) → CallFrameRule rest g ρ s j vs vars)
    (assign : ∀ g' vs s0 j vars v s, Grown g g' →
      args.foldlM (argE (pr.solo k) ρ) ([],st) = .ok (vs,s0) →
      whoE s0 ρ f = .ok (j,vars) → rest (.call j vs vars) s0 = .ok (v,s) →
      AtCore (M.cx k) g' ρ s (callCleared (M.cx k) (reset w i) f args).f →
      Live M.S g' k ρ s (M.dead k i) → Called (M.cx k) g' ρ s (reset w i) f args r v →
      AssignAfterContracts (M.cx k) g' k ρ s (callCleared (M.cx k) (reset w i) f args) r v
        (callG (M.cx k) (reset w i) f args))
    (check : assignSiteCheck (M.cx k).f fn e (M.dead k i)
      (callCleared (M.cx k) (reset w i) f args).f = true ∧
      arenaNamesCheck (callCleared (M.cx k) (reset w i) f args).f = true)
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
  have hcall := call_core_rule_scoped scopeCheck callRule vs s j vars ps hargs' ha hl hps hvs (by simpa using hgs)
    (by simpa using hts) hwho hsel
  refine Safe.bind hcall fun (v,s') hrun ⟨g',hg,hcalled,ht',hb',fine,asked,small,settled,arenas,hmore⟩ => ?_
  have hl' := hl.call_frame hg fine asked small settled (frame vs s j vars hargs' hwho v s' hrun) arenas
  have world' : g'.S.ty k r = handTy (M.cx k) r := by
    obtain ⟨U,rfl,_⟩ := hg; exact world
  have at' : AtCore (M.cx k) g' ρ s' (callCleared (M.cx k) (reset w i) f args).f :=
    ⟨clear_asked_cov hcalled.cov,ht',hb',hmore⟩
  have hs := assign_checked_grow_core at' hl' (world'.symm ▸ hcalled.fits) (ready g' vs s j vars v s' hg hargs' hwho hrun at' hl' hcalled) world'
    hcalled.said hcalled.full (List.mem_of_getElem? he) (by simp [writesSlot,hw]) check (assign g' vs s j vars v s' hg hargs' hwho hrun at' hl' hcalled) (okGets hcalled.comes)
  exact Safe.bind hs fun (s'',ρ') _ ⟨g'',grow,_,hat,hl''⟩ => by
    have after := (call_after (w := w) hj gone).trans (call_fact_true (gone := e.gone) hcalled.comes)
    exact done_core_live_dead (w := w) (i := i) (mid := callStored (M.cx k) (reset w i) f args r)
      (hg.trans grow) hat hl'' (okClean hcalled.comes) (clean g'' s'' ρ') after.symm
      dead (guard ρ') (selected ρ') (edge ρ') (by intro p hp; rw [hw] at hp; cases hp)


#print axioms event_call_scoped_core
#print axioms call_core_rule_scoped
#print axioms who_scoped_core
#print axioms direct_call_scope_check
#print axioms dynamic_call_scope
#print axioms cleanup_scope
end Ku.Event.Revised
