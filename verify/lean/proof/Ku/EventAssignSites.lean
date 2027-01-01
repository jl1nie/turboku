import Ku.EventAssignGrow
import Ku.EventPastDefEntry
import Ku.EventPastCall
import Ku.EventPastOpen

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 3000000

theorem event_def_ordinary_checked_core {M : Form} {pr : Prog} {rest : Rest} {fuel k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {g : Call} {w : W} {how : Make} {ps : List Part}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .def_ x how ps) (hj : ((M.cx k).f.evs.getD i default).what = .def_ x how ps)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (ordinary : defOrdinary how)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (world : g.S.ty k x = handTy (M.cx k) x)
    (metaReady : metadataRaw (M.cx k) x ps
      (defPartsJ ((M.cx k).f.evs.getD i default).extra (defPtr (M.cx k) x) ps (M.cx k) (reset w i)).2 = false)
    (shape : Shape.make M.S k (M.S.ty k x) how ps = true)
    (rules : DeadCorePartsRules M.S (M.cx k) k ((M.cx k).f.evs.getD i default).extra
      (defPtr (M.cx k) x) ρ (M.dead k i) ps (makeTypes M.S (M.S.ty k x) how ps) (reset w i) [])
    (okParts : PartsOk (M.cx k) ((M.cx k).f.evs.getD i default).extra (defPtr (M.cx k) x) ps (reset w i))
    (prepare : let p := defPrepare (M.cx k) x ((M.cx k).f.evs.getD i default).extra ps (M.cx k) (reset w i)
      Ok (M.cx k) p.2)
    (scalarSource : ScalarDefSource g ρ (g.S.ty k x) how ps)
    (assign : ∀ g' vs v s, Grown g g' → makes st ρ ps = .ok (vs,s) → built s ρ how vs = .ok v →
      let p := defPrepare (M.cx k) x ((M.cx k).f.evs.getD i default).extra ps (M.cx k) (reset w i)
      AtCore (M.cx k) g' ρ s p.2.f → Live M.S g' k ρ s (M.dead k i) →
      AssignAfterContracts (M.cx k) g' k ρ s p.2 x v p.1)
    (check : let p := defPrepare (M.cx k) x ((M.cx k).f.evs.getD i default).extra ps (M.cx k) (reset w i)
      assignSiteCheck (M.cx k).f fn e (M.dead k i) p.2.f = true ∧ arenaNamesCheck p.2.f = true)
    (okGets : let p := defPrepare (M.cx k) x ((M.cx k).f.evs.getD i default).extra ps (M.cx k) (reset w i)
      Ok (M.cx k) (gets x p.1 (M.cx k) p.2).2)
    (numbers : ∀ vs s v s' ρ', makes st ρ ps = .ok (vs,s) → built s ρ how vs = .ok v →
      Base.set s ρ x v = .ok (s',ρ') →
      let p := defPrepare (M.cx k) x ((M.cx k).f.evs.getD i default).extra ps (M.cx k) (reset w i)
      ∃ ν, numOf ρ' s' ν ∧ Num.Holds (defTail (M.cx k) x how ps w.f.nums (M.cx k) (gets x p.1 (M.cx k) p.2).2).2.f.nums ν)
    (okClean : let p := defPrepare (M.cx k) x ((M.cx k).f.evs.getD i default).extra ps (M.cx k) (reset w i)
      let tail := (defTail (M.cx k) x how ps w.f.nums (M.cx k) (gets x p.1 (M.cx k) p.2).2).2
      Ok (M.cx k) (cleanJ e.gone (M.cx k) tail).2)
    (clean : ∀ g' s ρ', let p := defPrepare (M.cx k) x ((M.cx k).f.evs.getD i default).extra ps (M.cx k) (reset w i)
      let tail := (defTail (M.cx k) x how ps w.f.nums (M.cx k) (gets x p.1 (M.cx k) p.2).2).2
      CoreCleanRule M.S (M.cx k) k rest g' ρ' s tail e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : ∀ ρ', CoreGuardRule (M.cx k) ρ' e (judgeAfter (M.cx k) i w).f)
    (selected : ∀ ρ', CoreSelectedRule (M.cx k) i w ρ' e)
    (edge : ∀ ρ', CoreEdgeRule M rest k i w g ρ') :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  have shape' : Shape.make g.S k (g.S.ty k x) how ps = true := by rw [live.world]; exact shape
  obtain ⟨_,shapeReady⟩ := shape_make_types_ready ordinary shape'
  have eqTypes : makeTypes g.S (g.S.ty k x) how ps = makeTypes M.S (M.S.ty k x) how ps := by rw [live.world]
  let ts := makeTypes M.S (M.S.ty k x) how ps
  let c := M.cx k
  let extra := (c.f.evs.getD i default).extra
  let mid := defPartsJ extra (defPtr c x) ps c (reset w i)
  let p := defPrepare c x extra ps c (reset w i)
  have prep : p.2.f = mid.2.f ∧ p.1 = mergedGot mid.1 (mid.2.f.marks.map (·.var)) :=
    defPrepare_merge_checked metaReady prepare
  rw [step_ev hf he]
  simp only [evE,hw]
  refine Safe.bind (def_parts_core rules (l := []) rfl h live (by simp [Carried]) okParts) fun (vs,s) actual ⟨g',gr,ha,hl,lt,lg,hc⟩ => ?_
  have hc' : Carried g' ρ s (linked vs ts mid.1) := by
    change Carried g' ρ s ([] ++ linked vs ts mid.1) at hc
    simpa only [List.nil_append] using hc
  have ha' : AtCore c g' ρ s p.2.f := by rw [prep.1]; exact ha
  have world' : g'.S.ty k x = handTy c x := by obtain ⟨U,rfl,_⟩ := gr; exact world
  have initialReady := shapeReady vs (makes_length actual)
  have ready' : MakeReady g' how (g'.S.ty k x) (makeTypes M.S (M.S.ty k x) how ps) vs := by
    have sameWorld : g'.S = g.S := by obtain ⟨_,rfl,_⟩ := gr; rfl
    rw [sameWorld,← eqTypes]
    exact makeReady_grown gr initialReady
  have build := make_ready (all := mid.2.f.marks.map (·.var)) ready' lt lg hc' 
  refine Safe.bind build fun v builtOk ⟨fit,said,full⟩ => ?_
  rw [← prep.2] at said full
  have scalar : ScalarReady (g'.S.ty k x) v := by
    have sameWorld : g'.S = g.S := by obtain ⟨_,rfl,_⟩ := gr; rfl
    rw [sameWorld]
    exact scalar_ready_from_def_source live.settled scalarSource initialReady actual builtOk
  refine Safe.bind (assign_checked_grow_core ha' hl fit scalar world' (world' ▸ said) full
    (List.mem_of_getElem? he) (by simp [writesSlot,hw]) check (assign g' vs v s gr actual builtOk ha' hl) okGets) fun (s',ρ') hs ⟨g'',gr',value,ha'',hl'⟩ => ?_
  have tail := defTail_core (how := how) (ps := ps) (known := w.f.nums) ha''
    (fun z hz => by rw [← def_lit_actual actual builtOk hz]; exact value)
    (numbers vs s v s' ρ' actual builtOk hs)
  exact done_core_live_dead (w := w) (i := i) (mid := (defTail c x how ps w.f.nums c (gets x p.1 c p.2).2).2) (gr.trans gr') tail hl' okClean (clean g'' s' ρ')
    (congrArg W.f (def_ordinary_after hj ordinary gone).symm) dead (guard ρ') (selected ρ') (edge ρ')
    (by intro p hp; rw [hw] at hp; cases hp)

#print axioms event_def_ordinary_checked_core

theorem event_call_checked_core {pr : Prog} {rest : Rest} {fuel k i r : Nat}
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
  have hcall := callRule vs s j vars ps hargs' ha hl hps hvs (by simpa using hgs)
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

#print axioms event_call_checked_core

theorem event_open_single_num_checked_core {P : Place → Prop} {M : Form} {pr : Prog} {rest : Rest} {n k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {g : Call} {w : W}
    {p q : Place} {lo hi : Int} {t source : Ty} {b : Bool}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .open_ p [(x,.num (.cut lo hi (.at_ q)))] false)
    (hj : ((M.cx k).f.evs.getD i default).what = .open_ p [(x,.num (.cut lo hi (.at_ q)))] false)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (world : g.S.ty k x = handTy (M.cx k) x)
    (scalar : (g.S.ty k x).int = true ∨ g.S.ty k x = .bool)
    (plain : marky (M.cx k).D ((M.cx k).f.types.getD x .void) = false)
    (hT : ThereCoreFor (M.cx k) g ρ P) (hP : P p) (type : ReadType (M.cx k) g ρ p t b)
    (okThere : Ok (M.cx k) (there p false (M.cx k) (reset w i)).2)
    (start : OpenStartReady pr g k ρ st p (there p false (M.cx k) (reset w i)).1 t b)
    (known : ∀ a s, st.find ρ (knownE st p) p = .ok (a,s) →
      OpenKnownRead g ρ s p a q (there q true (M.cx k) (there p false (M.cx k) (reset w i)).2).1 source)
    (numTy : source.int = true)
    (okPart : Ok (M.cx k) (openSinglePart (M.cx k) (reset w i) p (.num (.cut lo hi (.at_ q)))).2)
    (assign : ∀ a s v s', st.find ρ (knownE st p) p = .ok (a,s) →
      (Part.num (.cut lo hi (.at_ q))).make s ρ (some (p,a)) = .ok (v,s') →
      AtCore (M.cx k) g ρ s' (openSinglePart (M.cx k) (reset w i) p (.num (.cut lo hi (.at_ q)))).2.f → Live M.S g k ρ s' (M.dead k i) →
      AssignAfterContracts (M.cx k) g k ρ s' (openSinglePart (M.cx k) (reset w i) p (.num (.cut lo hi (.at_ q)))).2
        x v {})
    (check : assignSiteCheck (M.cx k).f fn e (M.dead k i)
      (openSinglePart (M.cx k) (reset w i) p (.num (.cut lo hi (.at_ q)))).2.f = true ∧
      arenaNamesCheck (openSinglePart (M.cx k) (reset w i) p (.num (.cut lo hi (.at_ q)))).2.f = true)
    (okGets : Ok (M.cx k) (openSingleStored (M.cx k) (reset w i) p x (.num (.cut lo hi (.at_ q)))))
    (okClean : Ok (M.cx k) (cleanJ e.gone (M.cx k) (openSingleStored (M.cx k) (reset w i) p x (.num (.cut lo hi (.at_ q))))).2)
    (clean : ∀ g' s ρ', CoreCleanRule M.S (M.cx k) k rest g' ρ' s
      (openSingleStored (M.cx k) (reset w i) p x (.num (.cut lo hi (.at_ q)))) e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : ∀ ρ', CoreGuardRule (M.cx k) ρ' e (judgeAfter (M.cx k) i w).f)
    (selected : ∀ ρ', CoreSelectedRule (M.cx k) i w ρ' e)
    (edge : ∀ ρ', CoreEdgeRule M rest k i w g ρ') :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [open_single_num_machine hf he hw]
  refine Safe.bind (open_start_core_live (w := reset w i) h live hT hP type okThere start)
    fun (a,s) hp ⟨ha,hl,_,right⟩ => ?_
  change Safe (do St.right pr ρ k p a; let (v,s') ← (Part.num (.cut lo hi (.at_ q))).make s ρ (some (p,a)); let (s'',r) ← Base.set s' ρ x v; doneE rest k e s'' r) _
  rw [right]
  change Safe (((Part.num (.cut lo hi (.at_ q))).make s ρ (some (p,a))).bind fun (v,s') =>
    (Base.set s' ρ x v).bind fun (s'',r) => doneE rest k e s'' r) _
  have ht : (handTy (M.cx k) x).int = true ∨ handTy (M.cx k) x = .bool := world ▸ scalar
  have hpart := open_named_num_core (lo := lo) (hi := hi) ha hl (known a s hp) numTy
    (Or.imp_right Or.inl ht) okPart
  refine Safe.bind hpart fun (v,s') hmk ⟨ha',hl',said,fit,⟨z,hz⟩⟩ => ?_
  have stored : openSingleStored (M.cx k) (reset w i) p x (.num (.cut lo hi (.at_ q))) =
      (gets x {} (M.cx k) (openSinglePart (M.cx k) (reset w i) p (.num (.cut lo hi (.at_ q)))).2).2 := by
    unfold openSingleStored openSinglePart
    dsimp only
    rw [open_num_got]
  have ready : ScalarReady (g.S.ty k x) v := hz.symm ▸ scalar_ready_int _
  have hs := assign_checked_grow_core ha' hl' (world.symm ▸ fit) ready world said rfl
    (List.mem_of_getElem? he) (by simp [writesSlot,hw]) check (assign a s v s' hp hmk ha' hl') (stored ▸ okGets)
  refine Safe.bind hs fun (s'',ρ') _ ⟨g',hg,_,hat,hlt⟩ => ?_
  have after := open_single_judge (w := w) (e := e) hj gone plain rfl
  exact done_core_live_dead (w := w) (i := i) (mid := openSingleStored (M.cx k) (reset w i) p x (.num (.cut lo hi (.at_ q))))
    hg (congrArg W.f stored.symm ▸ hat) hlt okClean (clean g' s'' ρ')
    (congrArg W.f after.symm) dead (guard ρ') (selected ρ') (edge ρ')
    (by intro r hr; rw [hw] at hr; cases hr)

#print axioms event_open_single_num_checked_core
end Ku.Event.Revised
