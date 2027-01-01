import Ku.EventNicheOpen
import Ku.EventAssignSites
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 3000000

theorem niche_ready_scalar {t : Ty} {v : Val} (kind : nicheDestination t = true) : ScalarReady t v := by
  cases t <;> simp [nicheDestination,ScalarReady,Ty.int] at *

theorem event_open_single_copy_checked_core {P : Place → Prop} {M : Form} {pr : Prog} {rest : Rest} {n k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {g : Call} {w : W}
    {p q : Place} {t source : Ty} {b : Bool}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .open_ p [(x,.take q false)] false)
    (hj : ((M.cx k).f.evs.getD i default).what = .open_ p [(x,.take q false)] false)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (world : g.S.ty k x = handTy (M.cx k) x)
    (dest : source = handTy (M.cx k) x)
    (kind : nicheDestination source = true)
    (plain : marky (M.cx k).D ((M.cx k).f.types.getD x .void) = false)
    (hT : ThereCoreFor (M.cx k) g ρ P) (hP : P p) (type : ReadType (M.cx k) g ρ p t b)
    (okThere : Ok (M.cx k) (there p false (M.cx k) (reset w i)).2)
    (start : OpenStartReady pr g k ρ st p (there p false (M.cx k) (reset w i)).1 t b)
    (known : ∀ a s, st.find ρ (knownE st p) p = .ok (a,s) →
      OpenKnownRead g ρ s p a q (there q true (M.cx k) (there p false (M.cx k) (reset w i)).2).1 source)
    (nonwhole : ∀ y, q ≠ ⟨.var y,[]⟩)
    (noOwn : (M.cx k).D.own source = false)
    (metaReady : (views (M.cx k).D source || shares (M.cx k).D source || fns (M.cx k).D source) = true)
    (readyMeta : ∀ a s, st.find ρ (knownE st p) p = .ok (a,s) →
      OpenCopyMetaReady (M.cx k) g ρ s p q a (there p false (M.cx k) (reset w i)).2)
    (okNamed : Ok (M.cx k) (there q true (M.cx k) (there p false (M.cx k) (reset w i)).2).2)
    (okPart : Ok (M.cx k) (openSinglePart (M.cx k) (reset w i) p (.take q false)).2)
    (assign : ∀ a s v s', st.find ρ (knownE st p) p = .ok (a,s) →
      (Part.take q false).make s ρ (some (p,a)) = .ok (v,s') →
      AtCore (M.cx k) g ρ s' (openSinglePart (M.cx k) (reset w i) p (.take q false)).2.f → Live M.S g k ρ s' (M.dead k i) →
      AssignAfterContracts (M.cx k) g k ρ s' (openSinglePart (M.cx k) (reset w i) p (.take q false)).2
        x v { (openSinglePart (M.cx k) (reset w i) p (.take q false)).1 with marks := [] })
    (check : assignSiteCheck (M.cx k).f fn e (M.dead k i)
      (openSinglePart (M.cx k) (reset w i) p (.take q false)).2.f = true ∧
      arenaNamesCheck (openSinglePart (M.cx k) (reset w i) p (.take q false)).2.f = true)
    (okGets : Ok (M.cx k) (openSingleStored (M.cx k) (reset w i) p x (.take q false)))
    (okClean : Ok (M.cx k) (cleanJ e.gone (M.cx k) (openSingleStored (M.cx k) (reset w i) p x (.take q false))).2)
    (clean : ∀ g' s ρ', CoreCleanRule M.S (M.cx k) k rest g' ρ' s
      (openSingleStored (M.cx k) (reset w i) p x (.take q false)) e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : ∀ ρ', CoreGuardRule (M.cx k) ρ' e (judgeAfter (M.cx k) i w).f)
    (selected : ∀ ρ', CoreSelectedRule (M.cx k) i w ρ' e)
    (edge : ∀ ρ', CoreEdgeRule M rest k i w g ρ') :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [open_single_copy_machine hf he hw]
  refine Safe.bind (open_start_core_live (w := reset w i) h live hT hP type okThere start)
    fun (a,s) hp ⟨ha,hl,_,right⟩ => ?_
  change Safe (do St.right pr ρ k p a; let (v,s') ← (Part.take q false).make s ρ (some (p,a)); let (s'',r) ← Base.set s' ρ x v; doneE rest k e s'' r) _
  rw [right]
  change Safe (((Part.take q false).make s ρ (some (p,a))).bind fun (v,s') =>
    (Base.set s' ρ x v).bind fun (s'',r) => doneE rest k e s'' r) _
  have hpart := open_named_copy_core ha hl (known a s hp) nonwhole noOwn metaReady
    (readyMeta a s hp) okNamed okPart
  refine Safe.bind hpart fun (v,s') hmk ⟨ha',hl',said,fit,full⟩ => ?_
  let G : Judge.Got := { (openSinglePart (M.cx k) (reset w i) p (.take q false)).1 with marks := [] }
  have ready : ScalarReady (g.S.ty k x) v := by
    rw [world, ← dest]
    exact niche_ready_scalar kind
  have hs := assign_checked_grow_core (G := G) ha' hl'
    (by rw [world, ← dest]; exact fit) ready world
    (by rw [← dest]; exact said) full
    (List.mem_of_getElem? he) (by simp [writesSlot,hw]) check (assign a s v s' hp hmk ha' hl') okGets
  refine Safe.bind hs fun (s'',ρ') _ ⟨g',hg,_,hat,hlt⟩ => ?_
  have after := open_single_judge (w := w) (e := e) hj gone plain rfl
  exact done_core_live_dead (w := w) (i := i) (mid := openSingleStored (M.cx k) (reset w i) p x (.take q false))
    hg hat hlt okClean (clean g' s'' ρ')
    (congrArg W.f after.symm) dead (guard ρ') (selected ρ') (edge ρ')
    (by intro r hr; rw [hw] at hr; cases hr)


#print axioms niche_ready_scalar
#print axioms event_open_single_copy_checked_core
end Ku.Event.Revised
