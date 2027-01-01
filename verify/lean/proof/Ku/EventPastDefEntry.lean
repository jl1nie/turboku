import Ku.EventPastDefExact
import Ku.EventMineApart
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1500000

/-- Ordinary def derives Apart for the actual mine destination from Live
and the two caller-entry obligations, rather than a per-write Apart. -/
theorem event_def_ordinary_entry_core {M : Form} {pr : Prog} {rest : Rest} {fuel k i x : Nat}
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
      AssignEntrySetup (M.cx k) g' k ρ s p.2 x v p.1 (M.dead k i))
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
  refine Safe.bind (assign_entry_setup_core ha' hl fit scalar world' (world' ▸ said) full (assign g' vs v s gr actual builtOk ha' hl) okGets) fun (s',ρ') hs ⟨g'',gr',value,ha'',hl'⟩ => ?_
  have tail := defTail_core (how := how) (ps := ps) (known := w.f.nums) ha''
    (fun z hz => by rw [← def_lit_actual actual builtOk hz]; exact value)
    (numbers vs s v s' ρ' actual builtOk hs)
  exact done_core_live_dead (w := w) (i := i) (mid := (defTail c x how ps w.f.nums c (gets x p.1 c p.2).2).2) (gr.trans gr') tail hl' okClean (clean g'' s' ρ')
    (congrArg W.f (def_ordinary_after hj ordinary gone).symm) dead (guard ρ') (selected ρ') (edge ρ')
    (by intro p hp; rw [hw] at hp; cases hp)


#print axioms event_def_ordinary_entry_core
end Ku.Event.Revised
