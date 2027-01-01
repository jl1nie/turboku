import Ku.EventBareMake
import Ku.EventAssignSites
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 3000000

def bareTypes (S : World) (k : Nat) : List Part → List Ty
  | [.take p _] => match Shape.place S k p with | some (u,false,_) => [u] | _ => []
  | _ => []

theorem event_def_bare_root_core {M : Form} {pr : Prog} {rest : Rest} {fuel k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {g : Call} {w : W} {how : Make} {ps : List Part} {tag : Nat} {r : Root} {mv : Bool} {u : Ty}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .def_ x how ps) (hj : ((M.cx k).f.evs.getD i default).what = .def_ x how ps)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (bare : how = .bare tag) (parts : ps = [.take ⟨r,[]⟩ mv])
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (world : g.S.ty k x = handTy (M.cx k) x)
    (metaReady : metadataRaw (M.cx k) x ps
      (defPartsJ ((M.cx k).f.evs.getD i default).extra (defPtr (M.cx k) x) ps (M.cx k) (reset w i)).2 = false)
    (shape : barePartShape M.S k (M.S.ty k x) tag ps = true)
    (dest : M.S.ty k x = .ref u)
    (activeCheck : bareRootActiveCheck w.f r tag = true) (cacheShape : RootCacheShape st)
    (rules : DeadCorePartsRules M.S (M.cx k) k ((M.cx k).f.evs.getD i default).extra
      (defPtr (M.cx k) x) ρ (M.dead k i) ps (bareTypes M.S k ps) (reset w i) [])
    (okParts : PartsOk (M.cx k) ((M.cx k).f.evs.getD i default).extra (defPtr (M.cx k) x) ps (reset w i))
    (prepare : let p := defPrepare (M.cx k) x ((M.cx k).f.evs.getD i default).extra ps (M.cx k) (reset w i)
      Ok (M.cx k) p.2)
    (assign : ∀ g' v s, Grown g g' →
      let p := defPrepare (M.cx k) x ((M.cx k).f.evs.getD i default).extra ps (M.cx k) (reset w i)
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
  subst how
  subst ps
  obtain ⟨enumId,params,m,source,active,sharesEq,viewsEq⟩ := bare_shape_type shape
  have typeList : bareTypes M.S k [.take ⟨r,[]⟩ mv] = [.enum enumId params] := by simp [bareTypes,source]
  rw [typeList] at rules
  let ts := [Ty.enum enumId params]
  let ps := [Part.take ⟨r,[]⟩ mv]
  let how := Make.bare tag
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
  have len : vs.length = 1 := by simpa [ps] using makes_length actual
  obtain ⟨value,hvs⟩ : ∃ v, vs = [v] := by
    cases vs with
    | nil => simp at len
    | cons v l =>
      cases l with
      | nil => exact ⟨v,rfl⟩
      | cons => simp at len
  subst vs
  have tmade : (Part.take ⟨r,[]⟩ mv).make st ρ none = .ok (value,s) := by
    simp only [ps,makes,bind] at actual
    obtain ⟨⟨v,s0⟩,hm,hrest⟩ := Got.bind_ok actual
    simp [Got.bind,pure,Got.ok.injEq] at hrest
    obtain ⟨rfl,rfl⟩ := hrest
    exact hm
  obtain ⟨l,rfl⟩ := bare_root_checked h cacheShape activeCheck tmade
  have glen : mid.1.length = 1 := by change 1 = mid.1.length at lg; exact lg.symm
  obtain ⟨G,hG⟩ : ∃ G, mid.1 = [G] := by
    cases eq : mid.1 with
    | nil => simp [eq] at glen
    | cons G gs =>
      cases gs with
      | nil => exact ⟨G,rfl⟩
      | cons => simp [eq] at glen
  rw [hG] at hc'
  have worldFix : g'.S = M.S := hl.world
  have fitSrc : Fits g'.S false g'.T (.alt tag l) (.enum enumId params) :=
    (hc' _ _ G.v (by simp [linked,ts])).1
  have active' : (g'.S.D.variants enumId params)[tag]? = some [g'.S.ty k x] := by
    rw [worldFix]; exact active
  obtain ⟨field,hl',fit⟩ := bare_active_value active' fitSrc
  subst l
  have shares' : shares g'.S.D (.enum enumId params) = shares g'.S.D (g'.S.ty k x) := by
    rw [worldFix]; exact sharesEq
  have views' : views g'.S.D (.enum enumId params) = views g'.S.D (g'.S.ty k x) := by
    rw [worldFix]; exact viewsEq
  have build := bare_active_said (all := mid.2.f.marks.map (·.var)) active' shares' views' hc'
  refine Safe.bind build fun v builtOk ⟨fit,said,full⟩ => ?_
  have prepG : p.1 = mergedGot [G] (mid.2.f.marks.map (·.var)) := by rw [prep.2,hG]
  rw [← prepG] at said full
  have scalar : ScalarReady (g'.S.ty k x) v := by rw [worldFix,dest]; simp [ScalarReady,Ty.int]
  refine Safe.bind (assign_checked_grow_core ha' hl fit scalar world' (world' ▸ said) full
    (List.mem_of_getElem? he) (by simp [writesSlot,hw]) check (assign g' v s gr) okGets) fun (s',ρ') hs ⟨g'',gr',value,ha'',hl'⟩ => ?_
  have tail := defTail_core (how := how) (ps := ps) (known := w.f.nums) ha''
    (fun z hz => by rw [← def_lit_actual actual builtOk hz]; exact value)
    (numbers [.alt tag [field]] s v s' ρ' actual builtOk hs)
  exact done_core_live_dead (w := w) (i := i) (mid := (defTail c x how ps w.f.nums c (gets x p.1 c p.2).2).2) (gr.trans gr') tail hl' okClean (clean g'' s' ρ')
    (congrArg W.f (def_ordinary_after hj (by trivial) gone).symm) dead (guard ρ') (selected ρ') (edge ρ')
    (by intro p hp; rw [hw] at hp; cases hp)


#print axioms event_def_bare_root_core
end Ku.Event.Revised
