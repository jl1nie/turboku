import Ku.EventPastSetMarks
import Ku.EventPastDef
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 3000000

def markArenas (c : Cx) (t : Nat) (gs : List Judge.Got) (ms : List MF) : List (Loc × Nat) :=
  match gs with
  | a :: _ => if onlyArena c.D t then [(Loc.glob 0,t)] else if a.marks.isEmpty then a.v.loans.map fun l => (l.loc,t)
      else match (ms.filter fun m => a.marks.contains m.var).map (·.arenas) with | [] => [] | x :: l => l.foldl oneOf x
  | [] => []

def markDefGot (gs : List Judge.Got) (w : W) : Judge.Got :=
  { mergedGot gs (w.f.marks.map (·.var)) with v := {has := .full} }

def markDefList (c : Cx) (x t : Nat) (gs : List Judge.Got) (before after : W) : List MF :=
  ⟨x,markArenas c t gs before.f.marks,[],[],[]⟩ :: after.f.marks.filter (·.var != x)

def markDefMid (c : Cx) (x t : Nat) (extra : Bool) (ps : List Part) (w : W) : W :=
  let mid := defPartsJ extra (defPtr c x) ps c w
  let after := (gets x (markDefGot mid.1 mid.2) c mid.2).2
  {after with f := {after.f with marks := markDefList c x t mid.1 mid.2 after}}

def markDefRun (x t : Nat) (extra : Bool) (ps : List Part) (gone : List (Nat × Bool)) : J Unit := do
  let c ← read
  let gs ← defPartsJ extra (defPtr c x) ps
  let all ← allMarks
  let G := mergedGot gs all
  let ms := (← get).f.marks
  gets x {G with v := {has := .full}}
  upd fun f => {f with marks := ⟨x,markArenas c t gs ms,[],[],[]⟩ :: f.marks.filter (·.var != x)}
  cleanJ gone

theorem mark_def_does {node : Ku.Mean.Node} {x j t : Nat} {ps : List Part} {gone : List (Nat × Bool)}
    (hj : node.what = .def_ x (.mark j t) ps) :
    Judge.does node (some gone) = markDefRun x t node.extra ps gone := by
  unfold Judge.does markDefRun defPartsJ defPartJ defPtr mergedGot markArenas cleanJ
  rw [hj]
  funext c w
  rfl

theorem mark_def_after {c : Cx} {i x j t : Nat} {ps : List Part} {w : W} {e : Ev}
    (hj : (c.f.evs.getD i default).what = .def_ x (.mark j t) ps)
    (gone : c.f.gone.map (·.getD i []) = some e.gone) :
    judgeAfter c i w = (cleanJ e.gone c (markDefMid c x t (c.f.evs.getD i default).extra ps (reset w i))).2 := by
  unfold judgeAfter
  rw [gone,mark_def_does hj]
  rfl

/-- The actual mark constructor returns a mark value for every list
of carried arguments, without following or writing through a reference. -/
theorem mark_build_core {g : Call} {ρ : Env} {st : St} {j t i : Nat} {args : List Ty} {vs : List Val}
    (ty : (Mean.isMark g.S.D (.struct i args)).isSome = true) :
    Safe (built st ρ (.mark j t) vs) fun v => Fits g.S false g.T v (.struct i args) ∧
      Said g ρ st v (.struct i args) {has := .full} ∧ ScalarReady (.struct i args) v := by
  have mark : ∀ a since, Fits g.S false g.T (.mark j a since) (.struct i args) ∧
      Said g ρ st (.mark j a since) (.struct i args) {has := .full} ∧ ScalarReady (.struct i args) (.mark j a since) := by
    intro a since
    refine ⟨.mark ty,⟨⟨by simp,by simp,by simp [refs],by simp [codesOf],by simp [refs]⟩,by simp [refs]⟩,?_⟩
    intro _ h; cases h
  cases vs with
  | nil => exact mark _ _
  | cons v vs => cases v <;> exact mark _ _

/-- The real .mark branch uses the *post* mark-table metadata when
joining gets with the physical set. H remains responsible for MarksOk
at that final state, not for an untrue transient mark invariant. -/
theorem event_def_mark_core {M : Form} {pr : Prog} {rest : Rest} {fuel k i x j t si : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {g : Call} {w : W} {ps : List Part} {ts args : List Ty}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .def_ x (.mark j t) ps) (hj : ((M.cx k).f.evs.getD i default).what = .def_ x (.mark j t) ps)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (world : g.S.ty k x = handTy (M.cx k) x) (dest : g.S.ty k x = .struct si args)
    (markTy : (Mean.isMark g.S.D (.struct si args)).isSome = true)
    (rules : DeadCorePartsRules M.S (M.cx k) k ((M.cx k).f.evs.getD i default).extra
      (defPtr (M.cx k) x) ρ (M.dead k i) ps ts (reset w i) [])
    (okParts : PartsOk (M.cx k) ((M.cx k).f.evs.getD i default).extra (defPtr (M.cx k) x) ps (reset w i))
    (assign : ∀ g' vs s v, Grown g g' → makes st ρ ps = .ok (vs,s) → built s ρ (.mark j t) vs = .ok v →
      let mid := defPartsJ ((M.cx k).f.evs.getD i default).extra (defPtr (M.cx k) x) ps (M.cx k) (reset w i)
      let G := markDefGot mid.1 mid.2
      let after := (gets x G (M.cx k) mid.2).2
      AtCore (M.cx k) g' ρ s mid.2.f → Live M.S g' k ρ s (M.dead k i) →
      AssignMarksRule (M.cx k) g' k ρ s mid.2 x v G (M.dead k i) (markDefList (M.cx k) x t mid.1 mid.2 after))
    (okGets : let mid := defPartsJ ((M.cx k).f.evs.getD i default).extra (defPtr (M.cx k) x) ps (M.cx k) (reset w i)
      Ok (M.cx k) (gets x (markDefGot mid.1 mid.2) (M.cx k) mid.2).2)
    (okClean : Ok (M.cx k) (cleanJ e.gone (M.cx k) (markDefMid (M.cx k) x t ((M.cx k).f.evs.getD i default).extra ps (reset w i))).2)
    (clean : ∀ g' s ρ', CoreCleanRule M.S (M.cx k) k rest g' ρ' s
      (markDefMid (M.cx k) x t ((M.cx k).f.evs.getD i default).extra ps (reset w i)) e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : ∀ ρ', CoreGuardRule (M.cx k) ρ' e (judgeAfter (M.cx k) i w).f)
    (selected : ∀ ρ', CoreSelectedRule (M.cx k) i w ρ' e)
    (edge : ∀ ρ', CoreEdgeRule M rest k i w g ρ') :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  let c := M.cx k
  let mid := defPartsJ ((M.cx k).f.evs.getD i default).extra (defPtr c x) ps c (reset w i)
  rw [step_ev hf he]
  simp only [evE,hw]
  refine Safe.bind (def_parts_core rules (l := []) rfl h live (by simp [Carried]) okParts) fun (vs,s) actual ⟨g',gr,ha,hl,_,_,_⟩ => ?_
  have same : g'.S = g.S := by obtain ⟨U,rfl,_⟩ := gr; rfl
  have world' : g'.S.ty k x = handTy c x := by rw [same]; exact world
  have dest' : g'.S.ty k x = .struct si args := by rw [same]; exact dest
  have typ' : (Mean.isMark g'.S.D (.struct si args)).isSome = true := by rw [same]; exact markTy
  refine Safe.bind (mark_build_core typ') fun v builtOk ⟨fit,said,ready⟩ => ?_
  have said' : Said g' ρ s v (handTy c x) (markDefGot mid.1 mid.2).v := by rw [← world',dest']; exact said
  refine Safe.bind (assign_marks_core ha hl (dest'.symm ▸ fit) (dest'.symm ▸ ready) world' said' rfl (assign g' vs s v gr actual builtOk ha hl) okGets)
    fun (s',ρ') _ ⟨g'',gr',_,ha',hl'⟩ => ?_
  exact done_core_live_dead (w := w) (i := i) (gr.trans gr') ha' hl' okClean (clean g'' s' ρ')
    (congrArg W.f (mark_def_after hj gone).symm) dead (guard ρ') (selected ρ') (edge ρ')
    (by intro q hq; rw [hw] at hq; cases hq)

#print axioms mark_def_does
#print axioms mark_def_after
#print axioms mark_build_core
#print axioms event_def_mark_core
end Ku.Event.Revised
