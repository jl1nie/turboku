import Ku.EventPastDefClosure
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 3000000

def closureMid (c : Cx) (x j : Nat) (xs : List Nat) (w : W) : W :=
  let v := closurePrepare j xs c w
  (gets x v.1 c v.2).2

theorem closure_does {node : Ku.Mean.Node} {x j : Nat} {xs : List Nat} {gone : List (Nat × Bool)}
    (hj : node.what = .def_ x (.clo j xs) []) :
    Judge.does node (some gone) = (do let G ← closurePrepare j xs; gets x G; cleanJ gone) := by
  unfold closurePrepare
  rw [← forIn_unit_event]
  unfold Judge.does closureCaptureJ closureVF cleanJ
  rw [hj]
  funext c w
  rfl

theorem closure_after {c : Cx} {i x j : Nat} {xs : List Nat} {w : W} {e : Ev}
    (hj : (c.f.evs.getD i default).what = .def_ x (.clo j xs) [])
    (gone : c.f.gone.map (·.getD i []) = some e.gone) :
    judgeAfter c i w = (cleanJ e.gone c (closureMid c x j xs (reset w i))).2 := by
  unfold judgeAfter
  rw [gone,closure_does hj]
  rfl

/-- A closure does not evaluate any parts in the compiler's Mean row.
The actual captured variable list is checked by Judge.usable and the
same closure value is installed by Base.set. G must establish the
function-code and calling contracts separately. -/
theorem event_def_closure_core {M : Form} {pr : Prog} {rest : Rest} {fuel k i x j : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {g : Call} {w : W} {xs : List Nat} {p : List Ty} {r : Ty}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .def_ x (.clo j xs) [])
    (hj : ((M.cx k).f.evs.getD i default).what = .def_ x (.clo j xs) [])
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (world : g.S.ty k x = handTy (M.cx k) x) (dest : g.S.ty k x = .clo p r)
    (params : M.S.params j = p) (ret : M.S.ret j = r)
    (types : ∀ y ∈ xs, M.S.ty k y = M.S.ty j y)
    (okPrep : Ok (M.cx k) (closurePrepare j xs (M.cx k) (reset w i)).2)
    (assign : let z := closurePrepare j xs (M.cx k) (reset w i)
      AssignDeadRule (M.cx k) g k ρ st z.2 x (closureVal ρ j xs) z.1 (M.dead k i))
    (okGets : Ok (M.cx k) (closureMid (M.cx k) x j xs (reset w i)))
    (okClean : Ok (M.cx k) (cleanJ e.gone (M.cx k) (closureMid (M.cx k) x j xs (reset w i))).2)
    (clean : ∀ g' s ρ', CoreCleanRule M.S (M.cx k) k rest g' ρ' s
      (closureMid (M.cx k) x j xs (reset w i)) e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : ∀ ρ', CoreGuardRule (M.cx k) ρ' e (judgeAfter (M.cx k) i w).f)
    (selected : ∀ ρ', CoreSelectedRule (M.cx k) i w ρ' e)
    (edge : ∀ ρ', CoreEdgeRule M rest k i w g ρ') :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  let c := M.cx k
  let prep := closurePrepare j xs c (reset w i)
  obtain ⟨fact,hmeta,full⟩ := (tri_closure_prepare (c := c) (f := w.f) (j := j) (xs := xs)).spec (reset w i) rfl okPrep
  have hp : AtCore c g ρ st prep.2.f := fact.symm ▸ h
  have ⟨fit,said⟩ := closure_val_core (c := c) live params ret types
  have hg : prep.1.v.has = .full := by rw [hmeta]; rfl
  have fit' : Fits g.S false g.T (closureVal ρ j xs) (g.S.ty k x) := dest.symm ▸ fit
  have said' : Said g ρ st (closureVal ρ j xs) (handTy c x) prep.1.v := by rw [hmeta,← world,dest]; exact said
  have ready : ScalarReady (g.S.ty k x) (closureVal ρ j xs) := by intro _ h; cases h
  rw [step_ev hf he]
  simp only [evE,hw]
  change Safe ((Base.set st ρ x (closureVal ρ j xs)).bind fun (s,r) => doneE rest k e s r) _
  refine Safe.bind (assign_core hp live fit' ready world said' hg assign okGets) fun (s,ρ') _ ⟨g',gr,_,ha,hl⟩ => ?_
  exact done_core_live_dead (w := w) (i := i) gr ha hl okClean (clean g' s ρ')
    (congrArg W.f (closure_after hj gone).symm) dead (guard ρ') (selected ρ') (edge ρ')
    (by intro q hq; rw [hw] at hq; cases hq)

#print axioms closure_does
#print axioms closure_after
#print axioms event_def_closure_core
end Ku.Event.Revised
