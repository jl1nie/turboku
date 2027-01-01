import Ku.EventPastDef
import Ku.EventDeep
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2500000

/-- The actual bounded search of function codes during closure capture
updates the function table summary, not the running Fact. -/
theorem tri_lies_fact {c : Cx} {f : Fact} {l : Loc} :
    Tri c (fun w => w.f = f) (lies l) fun _ w => w.f = f := by
  cases l <;> unfold lies
  · exact by_vf fun _ => tri_pure fun _ h => h.2
  · exact by_read (tri_pure fun _ h => h)
  · exact by_get fun _ => tri_pure fun _ h => h.2
  · exact by_read (tri_pure fun _ h => h)
  all_goals exact tri_pure fun _ h => h

theorem tri_behindAt_fact {c : Cx} {f : Fact} {l : Loc} :
    Tri c (fun w => w.f = f) (behindAt l) fun _ w => w.f = f := by
  cases l <;> unfold behindAt <;> try exact tri_pure fun _ h => h
  unfold behind
  exact by_read (tri_pure fun _ h => h)

theorem tri_funsAt_fact {c : Cx} {f : Fact} {l : List Loan} :
    Tri c (fun w => w.f = f) (funsAt l) fun _ w => w.f = f := by
  unfold funsAt
  refine by_seq (show Tri c (fun w => w.f = f) places (fun _ w => w.f = f) from ⟨fun _ h => h,fun _ h _ => h⟩) fun n => ?_
  refine by_seq (Ku.Event.tri_onward_f (fun a => by_seq tri_lies_fact fun vs => tri_pure fun _ h => h) n _) fun r => ?_
  refine by_seq ((tri_mapM (Z := fun _ _ => True) (P := fun w => w.f = f) (l := r)
    (fun a _ => by_seq tri_behindAt_fact fun own => by_seq tri_lies_fact fun vs => tri_pure fun _ h => ⟨h,trivial⟩)).post fun _ _ h => h.1) fun _ => ?_
  exact tri_pure fun _ h => h

theorem tri_getsFuns_fact {c : Cx} {f : Fact} {j x : Nat} {v : VF} :
    Tri c (fun w => w.f = f) (getsFuns j x v) fun _ w => w.f = f := by
  unfold getsFuns
  have tail : Tri c (fun w => w.f = f)
      (do let l ← funsAt v.loans; if !l.isEmpty then modify fun w => { w with gets := w.gets ++ [(j,FUNS x,l)] })
      fun _ w => w.f = f := by
    refine by_seq tri_funsAt_fact fun l => ?_
    split
    · exact tri_modify (fun _ h => h) fun _ h => h
    · exact tri_pure fun _ h => h
  split
  · exact by_seq (tri_modify (fun _ h => h) fun _ h => h) fun _ => tail
  · exact tail

def closureCaptureJ (j x : Nat) : J Unit := do
  usable x; touch (.var x); getsFuns j x (← vf x)

theorem tri_closure_capture {c : Cx} {f : Fact} {j x : Nat} :
    Tri c (fun w => w.f = f) (closureCaptureJ j x) fun _ w => w.f = f ∧ (f.vs.getD x {}).has = .full := by
  unfold closureCaptureJ
  refine tri_bind (Q := fun _ w => w.f = f ∧ (f.vs.getD x {}).has = .full)
    ((tri_usable (c := c) (x := x) (P := fun w => w.f = f)).post fun _ w h => ⟨h.1,h.1 ▸ h.2⟩) fun _ => ?_
  let P := fun f' : Fact => f' = f ∧ (f.vs.getD x {}).has = .full
  refine by_seq (tri_touch' (l := .var x) P) fun _ => by_vf fun v => ?_
  exact (tri_pull' (P := fun w => w.f = f) (p := (f.vs.getD x {}).has = .full)
    (tri_getsFuns_fact (c := c) (j := j) (x := x) (v := v) (f := f)).no
    (fun full => tri_getsFuns_fact.post fun _ _ h => ⟨h,full⟩)).pre fun _ h => h.2

-- The fact component of the captured code is the one actually passed to gets.
def closureVF (c : Cx) (j : Nat) (xs : List Nat) : VF :=
  { has := .full, loans := xs.map fun v => loan (.var v) ((c.t.sums.getD j {}).writes.any (·.1 == .var v)), codes := [j] }

def closurePrepare (j : Nat) (xs : List Nat) : J Judge.Got := do
  let c ← read
  xs.forM (closureCaptureJ j)
  return { v := closureVF c j xs, young := ← ages (xs.map .var) }

theorem tri_closure_prepare {c : Cx} {f : Fact} {j : Nat} {xs : List Nat} :
    Tri c (fun w => w.f = f) (closurePrepare j xs) fun G w =>
      w.f = f ∧ G.v = closureVF c j xs ∧ ∀ x ∈ xs, (f.vs.getD x {}).has = .full := by
  unfold closurePrepare
  refine by_read ?_
  refine tri_bind (tri_forM (l := xs) (fun x _ => tri_closure_capture (c := c) (f := f) (j := j) (x := x))) fun _ => ?_
  unfold ages
  refine by_seq (by_read (by_get fun _ => tri_pure fun _ h => h.2)) fun _ => ?_
  exact tri_pure fun _ h => ⟨h.1,rfl,h.2⟩

def closureVal (ρ : Env) (j : Nat) (xs : List Nat) : Val :=
  .code j (xs.filterMap fun x => (ρ.lookup x).map (x, ·))

theorem closure_capture_mem {ρ : Env} {xs : List Nat} {x o : Nat}
    (h : (x,o) ∈ xs.filterMap (fun x => (ρ.lookup x).map (x, ·))) : x ∈ xs ∧ ρ.lookup x = some o := by
  obtain ⟨z,hz,he⟩ := List.mem_filterMap.mp h
  cases e : ρ.lookup z with
  | none => simp [e] at he
  | some v => simp [e] at he; obtain ⟨rfl,rfl⟩ := he; exact ⟨hz,e⟩

theorem closure_val_core {S : World} {c : Cx} {g : Call} {k j : Nat} {ρ : Env} {st : St}
    {d : List Nat} {xs : List Nat} {p : List Ty} {r : Ty}
    (live : Live S g k ρ st d) (params : S.params j = p) (ret : S.ret j = r)
    (types : ∀ x ∈ xs, S.ty k x = S.ty j x) :
    Fits g.S false g.T (closureVal ρ j xs) (.clo p r) ∧
      Said g ρ st (closureVal ρ j xs) (.clo p r) (closureVF c j xs) := by
  refine ⟨.code (.inr rfl) (live.world ▸ params) (live.world ▸ ret) ?_ ?_, ?_⟩
  · intro x o hm
    obtain ⟨hx,ho⟩ := closure_capture_mem hm
    obtain ⟨bd,ty,txt⟩ := live.fine.env x o ho
    exact ⟨bd,ty.trans (by rw [live.world]; exact types x hx),txt⟩
  · intro p r he; cases he
  · refine ⟨⟨by simp [closureVF],by simp [closureVal],by simp [closureVal,refs],?_,by simp [closureVal,refs]⟩,by simp [closureVal,refs]⟩
    intro q hq
    simp [closureVal,codesOf] at hq
    subst q
    refine ⟨by simp [closureVF],fun _ x hx => ?_⟩
    obtain ⟨hm,ho⟩ := closure_capture_mem hx
    exact ⟨loan (.var x.1) ((c.t.sums.getD j {}).writes.any (·.1 == .var x.1)),List.mem_map.mpr ⟨x.1,hm,rfl⟩,ho⟩

#print axioms tri_getsFuns_fact
#print axioms tri_closure_capture
#print axioms tri_closure_prepare
#print axioms closure_val_core
end Ku.Event.Revised
