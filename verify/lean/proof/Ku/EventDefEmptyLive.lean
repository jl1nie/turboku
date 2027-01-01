import Ku.FDefMore
import Ku.FSmallMore
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 500000

def emptyVal (D : Defs) (room : Nat) (u : Ty) : Val :=
  .list (List.replicate room (if D.numbers Defs.deep u then (Mean.shape D u).junk else .none)) 0

theorem emptyVal_fits {g : Call} {room : Nat} {u : Ty} :
    Fits g.S false g.T (emptyVal g.S.D room u) (.list room u) := by
  by_cases h : g.S.D.numbers Defs.deep u = true
  · simp only [emptyVal,h,ite_true]
    exact empty_list_strict (slot := Mean.shape g.S.D u) (vs := []) ⟨fun _ => ⟨h,rfl⟩,fun e => (e rfl).elim⟩
  · have hf : g.S.D.numbers Defs.deep u = false := by cases e : g.S.D.numbers Defs.deep u <;> simp_all
    simp only [emptyVal,hf,Bool.false_eq_true,ite_false]
    have hh := empty_list_strict (slot := .num) (vs := [.int 0]) (n := room) (g := g) (u := u)
      ⟨by simp,fun _ => hf⟩
    exact hh

theorem emptyVal_said {g : Call} {ρ : Env} {st : St} {room : Nat} {u : Ty} :
    Said g ρ st (emptyVal g.S.D room u) (.list room u) {has := .full} := by
  have hrc : refs (emptyVal g.S.D room u) = [] ∧ codesOf (emptyVal g.S.D room u) = [] := by
    unfold emptyVal
    split
    · simp only [refs,codesOf]
      exact ⟨refsL_replicate_empty (shp_junk_refs_codes _).1 _,codesL_replicate_empty (shp_junk_refs_codes _).2 _⟩
    · simp [refs,codesOf,refsL_replicate_empty (v := .none) rfl,codesL_replicate_empty (v := .none) rfl]
  refine ⟨⟨by simp,?_,by simp [hrc.1],by simp [hrc.2],by simp [hrc.1]⟩,by simp [hrc.1]⟩
  intro _; unfold emptyVal; intro h; cases h

/-- For empty lists the machine and Judge have deliberately different
parts. This theorem uses the actual machineWhat conversion: numeric
element types use shaped junk and [], others use the dummy number
and .none. No equality of the ps lists is assumed. -/
theorem def_empty_machine {pr : Prog} {rest : Rest} {fuel k i x room : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {c : Cx} {u : Ty} {slot : Shp}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (ty : c.f.types.getD x .void = .list room u)
    (hw : e.what = Mean.machineWhat c.D c.f.types (.def_ x (.empty room slot) [])) :
    step pr rest fuel (.ev k i ρ) st =
      (Base.set st ρ x (emptyVal c.D room u)).bind fun (s,r) => doneE rest k e s r := by
  rw [step_ev hf he]
  simp only [Mean.machineWhat,ty] at hw
  by_cases h : c.D.numbers Defs.deep u = true
  · simp [h] at hw
    simp [evE,hw,emptyVal,h,makes,built,bind,Got.bind]
  · simp [h] at hw
    simp [evE,hw,emptyVal,h,makes,built,Part.make,NumE.eval,bind,Got.bind,pure]

theorem defPrepare_empty {c : Cx} {x : Nat} {extra : Bool} {w : W}
    (noPtr : deref (c.f.types.getD x .void) = none) (ok : Ok c (defPrepare c x extra [] c w).2) :
    (defPrepare c x extra [] c w).2.f = w.f ∧
      (defPrepare c x extra [] c w).1.v = {has := .full} := by
  have h := defPrepare_merge noPtr ok
  exact ⟨h.1,congrArg Judge.Got.v h.2⟩

theorem event_def_empty_live {M : Form} {pr : Prog} {rest : Rest} {fuel k i x room : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {g : Call} {w : W} {u : Ty} {slot : Shp}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = Mean.machineWhat (M.cx k).D (M.cx k).f.types (.def_ x (.empty room slot) []))
    (hj : ((M.cx k).f.evs.getD i default).what = .def_ x (.empty room slot) [])
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtMore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (world : g.S.ty k x = handTy (M.cx k) x) (ty : g.S.ty k x = .list room u)
    (prepare : Ok (M.cx k) (defPrepare (M.cx k) x ((M.cx k).f.evs.getD i default).extra [] (M.cx k) (reset w i)).2)
    (assign : let p := defPrepare (M.cx k) x ((M.cx k).f.evs.getD i default).extra [] (M.cx k) (reset w i)
      AssignDeadRule (M.cx k) g k ρ st p.2 x (emptyVal (M.cx k).D room u) p.1 (M.dead k i))
    (okGets : let p := defPrepare (M.cx k) x ((M.cx k).f.evs.getD i default).extra [] (M.cx k) (reset w i)
      Ok (M.cx k) (gets x p.1 (M.cx k) p.2).2)
    (more : let p := defPrepare (M.cx k) x ((M.cx k).f.evs.getD i default).extra [] (M.cx k) (reset w i)
      (gets x p.1 (M.cx k) p.2).2.f.more = none)
    (okClean : let p := defPrepare (M.cx k) x ((M.cx k).f.evs.getD i default).extra [] (M.cx k) (reset w i)
      Ok (M.cx k) (cleanJ e.gone (M.cx k) (defTail (M.cx k) x (.empty room slot) [] w.f.nums (M.cx k) (gets x p.1 (M.cx k) p.2).2).2).2)
    (clean : ∀ g' s ρ', let p := defPrepare (M.cx k) x ((M.cx k).f.evs.getD i default).extra [] (M.cx k) (reset w i)
      MoreCleanRule M.S (M.cx k) k rest g' ρ' s (defTail (M.cx k) x (.empty room slot) [] w.f.nums (M.cx k) (gets x p.1 (M.cx k) p.2).2).2 e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : ∀ ρ', GuardRule (M.cx k) ρ' e (judgeAfter (M.cx k) i w).f)
    (selected : ∀ ρ', SelectedRule (M.cx k) i w ρ' e)
    (edge : ∀ ρ', MoreEdgeRule M rest k i w g ρ') :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  let c := M.cx k
  let p := defPrepare c x (c.f.evs.getD i default).extra [] c (reset w i)
  have ht : c.f.types.getD x .void = .list room u := world.symm.trans ty
  have noPtr : deref (c.f.types.getD x .void) = none := by rw [ht]; rfl
  obtain ⟨pf,pg⟩ := defPrepare_empty noPtr prepare
  rw [def_empty_machine hf he ht hw]
  have hat : At c g ρ st p.2.f := by rw [pf]; exact h.toAt
  have fit : Fits g.S false g.T (emptyVal c.D room u) (g.S.ty k x) := by
    rw [← h.typ.D,ty]; exact emptyVal_fits
  have said : Said g ρ st (emptyVal c.D room u) (handTy c x) p.1.v := by
    rw [pg,← world,ty,← h.typ.D]; exact emptyVal_said
  have ready : ScalarReady (g.S.ty k x) (emptyVal c.D room u) := by rw [ty]; simp [ScalarReady,Ty.int]
  have full : p.1.v.has = .full := by rw [pg]
  refine Safe.bind (assign_dead hat live fit ready world said full assign okGets) fun (s,r) _ ⟨g',grow,_,ha,hl⟩ => ?_
  have after := defTail_at (x := x) (how := .empty room slot) (ps := []) (known := w.f.nums) (by intro h; cases h) ha
  have hm : (defTail c x (.empty room slot) [] w.f.nums c (gets x p.1 c p.2).2).2.f.more = none := by
    rw [defTail_nonSame (by intro h; cases h),new_tail_fact]
    split <;> exact more
  have eq := def_ordinary_after (w := w) hj (by trivial) gone
  exact done_more_live_dead grow (AtMore.no_more after hm) hl okClean (clean g' s r)
    (congrArg W.f eq).symm dead (guard r) (selected r) (edge r)
    (by intro q bad; rw [hw] at bad; have ht' : (M.cx k).f.types.getD x .void = .list room u := ht; simp only [Mean.machineWhat,ht'] at bad; split at bad <;> cases bad)

#print axioms def_empty_machine
#print axioms event_def_empty_live
end Ku.Event.Revised
