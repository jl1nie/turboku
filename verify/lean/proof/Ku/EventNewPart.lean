import Ku.EventTypeKeep
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem judge_new_fact {c : Cx} {w : W} :
    let w' := (part .new false c w).2
    w'.f = {w.f with marks := w'.f.marks} ∧
    (part .new false c w).1.v = {has := .full,loans := [loan .node true]} := by
  constructor <;> rfl

theorem new_part_at {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    (h : At c g ρ st w.f) (bound : NewBoundary g ρ st)
    (kind : (g.T st.objs.length).node = true) (oldRefs : OldRefBounds st)
    (aside : Aside g ρ (pendingSt st) (part .new false c w).2.f) :
    At c g ρ (pendingSt st) (part .new false c w).2.f := by
  have eq := (judge_new_fact (c := c) (w := w)).1
  -- Mark updates from the actual Judge classes call are carried by Aside.
  have hcov : Cov g ρ (pendingSt st) (part .new false c w).2.f := by
    rw [eq] at aside ⊢
    exact pending_alloc_cov_marks h.cov bound aside
  exact ⟨hcov,pending_alloc_typ h.typ bound kind oldRefs,pending_alloc_tab h.tab bound⟩

end Ku.Event.Revised

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def newDefTail (c : Cx) (x : Nat) (w : W) : W :=
  ((do
      if x < c.f.names.size then says x none else upd fun f => {f with lit := none} : J Unit) c w).2

def newDefGets (c : Cx) (x : Nat) (w : W) : W :=
  (gets x (part .new false c w).1 c (part .new false c w).2).2

theorem new_def_after {c : Cx} {i : Nat} {w : W} {e : Ev} {x : Nat}
    (hj : (c.f.evs.getD i default).what = .def_ x .same [.new])
    (gone : c.f.gone.map (·.getD i []) = some e.gone) :
    judgeAfter c i w = (cleanJ e.gone c (newDefTail c x (newDefGets c x (reset w i)))).2 := by
  unfold judgeAfter newDefTail newDefGets reset
  rw [gone]
  unfold Ku.Judge.does
  rw [hj]
  simp [List.mapM_cons,allMarks,Ku.Judge.ty,bind,ReaderT.bind,StateT.bind,read,readThe,get,getThe,
    modify,modifyGet,MonadStateOf.get,MonadReaderOf.read,liftM,monadLift,MonadLift.monadLift,pure,cleanJ]
  dsimp [ReaderT.run,StateT.run,ReaderT.bind,StateT.bind,ReaderT.pure,StateT.pure,pure,bind,StateT.get]
  have read_eq : ∀ z, (ReaderT.read : J Cx) c z = (c,z) := fun _ => rfl
  simp only [read_eq]
  generalize hg : part .new false c {w with gone := [],ends := false,now := i} = res
  obtain ⟨a,z⟩ := res
  simp only [List.foldl_nil]
  generalize hg' : gets x a c z = res'
  obtain ⟨b,z'⟩ := res'
  by_cases hx : x < c.f.names.size
  all_goals simp only [hx,ite_true,ite_false,ReaderT.bind,StateT.bind,ReaderT.pure,StateT.pure,pure,bind]
  all_goals try rfl
  all_goals split <;> rfl

theorem new_def_machine {pr : Prog} {rest : Rest} {fuel k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .def_ x .same [.new]) :
    step pr rest fuel (.ev k i ρ) st =
      (Base.set (pendingSt st) ρ x (pendingVal st)).bind
        (fun (s,r) => doneE rest k e s r) := by
  rw [step_ev hf he]
  simp only [evE,hw,makes,Part.make,built,bind,Got.bind,pendingSt,pendingVal]

#print axioms judge_new_fact
#print axioms new_part_at
#print axioms new_def_after
#print axioms new_def_machine
end Ku.Event.Revised

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem new_tail_fact {c : Cx} {x : Nat} {w : W} :
    (newDefTail c x w).f = (if x < c.f.names.size then {w.f with flags := w.f.flags.filter (·.1 != x)}
      else {w.f with lit := none}) := by
  unfold newDefTail
  by_cases hx : x < c.f.names.size <;> simp only [hx,ite_true,ite_false] <;> rfl

theorem new_tail_pending {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W} {x : Nat}
    (h : PendingAt c g ρ st w.f x) :
    PendingAt c g ρ st (newDefTail c x w).f x := by
  rw [new_tail_fact]
  split
  · exact ⟨⟨{h.at_.cov with flags := fun y l hl => h.at_.cov.flags y l (List.mem_filter.mp hl).1},h.at_.typ,h.at_.tab⟩,h.pending,h.full⟩
  · exact ⟨⟨{h.at_.cov with size := h.at_.cov.size},h.at_.typ,h.at_.tab⟩,h.pending,h.full⟩

theorem Pending.same {ρ : Env} {st s : St} {x : Nat} (h : Pending ρ st x) (hs : Same st s) :
    Pending ρ s x := by
  obtain ⟨o,b,born,he,hb,hl,hv,ha⟩ := h.node
  exact ⟨⟨o,b,born,by rw [hs.var]; exact he,by rw [hs.objs]; exact hb,hl,hv,ha⟩⟩

theorem PendingAt.same {c : Cx} {g : Call} {ρ : Env} {st s : St} {f : Fact} {x : Nat}
    (h : PendingAt c g ρ st f x) (hs : Same st s) : PendingAt c g ρ s f x :=
  ⟨h.at_.same hs,h.pending.same hs,h.full⟩

def LocalPendingCleanRule (c : Cx) (rest : Rest) (g : Call) (ρ : Env)
    (st : St) (w : W) (l : List (Nat × Bool)) (x : Nat) : Prop :=
  PendingAt c g ρ st w.f x → Ok c ((cleanJ l c) w).2 →
    Safe (rest (.vars l ρ) st) fun (_,s') =>
      ∃ g', Grown g g' ∧ PendingAt c g' ρ s' ((cleanJ l c) w).2.f x

/-- The straight-through selector after new needs the ordinary cleanup
induction contract with the same pending handle, and an I static-plan edge.
The actual edge is proved by goes_any rather than assumed. -/
theorem pending_done_any {M : MaskForm} {rest : Rest} {k i x : Nat} {e : Ev}
    {g g' : Call} {ρ : Env} {st : St} {w mid : W}
    (grown : Grown g g') (h : PendingAt (M.cx k) g' ρ st mid.f x)
    (eq : judgeAfter (M.cx k) i w = (cleanJ e.gone (M.cx k) mid).2)
    (ok : Ok (M.cx k) ((cleanJ e.gone (M.cx k) mid).2))
    (clean : LocalPendingCleanRule (M.cx k) rest g' ρ st mid e.gone x)
    (hb : e.by_ = .any) (hj : ((M.cx k).f.evs.getD i default).by_ = .any)
    (ht : ((M.cx k).f.evs.getD i default).to = e.to)
    (ends : (judgeAfter (M.cx k) i w).ends = false)
    (plan : ∀ t ∈ e.to, M.pending k t = some x)
    (edge : LocalMaskEdgeRule M rest k i w g ρ)
    (notTag : ∀ p, e.what ≠ .tag p) :
    Safe (doneE rest k e st ρ) fun (v,s) => M.Ret k g v s := by
  unfold doneE
  refine Safe.bind (clean h ok) fun (_,s) _ ⟨g'',gr,hp⟩ => ?_
  rw [on_pick notTag]
  simp only [pick,hb]
  refine Safe.bind (pickAny_safe e s) fun (j,s') _ hs => ?_
  unfold goE
  split
  · rename_i t hm
    have mem : (t,(judgeAfter (M.cx k) i w).f) ∈ (goes (M.cx k) i w).2 := by
      rw [goes_any hj ends,ht]
      exact List.mem_map.mpr ⟨t,List.mem_of_getElem? hm,rfl⟩
    refine edge g'' s' t _ (grown.trans gr) mem ?_
    rw [plan t (List.mem_of_getElem? hm),eq]
    exact hp.same hs
  · trivial

#print axioms new_tail_pending
#print axioms pending_done_any
end Ku.Event.Revised
