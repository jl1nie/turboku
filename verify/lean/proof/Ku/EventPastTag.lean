import Ku.EventPastControl
import Ku.EventNumCore
import Ku.EventLiveTag
import Ku.EventTagEdges
import Ku.EventMoreJudge
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000

theorem typ_core_asked {c : Cx} {g : Call} {ρ : Env} {st : St}
    {a : Option (Place × Base.At)} (h : TypCore c g ρ st) :
    TypCore c g ρ {st with asked := a} :=
  ⟨h.mine,h.inner,h.hot,h.D,⟨h.typed.fits,h.typed.node,h.typed.text⟩,
   h.vars,h.full,h.first,h.globTy,h.text,h.globs,h.entry⟩

theorem found_tag_bound {g : Call} {ρ : Env} {st : St} {a : Base.At}
    {r : Found} {i : Nat} {ts : List Ty} {t : Nat} {l : List Val}
    (h : FoundZ g ρ st a r (.enum i ts) false) (hr : st.read a = .ok (.alt t l)) :
    r.ty = .enum i ts ∧ t < (g.S.D.variants i ts).length := by
  rcases h with h | ⟨h,_⟩
  · refine ⟨h.ty,?_⟩
    obtain ⟨v,hv,hn,hh⟩ := h.here
    rw [hr] at hv
    cases hv
    cases hs : a.s with
    | some z => simp [hs] at hh
    | none =>
      simp only [hs] at hh
      obtain ⟨_,fit⟩ := hh
      cases fit with
      | alt he _ _ => exact (List.getElem?_eq_some_iff.mp he).1
  · cases h

/-- Actual discriminant read under the revised reader, retaining More
and recording the same address as the machine. -/
theorem tag_prefix_core {P : Place → Prop} {c : Cx} {g : Call} {ρ : Env}
    {st : St} {w : W} {p : Place} {i : Nat} {ts : List Ty}
    (h : AtCore c g ρ st w.f)
    (hT : ThereCoreFor c g ρ P) (hp : P p)
    (ty : ReadType c g ρ p (.enum i ts) false)
    (ok : Ok c ((there p false c) w).2) :
    Safe (readP st ρ p) fun (a,s,v) =>
      AtCore c g ρ {s with asked := some (p,a)} ((tagJ p c) w).2.f ∧
        ∃ t l, v = .alt t l ∧ s.read a = .ok (.alt t l) ∧ t < ((tagJ p c) w).2.many := by
  obtain ⟨hr,hp',hi⟩ := ty
  obtain ⟨hc,hfind⟩ := (hT h.tab h.typ hr hp' hi hp).spec w h.cov ok
  have hseen := tag_there_seen ok
  have hm := (tri_there_more (c := c) (p := p) (m := w.f.more)).spec w rfl ok
  unfold readP
  rcases hfind with hstop | ⟨a,s,hs,he,hfound⟩
  · simp [hstop, bind, Base.Got.bind, Safe]
  · obtain ⟨t,l,hr,q,hq,hw⟩ := tag_enum hfound
    obtain ⟨ht,hbound⟩ := found_tag_bound hfound hr
    have hb : t < ((tagJ p c) w).2.many := by
      change t < (match ((there p false c) w).1.ty with | .enum i a => (c.D.variants i a).length | _ => 0)
      rw [ht,← h.typ.D]
      exact hbound
    simp only [he, bind, Base.Got.bind, hr]
    refine ⟨⟨?_,typ_core_asked (h.typ.same hs),tab_asked (hs.tab h.tab),?_⟩,t,l,rfl,hr,hb⟩
    · rw [tag_fact]
      exact tag_record (hs.cov hc) ⟨q, mem_un.mpr (.inr (List.mem_map.mpr ⟨q,hq,rfl⟩)),
        h.typ.hot _ (hseen _ hq), hw⟩
    · intro p' hmore
      rw [tag_fact] at hmore
      change ((there p false c) w).2.f.more = some p' at hmore
      exact h.more.same_objects hs.objs p' (hm.symm.trans hmore)

/-- The I tag-edge contract carries Cov only: TypCore, Tab, More and
Live are preserved independently from the actual selected edge. -/
def TagSelectedCoreRule (c : Cx) (i : Nat) (w : W) (ρ : Env)
    (e : Ev) (p : Place) (ls : List (List Nat)) : Prop :=
  ∀ g st a t l j, AtCore c g ρ st (judgeAfter c i w).f →
    Settled g ρ st → st.asked = some (p,a) → st.read a = .ok (.alt t l) →
    e.to[(ls.findIdx? (·.contains t)).getD ls.length]? = some j →
    ∃ f, (j,f) ∈ (goes c i w).2 ∧ Cov g ρ st f

theorem tag_select_core {M : Form} {rest : Rest} {k i : Nat} {e : Ev} {g g' : Call}
    {ρ : Env} {st : St} {w : W} {p : Place} {a : Base.At}
    {ls : List (List Nat)} {t : Nat} {l : List Val} {d : List Nat}
    (hw : e.what = .tag p) (hb : e.by_ = .tag ls)
    (ha : st.asked = some (p,a)) (hr : st.read a = .ok (.alt t l))
    (grown : Grown g g') (h : AtCore (M.cx k) g' ρ st (judgeAfter (M.cx k) i w).f)
    (live : Live M.S g' k ρ st d) (dead : DeadEdges M k e d)
    (selected : TagSelectedCoreRule (M.cx k) i w ρ e p ls)
    (edge : CoreEdgeRule M rest k i w g ρ) :
    Safe (onE rest k e st ρ) fun (v,s) => M.Ret k g v s := by
  simp only [onE, hw, hb, ha, St.find]
  simp [St.at_, bind, Base.Got.bind, hr]
  change Safe (goE rest k ρ e st ((ls.findIdx? (·.contains t)).getD ls.length)) _
  cases he : e.to[(ls.findIdx? (·.contains t)).getD ls.length]? with
  | none => simp only [goE,he,Safe]
  | some j =>
    simp only [goE,he]
    obtain ⟨f,hm,hf⟩ := selected g' st a t l j h live.settled ha hr he
    have more : More g' ρ st f := fun p hp => h.more p ((goes_more hm).symm.trans hp)
    exact edge g' st j f grown hm ⟨hf,h.typ,h.tab,more⟩ (live.weaken (dead j (List.mem_of_getElem? he)))

/-- Base.step directly gives this for the empty cleanup task. -/
def EmptyVarsRule (rest : Rest) : Prop :=
  ∀ ρ st, rest (.vars [] ρ) st = .ok (.int 0,st)

theorem empty_vars_step (pr : Prog) (rest : Rest) (fuel : Nat) :
    EmptyVarsRule (step pr rest fuel) := by
  intro ρ st
  rfl

theorem event_tag_core_of {P : Place → Prop} {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {p : Place}
    {c : Cx} {g : Call} {w w0 : W} {M : Form} {j : Nat} {ts : List Ty}
    {ls : List (List Nat)} {q : Ty × Bool × Bool}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .tag p) (hb : e.by_ = .tag ls)
    (ctx : c = M.cx k) (start : w0 = reset w i)
    (hjNode : (c.f.evs.getD i default).what = .tag p)
    (gone : c.f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore c g ρ st w0.f) (live : Live M.S g k ρ st (M.dead k i))
    (hT : ThereCoreFor c g ρ P) (hp : P p)
    (ty : ReadType c g ρ p (.enum j ts) false)
    (shape : Shape.place M.S k p = some q)
    (ok : Ok c ((there p false c) w0).2)
    (empty : e.gone = []) (restEmpty : EmptyVarsRule rest)
    (dead : DeadEdges M k e (M.dead k i))
    (selected : TagSelectedCoreRule c i w ρ e p ls)
    (edge : CoreEdgeRule M rest k i w g ρ) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  subst c
  subst w0
  rw [tag_machine hf he hw]
  refine Safe.bind (tag_prefix_core h hT hp ty ok) fun (a,s,v) hs ⟨hc,t,l,_,hr,hbound⟩ => ?_
  have hl := live.tag (readP_place hs) (by rw [live.world]; exact shape)
  unfold doneE
  dsimp only
  rw [empty,restEmpty]
  simp only [Got.bind,bind]
  have after : ((tagJ p (M.cx k)) (reset w i)).2.f = (judgeAfter (M.cx k) i w).f := by
    unfold judgeAfter
    rw [gone,tag_judge hjNode,empty]
    rfl
  exact tag_select_core hw hb rfl hr (.refl _) (after ▸ hc) hl dead selected edge

theorem cov_tag_free {g : Call} {ρ : Env} {st : St} {f : Fact}
    (h : Cov g ρ st f) (x : Nat) : Cov g ρ st {f with vs := f.vs.modify x fun v => {v with free := true}} := by
  refine {h with size := ?_, there := ?_, vars := ?_}
  · simpa using h.size
  · intro y hy
    simp only [getD_free] at hy
    split at hy <;> exact h.there y hy
  · intro y o b hy hb hl
    simp only [getD_free]
    split
    · exact val_free (h.vars y o b hy hb hl)
    · exact h.vars y o b hy hb hl

theorem tag_free_cov {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact}
    (h : Cov g ρ st f) (p : Place) (tags : List Nat) : Cov g ρ st (tagFree c p f tags) := by
  unfold tagFree
  split
  · split
    · exact cov_tag_free h _
    · exact h
  · exact h

theorem tag_edge_cov {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact} {p : Place}
    {ls : List (List Nat)} {t : Nat} {l : List Val} {a : Base.At}
    (h : Cov g ρ st f)
    (ha : st.asked = some (p,a)) (hr : st.read a = .ok (.alt t l)) :
    Cov g ρ st (tagEdge c p f ls ((ls.findIdx? (·.contains t)).getD ls.length)) := by
  unfold tagEdge
  have hh := tag_free_cov (c := c) h p (ls.getD ((ls.findIdx? (·.contains t)).getD ls.length) ((List.range (tagTypes c p).length).filter (!ls.flatten.contains ·)))
  refine {hh with asked := ?_}
  cases he : ls.findIdx? (·.contains t) with
  | none => simp [Asked]
  | some j =>
    have hmem := List.of_findIdx?_eq_some he
    cases hs : ls[j]? with
    | none => simp [hs,Asked]
    | some tags =>
      have ht : t ∈ tags := by simpa [hs] using hmem
      cases hf : f.asked with
      | none => simp [hs,Asked]
      | some z =>
        obtain ⟨q,old,vs⟩ := z
        have oldAsked := h.asked
        rw [hf] at oldAsked
        obtain ⟨b,hb,hway,_⟩ := oldAsked
        rw [ha] at hb
        cases hb
        simp only [Option.getD_some,hs,Asked]
        exact ⟨a,ha,hway,fun _ => ⟨t,l,hr,ht⟩⟩

theorem selected_tag_core {c : Cx} {i : Nat} {w : W} {ρ : Env} {e : Ev}
    {p : Place} {ls : List (List Nat)}
    (hw : (c.f.evs.getD i default).what = .tag p)
    (hb : (c.f.evs.getD i default).by_ = .tag ls)
    (ht : (c.f.evs.getD i default).to = e.to)
    (he : (judgeAfter c i w).ends = false)
    (bound : ∀ g st a t l, AtCore c g ρ st (judgeAfter c i w).f → Settled g ρ st →
      st.asked = some (p,a) → st.read a = .ok (.alt t l) → t < (judgeAfter c i w).many) :
    TagSelectedCoreRule c i w ρ e p ls := by
  intro g st a t l j h settled ha hr hj
  let idx := (ls.findIdx? (·.contains t)).getD ls.length
  refine ⟨tagEdge c p (judgeAfter c i w).f ls idx,?_,tag_edge_cov h.cov ha hr⟩
  rw [goes_tag hw hb he,ht]
  apply List.mem_filterMap.mpr
  have hi := (List.getElem?_eq_some_iff.mp hj).1
  refine ⟨(idx,j),List.mem_mapIdx.mpr ⟨idx,hi,?_⟩,?_⟩
  · exact congrArg (fun j => (idx,j)) (List.getElem?_eq_some_iff.mp hj).2
  · have hn := tag_idx_not_pruned (bound g st a t l h settled ha hr) (ls := ls)
    simp only [idx,hn,Bool.false_eq_true,ite_false]

theorem tag_select_core_bound {M : Form} {rest : Rest} {k i : Nat} {e : Ev} {g g' : Call}
    {ρ : Env} {st : St} {w : W} {p : Place} {a : Base.At}
    {ls : List (List Nat)} {t : Nat} {l : List Val} {d : List Nat}
    (hw : e.what = .tag p) (hb : e.by_ = .tag ls)
    (ha : st.asked = some (p,a)) (hr : st.read a = .ok (.alt t l))
    (grown : Grown g g') (h : AtCore (M.cx k) g' ρ st (judgeAfter (M.cx k) i w).f)
    (live : Live M.S g' k ρ st d) (dead : DeadEdges M k e d)
    (hjNode : ((M.cx k).f.evs.getD i default).what = .tag p)
    (hjPick : ((M.cx k).f.evs.getD i default).by_ = .tag ls)
    (hjTo : ((M.cx k).f.evs.getD i default).to = e.to)
    (ends : (judgeAfter (M.cx k) i w).ends = false)
    (bound : t < (judgeAfter (M.cx k) i w).many)
    (edge : CoreEdgeRule M rest k i w g ρ) :
    Safe (onE rest k e st ρ) fun (v,s) => M.Ret k g v s := by
  simp only [onE, hw, hb, ha, St.find]
  simp [St.at_, bind, Base.Got.bind, hr]
  change Safe (goE rest k ρ e st ((ls.findIdx? (·.contains t)).getD ls.length)) _
  cases he : e.to[(ls.findIdx? (·.contains t)).getD ls.length]? with
  | none => simp only [goE,he,Safe]
  | some j =>
    simp only [goE,he]
    let idx := (ls.findIdx? (·.contains t)).getD ls.length
    let f := tagEdge (M.cx k) p (judgeAfter (M.cx k) i w).f ls idx
    have hf : Cov g' ρ st f := tag_edge_cov h.cov ha hr
    have hm : (j,f) ∈ (goes (M.cx k) i w).2 := by
      rw [goes_tag hjNode hjPick ends,hjTo]
      apply List.mem_filterMap.mpr
      have hi := (List.getElem?_eq_some_iff.mp he).1
      refine ⟨(idx,j),List.mem_mapIdx.mpr ⟨idx,hi,?_⟩,?_⟩
      · exact congrArg (fun j => (idx,j)) (List.getElem?_eq_some_iff.mp he).2
      · have hn := tag_idx_not_pruned bound (ls := ls)
        simp only [idx,hn,Bool.false_eq_true,ite_false,f]
    have more : More g' ρ st f := fun p hp => h.more p ((goes_more hm).symm.trans hp)
    exact edge g' st j f grown hm ⟨hf,h.typ,h.tab,more⟩ (live.weaken (dead j (List.mem_of_getElem? he)))

theorem event_tag_core_bound {P : Place → Prop} {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {p : Place}
    {c : Cx} {g : Call} {w w0 : W} {M : Form} {j : Nat} {ts : List Ty}
    {ls : List (List Nat)} {q : Ty × Bool × Bool}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .tag p) (hb : e.by_ = .tag ls)
    (ctx : c = M.cx k) (start : w0 = reset w i)
    (hjNode : (c.f.evs.getD i default).what = .tag p)
    (gone : c.f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore c g ρ st w0.f) (live : Live M.S g k ρ st (M.dead k i))
    (hT : ThereCoreFor c g ρ P) (hp : P p)
    (ty : ReadType c g ρ p (.enum j ts) false)
    (shape : Shape.place M.S k p = some q)
    (ok : Ok c ((there p false c) w0).2)
    (empty : e.gone = []) (restEmpty : EmptyVarsRule rest)
    (dead : DeadEdges M k e (M.dead k i))
    (hjPick : (c.f.evs.getD i default).by_ = .tag ls)
    (hjTo : (c.f.evs.getD i default).to = e.to)
    (ends : (judgeAfter c i w).ends = false)
    (edge : CoreEdgeRule M rest k i w g ρ) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  subst c
  subst w0
  rw [tag_machine hf he hw]
  refine Safe.bind (tag_prefix_core h hT hp ty ok) fun (a,s,v) hs ⟨hc,t,l,_,hr,hbound⟩ => ?_
  have hl := live.tag (readP_place hs) (by rw [live.world]; exact shape)
  unfold doneE
  dsimp only
  rw [empty,restEmpty]
  simp only [Got.bind,bind]
  have after : ((tagJ p (M.cx k)) (reset w i)).2.f = (judgeAfter (M.cx k) i w).f := by
    unfold judgeAfter
    rw [gone,tag_judge hjNode,empty]
    rfl
  have bound : t < (judgeAfter (M.cx k) i w).many := by
    unfold judgeAfter
    rw [gone,tag_judge hjNode,empty]
    exact hbound
  exact tag_select_core_bound hw hb rfl hr (.refl _) (after ▸ hc) hl dead hjNode hjPick hjTo ends bound edge

theorem event_tag_core_no_to {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {p : Place}
    {c : Cx} {g : Call} {w w0 : W} {M : Form} {j : Nat} {ts : List Ty}
    {ls : List (List Nat)} {q : Ty × Bool × Bool}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .tag p) (hb : e.by_ = .tag ls)
    (ctx : c = M.cx k) (start : w0 = reset w i)
    (hjNode : (c.f.evs.getD i default).what = .tag p)
    (gone : c.f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore c g ρ st w0.f) (live : Live M.S g k ρ st (M.dead k i))
    (hp : .to ∉ p.way)
    (ty : ReadType c g ρ p (.enum j ts) false)
    (shape : Shape.place M.S k p = some q)
    (ok : Ok c ((there p false c) w0).2)
    (empty : e.gone = []) (restEmpty : EmptyVarsRule rest)
    (dead : DeadEdges M k e (M.dead k i))
    (hjPick : (c.f.evs.getD i default).by_ = .tag ls)
    (hjTo : (c.f.evs.getD i default).to = e.to)
    (ends : (judgeAfter c i w).ends = false)
    (edge : CoreEdgeRule M rest k i w g ρ) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s :=
  event_tag_core_bound hf he hw hb ctx start hjNode gone h live there_core_no_to hp ty shape ok empty restEmpty dead hjPick hjTo ends edge

#print axioms event_tag_core_no_to
#print axioms found_tag_bound
#print axioms tag_select_core_bound
#print axioms event_tag_core_bound
#print axioms cov_tag_free
#print axioms tag_free_cov
#print axioms tag_edge_cov
#print axioms selected_tag_core
#print axioms typ_core_asked
#print axioms tag_prefix_core
#print axioms tag_select_core
#print axioms empty_vars_step
#print axioms event_tag_core_of
end Ku.Event.Revised
