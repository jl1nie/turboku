import Ku.EventEnds
import Ku.EventJoin
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- This operation only changes live bits, not values, locations or arenas. -/
theorem ends_back {ρ : Env} {st : St} {l : List Nat} {i : Nat} {b' : Obj}
    (h : (ρ.ends st l).objs[i]? = some b') :
    ∃ b, st.objs[i]? = some b ∧ b'.arena = b.arena ∧ b'.val = b.val ∧
      (b'.live = true → b.live = true) := by
  rw [(ends_same_kill st ρ l).objs] at h
  simp only [endKill,St.kill,List.getElem?_mapIdx] at h
  cases hb : st.objs[i]? with
  | none => simp [hb] at h
  | some b =>
    simp only [hb,Option.map_some,Option.some.injEq] at h
    split at h <;> cases h
    · exact ⟨b,rfl,rfl,rfl,by simp⟩
    · exact ⟨_,rfl,rfl,rfl,id⟩

theorem ends_keep {ρ : Env} {st : St} {l : List Nat} {i : Nat}
    (h : i ∉ l.filterMap (fun x => ρ.lookup x)) :
    (ρ.ends st l).objs[i]? = st.objs[i]? := by
  rw [(ends_same_kill st ρ l).objs]
  have hh : (l.filterMap (fun x => ρ.lookup x)).contains i = false := by simpa using h
  simp only [endKill,St.kill,List.getElem?_mapIdx,hh,Bool.false_eq_true,ite_false]
  cases st.objs[i]? <;> rfl

theorem ends_is_back {g : Call} {ρ : Env} {st : St} {l : List Nat}
    {loc : Loc} {i : Nat} (h : Is g ρ (ρ.ends st l) loc i) : Is g ρ st loc i := by
  cases loc <;> try exact h
  obtain ⟨b,hb,ha⟩ := h
  obtain ⟨a,ha',hA,_,_⟩ := ends_back hb
  exact ⟨a,ha',by rw [← hA]; exact ha⟩

theorem ends_lies_back {g : Call} {ρ : Env} {st : St} {l : List Nat}
    {loc : Loc} {v : Val} (h : Lies g ρ (ρ.ends st l) loc v) : Lies g ρ st loc v := by
  cases loc with
  | out x d =>
    obtain ⟨r,b,hr,hb,hl,hv⟩ := h
    obtain ⟨a,ha,_,hv',hle⟩ := ends_back hb
    exact ⟨r,a,hr,ha,hle hl,by rw [← hv']; exact hv⟩
  | _ =>
    all_goals
      obtain ⟨o,b,hi,hb,hl,hv⟩ := h
      obtain ⟨a,ha,_,hv',hle⟩ := ends_back hb
      exact ⟨o,a,ends_is_back hi,ha,hle hl,hv.trans hv'⟩

theorem ends_lies'_back {g : Call} {ρ : Env} {st : St} {l : List Nat}
    {loc : Loc} {v : Val} (h : Lies' g ρ (ρ.ends st l) loc v) : Lies' g ρ st loc v := by
  rcases h with h | ⟨x,d,n,he,hf,hl⟩
  · exact .inl (ends_lies_back h)
  · exact .inr ⟨x,d,n,he,hf,ends_lies_back hl⟩

/-- I: ending local names cannot end the globals or object zero. -/
def EndLocal (g : Call) (ρ : Env) (l : List Nat) : Prop :=
  ∀ x ∈ l, ∀ o, ρ.lookup x = some o → g.globs ≤ o ∧ o ≠ 0

theorem ends_typ {c : Cx} {g : Call} {ρ : Env} {st : St} {l : List Nat}
    (ht : Typ c g ρ st) (local_ : EndLocal g ρ l) : Typ c g ρ (ρ.ends st l) := by
  refine ⟨ht.mine,ht.inner,ht.hot,ht.D,?_,ht.vars,?_,?_,ht.globTy,ht.text,ht.globs,?_⟩
  · refine ⟨?_,?_,?_⟩
    · intro o b hb
      obtain ⟨a,ha,_,hv,_⟩ := ends_back hb
      rw [hv]; exact ht.typed.fits o a ha
    · intro o b hb
      obtain ⟨a,ha,har,_,_⟩ := ends_back hb
      rw [har]; exact ht.typed.node o a ha
    · intro o b hb htext
      obtain ⟨a,ha,_,_,_⟩ := ends_back hb
      exact ht.typed.text o a ha htext
  · intro n hn
    obtain ⟨b,hb,hl,hv⟩ := ht.full n hn
    refine ⟨b,?_,hl,hv⟩
    rw [ends_keep]
    · exact hb
    · intro hm
      obtain ⟨x,hx,ho⟩ := List.mem_filterMap.mp hm
      have := (local_ x hx n ho).1
      omega
  · obtain ⟨b,hb,hl⟩ := ht.first
    refine ⟨b,?_,hl⟩
    rw [ends_keep]
    · exact hb
    · intro hm
      obtain ⟨x,hx,ho⟩ := List.mem_filterMap.mp hm
      exact (local_ x hx 0 ho).2 rfl
  · intro x d v hv hn r hr H
    exact ht.outs x d v (ends_lies'_back hv) hn r hr (ends_is_back (g := g) (loc := .node) H)

theorem ends_tab {c : Cx} {g : Call} {ρ : Env} {st : St} {l : List Nat}
    (ht : Tab c g ρ st) : Tab c g ρ (ρ.ends st l) :=
  ⟨fun n v h r hr => ht.globs n v (ends_lies_back h) r hr,
    fun v h r hr => ht.nodes v (ends_lies_back h) r hr,ht.only,ht.onlyN⟩

theorem ends_at {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W} {l : List Nat}
    (h : At c g ρ st w.f) (ok : Ok c (endRun c l w))
    (rules : EndRules c g ρ l st w) (local_ : EndLocal g ρ l) :
    At c g ρ (ρ.ends st l) (endRun c l w).f :=
  ⟨ends_loop_cov h.cov ok rules,ends_typ h.typ local_,ends_tab h.tab⟩

theorem end_after {c : Cx} {i : Nat} {w : W} {e : Ev} {l : List Nat}
    (hj : (c.f.evs.getD i default).what = .end_ l)
    (gone : c.f.gone.map (·.getD i []) = some e.gone) :
    judgeAfter c i w = ((endsJ l e.gone c) (reset w i)).2 := by
  unfold judgeAfter reset
  rw [gone,end_judge hj]
  rfl

theorem event_end {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {M : Form} {g : Call} {w : W} {l : List Nat}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .end_ l) (hj : ((M.cx k).f.evs.getD i default).what = .end_ l)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : At (M.cx k) g ρ st w.f)
    (ok : Ok (M.cx k) ((cleanJ e.gone (M.cx k)) (reset w i)).2)
    (okEnd : Ok (M.cx k) (judgeAfter (M.cx k) i w))
    (clean : LocalCleanRule (M.cx k) rest g ρ st (reset w i) e.gone)
    (rules : ∀ g' s, Grown g g' → At (M.cx k) g' ρ s ((cleanJ e.gone (M.cx k)) (reset w i)).2.f →
      EndRules (M.cx k) g' ρ l s ((cleanJ e.gone (M.cx k)) (reset w i)).2)
    (local_ : ∀ g', Grown g g' → EndLocal g' ρ l)
    (guard : GuardRule (M.cx k) ρ e (judgeAfter (M.cx k) i w).f)
    (selected : SelectedAtRule (M.cx k) i w ρ e)
    (edge : LocalEdgeRule M rest k i w g ρ) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [end_machine hf he (Or.inl hw)]
  refine Safe.bind (clean h ok) fun (_,s) _ ⟨g',hg,ha⟩ => ?_
  have eq := (end_after (e := e) (w := w) hj gone).trans (endsJ_fact (M.cx k) (reset w i) l e.gone)
  have hh := ends_at ha (eq ▸ okEnd) (rules g' s hg ha) (local_ g' hg)
  exact on_cov hg (congrArg W.f eq.symm ▸ hh) guard selected edge
    (by intro p hp; rw [hw] at hp; cases hp)

#print axioms ends_back
#print axioms ends_keep
#print axioms ends_lies_back
#print axioms ends_typ
#print axioms ends_tab
#print axioms ends_at
#print axioms end_after
#print axioms event_end
end Ku.Event.Revised
