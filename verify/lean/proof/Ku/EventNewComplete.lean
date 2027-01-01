import Ku.EventSetType
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

abbrev newG (g : Call) (t : Ty) : Call := {g with T := g.T.push ⟨t,true,false⟩}
abbrev newVarG (g : Call) (k x : Nat) : Call := {g with T := g.T.push ⟨g.S.ty k x,false,false⟩}
abbrev newPartW (c : Cx) (i : Nat) (w : W) : W := (part .new false c (reset w i)).2
abbrev newPartGot (c : Cx) (i : Nat) (w : W) : Judge.Got := (part .new false c (reset w i)).1
abbrev newTailW (c : Cx) (_k i x : Nat) (w : W) : W :=
  newDefTail c x (newDefGets c x (reset w i))

theorem pending_boundary {g : Call} {ρ : Env} {st : St} {t : Ty} (h : NewBoundary g ρ st) :
    NewBoundary (newG g t) ρ (pendingSt st) := by
  refine ⟨?_,?_,?_⟩
  · intro x o ho; have h' := h.vars x o ho; simp [pendingSt]; omega
  · intro x d k hk; have h' := h.outs x d k hk; simp [pendingSt]; omega
  · have h' := h.globs; simp [pendingSt]; omega

theorem pending_asked_bound {g : Call} {st : St} {t : Ty}
    (h : ∀ p a, st.asked = some (p,a) → a.o < g.T.n) :
    ∀ p a, (pendingSt st).asked = some (p,a) → a.o < (newG g t).T.n := by
  intro p a ha
  have h' := h p a ha
  simp [Objs.push]; omega

theorem event_new_fresh {M : MaskForm} {pr : Prog} {rest : Rest} {fuel k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {g : Call} {w : W} {t : Ty}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .def_ x .same [.new])
    (hj : ((M.cx k).f.evs.getD i default).what = .def_ x .same [.new])
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : At (M.cx k) g ρ st w.f) (fine : Fine g.S g.T k ρ st)
    (ty : g.S.ty k x = .ref t) (world : g.S.ty k x = handTy (M.cx k) x)
    (fresh : ρ.lookup x = none) (hx : x < w.f.vs.size)
    (bound : NewBoundary g ρ st)
    (asked : ∀ p a, st.asked = some (p,a) → a.o < g.T.n)
    (aside0 : Aside (newG g t) ρ st w.f)
    (aside1 : Aside (newG g t) ρ (pendingSt st) (newPartW (M.cx k) i w).f)
    (aside2 : Aside (newVarG (newG g t) k x) ρ (pendingSt st) (newPartW (M.cx k) i w).f)
    (aside3 : Aside (newVarG (newG g t) k x)
      (newEnv ρ (pendingSt st) x) (newSt (pendingSt st) (pendingVal st))
      (mask x (newDefGets (M.cx k) x (reset w i)).f))
    (okGets : Ok (M.cx k) (newDefGets (M.cx k) x (reset w i)))
    (okClean : Ok (M.cx k) ((cleanJ e.gone (M.cx k) (newTailW (M.cx k) k i x w)).2))
    (clean : LocalPendingCleanRule (M.cx k) rest (newVarG (newG g t) k x)
      (newEnv ρ (pendingSt st) x) (newSt (pendingSt st) (pendingVal st))
      (newTailW (M.cx k) k i x w) e.gone x)
    (hb : e.by_ = .any) (hjb : ((M.cx k).f.evs.getD i default).by_ = .any)
    (ht : ((M.cx k).f.evs.getD i default).to = e.to)
    (ends : (judgeAfter (M.cx k) i w).ends = false)
    (plan : ∀ u ∈ e.to, M.pending k u = some x)
    (edge : LocalMaskEdgeRule M rest k i w g (newEnv ρ (pendingSt st) x)) :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  obtain ⟨grow1,at1,fine1,fit1⟩ := new_part_grown_at (w := reset w i) h fine bound asked aside0 aside1
  have hx1 : x < (newPartW (M.cx k) i w).f.vs.size := by
    rw [(judge_new_fact (c := M.cx k) (w := reset w i)).1]; exact hx
  have hp : ∃ b, (pendingSt st).objs[st.objs.length]? = some b ∧ b.live = true ∧ b.val = .none ∧ b.arena.isSome = true :=
    ⟨_,pending_obj_new st,rfl,rfl,rfl⟩
  obtain ⟨grow2,_,at2⟩ := fresh_set_pending_at (G := newPartGot (M.cx k) i w) at1 fine1
    (ty.symm ▸ fit1) world fresh hx1 (pending_boundary bound) (pending_asked_bound asked) hp okGets aside2 aside3
  have after := new_def_after (w := w) hj gone
  rw [new_def_machine hf he hw]
  simp only [Base.set,fresh,new,Got.bind]
  exact pending_done_any (grow1.trans grow2) (new_tail_pending at2) after okClean clean hb hjb ht ends plan edge
    (by intro p hp; rw [hw] at hp; cases hp)

theorem event_new_existing {M : MaskForm} {pr : Prog} {rest : Rest} {fuel k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {g : Call} {w : W} {t : Ty}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .def_ x .same [.new])
    (hj : ((M.cx k).f.evs.getD i default).what = .def_ x .same [.new])
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : At (M.cx k) g ρ st w.f) (fine : Fine g.S g.T k ρ st)
    (ty : g.S.ty k x = .ref t) (world : g.S.ty k x = handTy (M.cx k) x)
    (bound : NewBoundary g ρ st)
    (asked : ∀ p a, st.asked = some (p,a) → a.o < g.T.n)
    (aside0 : Aside (newG g t) ρ st w.f)
    (aside1 : Aside (newG g t) ρ (pendingSt st) (newPartW (M.cx k) i w).f)
    (dest : SetDestination (M.cx k) (newG g t) ρ (pendingSt st) x)
    (local_ : ∀ o, ρ.lookup x = some o → g.globs ≤ o)
    (disjoint : ∀ o, ρ.lookup x = some o → VarOutDisjoint (M.cx k) (newG g t) o)
    (asideSet : ∀ s, Base.set (pendingSt st) ρ x (pendingVal st) = .ok (s,ρ) →
      Aside (newG g t) ρ s (mask x (newDefGets (M.cx k) x (reset w i)).f))
    (okGets : Ok (M.cx k) (newDefGets (M.cx k) x (reset w i)))
    (okClean : Ok (M.cx k) ((cleanJ e.gone (M.cx k) (newTailW (M.cx k) k i x w)).2))
    (clean : ∀ s, LocalPendingCleanRule (M.cx k) rest (newG g t) ρ s
      (newTailW (M.cx k) k i x w) e.gone x)
    (hb : e.by_ = .any) (hjb : ((M.cx k).f.evs.getD i default).by_ = .any)
    (ht : ((M.cx k).f.evs.getD i default).to = e.to)
    (ends : (judgeAfter (M.cx k) i w).ends = false)
    (plan : ∀ u ∈ e.to, M.pending k u = some x)
    (edge : LocalMaskEdgeRule M rest k i w g ρ) :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  obtain ⟨grow1,at1,fine1,fit1⟩ := new_part_grown_at (w := reset w i) h fine bound asked aside0 aside1
  have hp : ∃ b, (pendingSt st).objs[st.objs.length]? = some b ∧ b.live = true ∧ b.val = .none ∧ b.arena.isSome = true :=
    ⟨_,pending_obj_new st,rfl,rfl,rfl⟩
  have assign := existing_set_pending_at (G := newPartGot (M.cx k) i w) at1 fine1
    (ty.symm ▸ fit1) world dest local_ disjoint hp okGets asideSet
  have after := new_def_after (w := w) hj gone
  rw [new_def_machine hf he hw]
  refine Safe.bind assign fun (s,r) _ ⟨rfl,_,_,hp⟩ => ?_
  exact pending_done_any grow1 (new_tail_pending hp) after okClean (clean s) hb hjb ht ends plan edge
    (by intro p hp; rw [hw] at hp; cases hp)

#print axioms event_new_existing
#print axioms event_new_fresh
end Ku.Event.Revised
