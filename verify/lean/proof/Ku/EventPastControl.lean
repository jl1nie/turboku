import Ku.EventMoreControl
import Ku.EventTypCore
import Ku.EventEither
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- The common F boundary after the past migration. There is no
Typ.outs field and no WriteOutSafe in the interface. The old At and
AtMore remain only for conditional legacy proofs until migrated. -/
structure AtCore (c : Cx) (g : Call) (ρ : Env) (st : St) (f : Fact) : Prop where
  cov : Cov g ρ st f
  typ : TypCore c g ρ st
  tab : Ku.Cover.Tab c g ρ st
  more : More g ρ st f

theorem AtCore.has (h : AtCore c g ρ st b) (hh : a.has b = true)
    (hs : a.vs.size = b.vs.size) : AtCore c g ρ st a :=
  ⟨cov_has hh hs h.cov,h.typ,h.tab,h.more.has hh⟩

theorem AtCore.same (h : AtCore c g ρ st f) (hs : Same st s) :
    AtCore c g ρ s f :=
  ⟨hs.cov h.cov,h.typ.same hs,hs.tab h.tab,h.more.same hs⟩

def Form.corePre (M : Form) (k i : Nat) (ρ : Env) (st : St) : Prop :=
  ∃ g, AtCore (M.cx k) g ρ st (M.F k i) ∧ Live M.S g k ρ st (M.dead k i)

def Form.corePost (M : Form) (k i : Nat) (ρ : Env) (st : St) (v : Val) (s : St) : Prop :=
  ∀ g, AtCore (M.cx k) g ρ st (M.F k i) →
    Live M.S g k ρ st (M.dead k i) → M.Ret k g v s

/-- G/H/I cleanup: the new common boundary is the input and result,
so this no longer assumes the discarded pointwise out restriction. -/
def CoreCleanRule (S : World) (c : Cx) (k : Nat) (rest : Rest) (g : Call) (ρ : Env)
    (st : St) (w : W) (l : List (Nat × Bool)) (d : List Nat) : Prop :=
  AtCore c g ρ st w.f → Live S g k ρ st d → Ok c ((cleanJ l c) w).2 →
  Safe (rest (.vars l ρ) st) fun (_,st') =>
    ∃ g', Grown g g' ∧ AtCore c g' ρ st' ((cleanJ l c) w).2.f ∧ Live S g' k ρ st' d

def CoreEdgeRule (M : Form) (rest : Rest) (k i : Nat) (w : W) (g : Call) (ρ : Env) : Prop :=
  ∀ g' s t f, Grown g g' → (t,f) ∈ (goes (M.cx k) i w).2 →
    AtCore (M.cx k) g' ρ s f → Live M.S g' k ρ s (M.dead k t) →
    Safe (rest (.ev k t ρ) s) (fun (v,s') => M.Ret k g v s')

/-- The same induction hypothesis as before, now with the revised
boundary. -/
theorem core_edge_of {M : Form} {rest : Rest} {I : Theorems.Inv} (hI : I.does rest)
    (pre : ∀ k i ρ st, M.corePre k i ρ st → I.Pre (.ev k i ρ) st)
    (post : ∀ k i ρ st v st', I.Post (.ev k i ρ) st v st' → M.corePost k i ρ st v st')
    (flow : EdgeFacts M k i w) : CoreEdgeRule M rest k i w g ρ := by
  intro g' s t f grow hm h live
  obtain ⟨hs,hh⟩ := flow t f hm
  have a := h.has hh hs
  have := hI (.ev k t ρ) s (pre k t ρ s ⟨g',a,live⟩)
  unfold Safe
  split at this <;> simp_all
  exact M.ret grow (post k t ρ s _ _ this g' a live)

/-- A number that nobody set (`junk`) gives any number, which the judge does not reckon with: so `Settled` is needed here. -/
def CoreGuardRule (c : Cx) (ρ : Env) (e : Ev) (f : Fact) : Prop :=
  ∀ g s, AtCore c g ρ s f → Settled g ρ s → ∀ l all n, e.by_ = .when l all n → Ku.Cover.Out ρ s n

/-- Since a non-tag choice only changes the coin, I need supply the
new Cov, not a new TypCore or table or More witness. -/
def CoreSelectedRule (c : Cx) (i : Nat) (w : W) (ρ : Env) (e : Ev) : Prop :=
  ∀ g st j s t, AtCore c g ρ st (judgeAfter c i w).f →
    Settled g ρ st → pick e ρ st = .ok (j,s) → e.to[j]? = some t →
    ∃ f, (t,f) ∈ (goes c i w).2 ∧ Cov g ρ s f

theorem pick_core_safe {c : Cx} {g : Call} {ρ : Env} {e : Ev} {st : St} {f : Fact}
    (h : AtCore c g ρ st f) (settled : Settled g ρ st) (guard : CoreGuardRule c ρ e f) :
    Safe (pick e ρ st) fun (_,s) => Same st s := by
  unfold pick
  split
  · rename_i l all n hb
    dsimp only
    split
    · split
      · exact Same.rfl_
      · split
        · exact same_coin
        · rcases guard g st h settled l all n hb with h0 | ⟨v,s,hs,he,_⟩
          · simp [h0,bind,Got.bind,Safe]
          · simp [he,bind,Got.bind,Safe,hs]
    · exact Same.rfl_
  · exact pickAny_safe e st

theorem selected_any_core {c : Cx} {i : Nat} {w : W} {ρ : Env} {e : Ev}
    (hb : e.by_ = .any) (hj : (c.f.evs.getD i default).by_ = .any)
    (ht : (c.f.evs.getD i default).to = e.to)
    (he : (judgeAfter c i w).ends = false) : CoreSelectedRule c i w ρ e := by
  intro g st j s t h _ hp hm
  have hs : Same st s := by
    simp only [pick,hb] at hp
    have hh := pickAny_safe e st
    rw [hp] at hh
    exact hh
  refine ⟨_,?_,hs.cov h.cov⟩
  rw [goes_any hj he,ht]
  exact List.mem_map.mpr ⟨t,List.mem_of_getElem? hm,rfl⟩

theorem on_core_live_dead {M : Form} {rest : Rest} {k i : Nat} {e : Ev} {g g' : Call}
    {ρ : Env} {st : St} {w : W} {d : List Nat}
    (grow : Grown g g') (h : AtCore (M.cx k) g' ρ st (judgeAfter (M.cx k) i w).f)
    (live : Live M.S g' k ρ st d) (dead : DeadEdges M k e d)
    (guard : CoreGuardRule (M.cx k) ρ e (judgeAfter (M.cx k) i w).f)
    (selected : CoreSelectedRule (M.cx k) i w ρ e)
    (edge : CoreEdgeRule M rest k i w g ρ) (notTag : ∀ p, e.what ≠ .tag p) :
    Safe (onE rest k e st ρ) fun (v,s) => M.Ret k g v s := by
  rw [on_pick notTag]
  refine Safe.bind (pick_core_safe h live.settled guard) fun (j,s) hp hs => ?_
  cases ht : e.to[j]? with
  | none => simp [goE,ht,Safe]
  | some t =>
    simp only [goE,ht]
    obtain ⟨f,hm,hcov⟩ := selected g' st j s t h live.settled hp ht
    have more : More g' ρ s f := by
      intro p hfp
      exact h.more.same hs p ((goes_more hm).symm.trans hfp)
    exact edge g' s t f grow hm ⟨hcov,h.typ.same hs,hs.tab h.tab,more⟩
      ((live.same hs).weaken (dead t (List.mem_of_getElem? ht)))

theorem done_core_live_dead {M : Form} {rest : Rest} {k i : Nat} {e : Ev} {g g' : Call}
    {ρ : Env} {st : St} {w mid : W} {d : List Nat}
    (grow : Grown g g') (h : AtCore (M.cx k) g' ρ st mid.f) (live : Live M.S g' k ρ st d)
    (ok : Ok (M.cx k) ((cleanJ e.gone (M.cx k)) mid).2)
    (clean : CoreCleanRule M.S (M.cx k) k rest g' ρ st mid e.gone d)
    (after : ((cleanJ e.gone (M.cx k)) mid).2.f = (judgeAfter (M.cx k) i w).f)
    (dead : DeadEdges M k e d)
    (guard : CoreGuardRule (M.cx k) ρ e (judgeAfter (M.cx k) i w).f)
    (selected : CoreSelectedRule (M.cx k) i w ρ e)
    (edge : CoreEdgeRule M rest k i w g ρ) (notTag : ∀ p, e.what ≠ .tag p) :
    Safe (doneE rest k e st ρ) fun (v,s) => M.Ret k g v s := by
  unfold doneE
  exact Safe.bind (clean h live ok) fun (_,s) _ ⟨g'',gr,h',hl⟩ =>
    on_core_live_dead (grow.trans gr) (after ▸ h') hl dead guard selected edge notTag

/-- The actual join event under the revised common boundary. -/
theorem event_join_core {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {M : Form} {g : Call} {w : W}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .join) (hj : ((M.cx k).f.evs.getD i default).what = .join)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (ok : Ok (M.cx k) ((cleanJ e.gone (M.cx k)) (reset w i)).2)
    (clean : CoreCleanRule M.S (M.cx k) k rest g ρ st (reset w i) e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : CoreGuardRule (M.cx k) ρ e (judgeAfter (M.cx k) i w).f)
    (selected : CoreSelectedRule (M.cx k) i w ρ e)
    (edge : CoreEdgeRule M rest k i w g ρ) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [step_ev hf he]
  simp only [evE,hw]
  exact done_core_live_dead (w := w) (mid := reset w i) (i := i) (Grown.refl _) h live ok clean
    (congrArg W.f (join_after hj gone).symm) dead guard selected edge
    (by intro p hp; rw [hw] at hp; cases hp)

#print axioms event_join_core
/-- The actual either event under the revised common boundary. -/
theorem event_either_core {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {M : Form} {g : Call} {w : W}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .either) (hj : ((M.cx k).f.evs.getD i default).what = .either)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (ok : Ok (M.cx k) ((cleanJ e.gone (M.cx k)) (reset w i)).2)
    (clean : CoreCleanRule M.S (M.cx k) k rest g ρ st (reset w i) e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : CoreGuardRule (M.cx k) ρ e (judgeAfter (M.cx k) i w).f)
    (selected : CoreSelectedRule (M.cx k) i w ρ e)
    (edge : CoreEdgeRule M rest k i w g ρ) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [step_ev hf he]
  simp only [evE,hw]
  exact done_core_live_dead (w := w) (mid := reset w i) (i := i) (Grown.refl _) h live ok clean
    (congrArg W.f (either_after hj gone).symm) dead guard selected edge
    (by intro p hp; rw [hw] at hp; cases hp)

#print axioms event_either_core
#print axioms AtCore.has
#print axioms AtCore.same
#print axioms core_edge_of
#print axioms pick_core_safe
#print axioms selected_any_core
#print axioms on_core_live_dead
#print axioms done_core_live_dead
end Ku.Event.Revised
