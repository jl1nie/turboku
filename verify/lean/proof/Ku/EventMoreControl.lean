import Ku.EventMoreFrame
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- The actual judge's edge construction changes only flags, asked,
vars/free, or numeric facts. It never changes the pending list place. -/
theorem goes_more {c : Cx} {i : Nat} {w : W} {j : Nat} {f : Fact}
    (h : (j,f) ∈ (goes c i w).2) :
    f.more = (judgeAfter c i w).f.more := by
  unfold goes at h
  dsimp only at h
  unfold judgeAfter
  generalize hw : (((does (c.f.evs.getD i default) (c.f.gone.map (·.getD i []))).run c).run
      {w with gone := [], ends := false, now := i} |>.2) = out at h ⊢
  clear hw
  split at h
  · simp at h
  · split at h
    case h_1 =>
      obtain ⟨pair,_,hp⟩ := List.mem_filterMap.mp h
      obtain ⟨k,t⟩ := pair
      dsimp only at hp
      split at hp
      · cases hp
      · simp only [Option.some.injEq,Prod.mk.injEq] at hp
        obtain ⟨_,rfl⟩ := hp
        repeat' (first | rfl | split)
    case h_2 =>
      obtain ⟨pair,_,hp⟩ := List.mem_filterMap.mp h
      obtain ⟨k,t⟩ := pair
      dsimp only at hp
      split at hp
      · split at hp
        · obtain ⟨s,_,he⟩ := Option.map_eq_some_iff.mp hp
          cases he; rfl
        · cases hp; rfl
      · split at hp
        · cases hp
        · obtain ⟨s,_,he⟩ := Option.bind_eq_some_iff.mp hp
          cases he; rfl
    case h_3 =>
      obtain ⟨v,_,e⟩ := List.mem_map.mp h
      cases e
      rfl

/-- Refinement of the original induction interface: only the event
boundary is stronger; the existing local E lemmas still use At. -/
def Form.morePre (M : Form) (k i : Nat) (ρ : Env) (st : St) : Prop :=
  ∃ g, AtMore (M.cx k) g ρ st (M.F k i) ∧ Live M.S g k ρ st (M.dead k i)

def Form.morePost (M : Form) (k i : Nat) (ρ : Env) (st : St) (v : Val) (s : St) : Prop :=
  ∀ g, AtMore (M.cx k) g ρ st (M.F k i) → Live M.S g k ρ st (M.dead k i) → M.Ret k g v s

def MoreEdgeRule (M : Form) (rest : Rest) (k i : Nat) (w : W) (g : Call) (ρ : Env) : Prop :=
  ∀ g' s t f, Grown g g' → (t,f) ∈ (goes (M.cx k) i w).2 →
    AtMore (M.cx k) g' ρ s f → Live M.S g' k ρ s (M.dead k t) →
    Safe (rest (.ev k t ρ) s) fun (v,s') => M.Ret k g v s'

def MoreCleanRule (S : World) (c : Cx) (k : Nat) (rest : Rest) (g : Call) (ρ : Env)
    (st : St) (w : W) (l : List (Nat × Bool)) (d : List Nat) : Prop :=
  AtMore c g ρ st w.f → Live S g k ρ st d → Ok c ((cleanJ l c) w).2 →
  Safe (rest (.vars l ρ) st) fun (_,st') =>
    ∃ g', Grown g g' ∧ AtMore c g' ρ st' ((cleanJ l c) w).2.f ∧ Live S g' k ρ st' d

theorem more_edge_of {M : Form} {rest : Rest} {I : Theorems.Inv} (hI : I.does rest)
    (pre : ∀ k i ρ st, M.morePre k i ρ st → I.Pre (.ev k i ρ) st)
    (post : ∀ k i ρ st v st', I.Post (.ev k i ρ) st v st' → M.morePost k i ρ st v st')
    (flow : EdgeFacts M k i w) : MoreEdgeRule M rest k i w g ρ := by
  intro g' s t f grow hm h live
  obtain ⟨hs,hh⟩ := flow t f hm
  have a := h.has hh hs
  have := hI (.ev k t ρ) s (pre k t ρ s ⟨g',a,live⟩)
  unfold Safe
  split at this <;> simp_all
  exact M.ret grow (post k t ρ s _ _ this g' a live)

theorem MoreCleanRule.of_none {S : World} {c : Cx} {k : Nat} {rest : Rest} {g : Call}
    {ρ : Env} {st : St} {w : W} {l : List (Nat × Bool)} {d : List Nat}
    (clean : CleanRule S c k rest g ρ st w l d)
    (none : ((cleanJ l c) w).2.f.more = Option.none) :
    MoreCleanRule S c k rest g ρ st w l d := by
  intro h live ok
  exact (clean h.toAt live ok).map fun (_,s) ⟨g',hg,ha,hl⟩ => ⟨g',hg,AtMore.no_more ha none,hl⟩

theorem on_more_live_dead {M : Form} {rest : Rest} {k i : Nat} {e : Ev} {g g' : Call}
    {ρ : Env} {st : St} {w : W} {d : List Nat}
    (grow : Grown g g') (h : AtMore (M.cx k) g' ρ st (judgeAfter (M.cx k) i w).f)
    (live : Live M.S g' k ρ st d) (dead : DeadEdges M k e d)
    (guard : GuardRule (M.cx k) ρ e (judgeAfter (M.cx k) i w).f)
    (selected : SelectedRule (M.cx k) i w ρ e)
    (edge : MoreEdgeRule M rest k i w g ρ) (notTag : ∀ p, e.what ≠ .tag p) :
    Safe (onE rest k e st ρ) fun (v,s) => M.Ret k g v s := by
  rw [on_pick notTag]
  refine Safe.bind (pick_safe h.toAt guard) fun (j,s) hp hs => ?_
  cases ht : e.to[j]? with
  | none => simp [goE,ht,Safe]
  | some t =>
    simp only [goE,ht]
    obtain ⟨f,hm,hf⟩ := selected g' st j s t h.toAt live.settled hp ht
    have more : More g' ρ s f := by
      intro p hfp
      exact h.more.same hs p ((goes_more hm).symm.trans hfp)
    exact edge g' s t f grow hm ⟨hf,more⟩ ((live.same hs).weaken (dead t (List.mem_of_getElem? ht)))

theorem done_more_live_dead {M : Form} {rest : Rest} {k i : Nat} {e : Ev} {g g' : Call}
    {ρ : Env} {st : St} {w mid : W} {d : List Nat}
    (grow : Grown g g') (h : AtMore (M.cx k) g' ρ st mid.f) (live : Live M.S g' k ρ st d)
    (ok : Ok (M.cx k) ((cleanJ e.gone (M.cx k)) mid).2)
    (clean : MoreCleanRule M.S (M.cx k) k rest g' ρ st mid e.gone d)
    (after : ((cleanJ e.gone (M.cx k)) mid).2.f = (judgeAfter (M.cx k) i w).f)
    (dead : DeadEdges M k e d)
    (guard : GuardRule (M.cx k) ρ e (judgeAfter (M.cx k) i w).f)
    (selected : SelectedRule (M.cx k) i w ρ e)
    (edge : MoreEdgeRule M rest k i w g ρ) (notTag : ∀ p, e.what ≠ .tag p) :
    Safe (doneE rest k e st ρ) fun (v,s) => M.Ret k g v s := by
  unfold doneE
  exact Safe.bind (clean h live ok) fun (_,s) _ ⟨g'',gr,h',hl⟩ =>
    on_more_live_dead (grow.trans gr) (after ▸ h') hl dead guard selected edge notTag

#print axioms goes_more
#print axioms more_edge_of
#print axioms MoreCleanRule.of_none
#print axioms on_more_live_dead
#print axioms done_more_live_dead
end Ku.Event.Revised
