import Ku.EventMore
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

def MoreEdgeRule (M : Form) (rest : Rest) (k i : Nat) (w : W) (g : Call) (ρ : Env) : Prop :=
  ∀ g' s t f, Grown g g' → (t,f) ∈ (goes (M.cx k) i w).2 →
    AtMore (M.cx k) g' ρ s f → Live M.S g' k ρ s (M.dead k t) →
    Safe (rest (.ev k t ρ) s) fun (v,s') => M.Ret k g v s'

def MoreCleanRule (S : World) (c : Cx) (k : Nat) (rest : Rest) (g : Call) (ρ : Env)
    (st : St) (w : W) (l : List (Nat × Bool)) (d : List Nat) : Prop :=
  AtMore c g ρ st w.f → Live S g k ρ st d → Ok c ((cleanJ l c) w).2 →
  Safe (rest (.vars l ρ) st) fun (_,st') =>
    ∃ g', Grown g g' ∧ AtMore c g' ρ st' ((cleanJ l c) w).2.f ∧ Live S g' k ρ st' d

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

end Ku.Event.Revised
