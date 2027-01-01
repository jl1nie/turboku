import Ku.EventJoin
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- The selector preserves the whole state invariant; I only enlarges the
may-dead set at the actual successor (not an arbitrary post-state). -/
theorem on_live_dead {M : Form} {rest : Rest} {k i : Nat} {e : Ev} {g g' : Call}
    {ρ : Env} {st : St} {w : W} {d : List Nat}
    (grow : Grown g g') (h : At (M.cx k) g' ρ st (judgeAfter (M.cx k) i w).f)
    (live : Live M.S g' k ρ st d) (dead : DeadEdges M k e d)
    (guard : GuardRule (M.cx k) ρ e (judgeAfter (M.cx k) i w).f)
    (selected : SelectedRule (M.cx k) i w ρ e)
    (edge : EdgeRule M rest k i w g ρ) (notTag : ∀ p, e.what ≠ .tag p) :
    Safe (onE rest k e st ρ) fun (v,s) => M.Ret k g v s := by
  rw [on_pick notTag]
  refine Safe.bind (pick_safe h guard) fun (j,s) hp hs => ?_
  cases ht : e.to[j]? with
  | none => simp [goE,ht,Safe]
  | some t =>
    simp only [goE,ht]
    obtain ⟨f,hm,hf⟩ := selected g' st j s t h live.settled hp ht
    exact edge g' s t f grow hm hf ((live.same hs).weaken (dead t (List.mem_of_getElem? ht)))

theorem done_live_dead {M : Form} {rest : Rest} {k i : Nat} {e : Ev} {g g' : Call}
    {ρ : Env} {st : St} {w mid : W} {d : List Nat}
    (grow : Grown g g') (h : At (M.cx k) g' ρ st mid.f) (live : Live M.S g' k ρ st d)
    (ok : Ok (M.cx k) ((cleanJ e.gone (M.cx k)) mid).2)
    (clean : CleanRule M.S (M.cx k) k rest g' ρ st mid e.gone d)
    (after : ((cleanJ e.gone (M.cx k)) mid).2.f = (judgeAfter (M.cx k) i w).f)
    (dead : DeadEdges M k e d)
    (guard : GuardRule (M.cx k) ρ e (judgeAfter (M.cx k) i w).f)
    (selected : SelectedRule (M.cx k) i w ρ e)
    (edge : EdgeRule M rest k i w g ρ) (notTag : ∀ p, e.what ≠ .tag p) :
    Safe (doneE rest k e st ρ) fun (v,s) => M.Ret k g v s := by
  unfold doneE
  exact Safe.bind (clean h live ok) fun (_,s) _ ⟨g'',gr,h',hl⟩ =>
    on_live_dead (grow.trans gr) (after ▸ h') hl dead guard selected edge notTag

theorem event_join_live {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {M : Form} {g : Call} {w : W}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .join) (hj : ((M.cx k).f.evs.getD i default).what = .join)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : At (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (ok : Ok (M.cx k) ((cleanJ e.gone (M.cx k)) (reset w i)).2)
    (clean : CleanRule M.S (M.cx k) k rest g ρ st (reset w i) e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : GuardRule (M.cx k) ρ e (judgeAfter (M.cx k) i w).f)
    (selected : SelectedRule (M.cx k) i w ρ e)
    (edge : EdgeRule M rest k i w g ρ) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [step_ev hf he]
  simp only [evE,hw]
  exact done_live_dead (w := w) (mid := reset w i) (i := i) (Grown.refl _) h live ok clean (congrArg W.f (join_after hj gone).symm)
    dead guard selected edge (by intro p hp; rw [hw] at hp; cases hp)

#print axioms on_live_dead
#print axioms done_live_dead
#print axioms event_join_live
end Ku.Event.Revised
