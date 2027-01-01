import Ku.EventLiveControl
import Ku.EventEndFrame
import Ku.EventSettled
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- The existing E end evidence excludes aliasing with any other variable,
so killing an ended variable cannot kill a differently named live slot. -/
theorem EndRules.names {c : Cx} {g : Call} {ρ : Env} {l : List Nat} {st : St} {w : W}
    (h : EndRules c g ρ l st w) :
    ∀ x ∈ l, ∀ o, ρ.lookup x = some o → ∀ y, ρ.lookup y = some o → y = x := by
  induction l generalizing st w with
  | nil => simp
  | cons x l ih =>
    intro z hz o ho y hy
    rcases List.mem_cons.mp hz with eq | hm
    · subst z
      exact (h.1.present o ho).1.vars y hy
    · exact ih h.2 z hm o ho y hy

theorem Fine.ends {g : Call} {k : Nat} {ρ : Env} {st : St} {l : List Nat}
    (h : Fine g.S g.T k ρ st) : Fine g.S g.T k ρ (ρ.ends st l) := by
  have hs := ends_same_kill st ρ l
  refine ⟨⟨?_,h.mem.first,h.mem.plain,?_,?_,?_⟩,h.env,h.glob,?_⟩
  · rw [hs.objs]; simp [endKill,St.kill,h.mem.size]
  · intro o b hb
    obtain ⟨u,hu,_,hv,_⟩ := ends_back hb
    rw [hv]; exact h.mem.fits o u hu
  · intro o b hb
    obtain ⟨u,hu,ha,_,_⟩ := ends_back hb
    rw [ha]; exact h.mem.node o u hu
  · intro o b hb ht
    obtain ⟨u,hu,_,_,_⟩ := ends_back hb
    exact h.mem.text o u hu ht
  · rw [hs.asked]; exact h.ask

theorem Live.ends {S : World} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {l d : List Nat} (h : Live S g k ρ st d) :
    Live S g k ρ (ρ.ends st l) (d ++ l) := by
  have hs := ends_same_kill st ρ l
  refine ⟨{h.toLiveBase with fine := Fine.ends h.fine,asked_shape := ?_, real := (ends_small st ρ l).trans h.real, settled := Settled.ends h.settled l, arenas := (h.arenas.kill _).same hs},h.injective,?_⟩
  · intro p a hp; rw [hs.asked] at hp; exact h.asked_shape p a hp
  · intro x o mine hx ho
    have hd : x ∉ d := fun hm => hx (List.mem_append_left _ hm)
    have hl : x ∉ l := fun hm => hx (List.mem_append_right _ hm)
    obtain ⟨b,hb,bl⟩ := h.alive x o mine hd ho
    refine ⟨b,?_,bl⟩
    rw [ends_keep]
    · exact hb
    · intro hm
      obtain ⟨z,hz,hz'⟩ := List.mem_filterMap.mp hm
      have mz : g.mine z = true := by
        cases e : g.mine z
        · have h1 := h.toLiveBase.mine_after ho mine
          have h2 := h.locals z o hz'
          simp [e] at h2
          omega
        · rfl
      exact hl ((h.inj z x o mz mine hz' ho) ▸ hz)

/-- End adds exactly the ended names to the local may-dead set. -/
theorem event_end_live {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {M : Form} {g : Call} {w : W} {l : List Nat}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .end_ l) (hj : ((M.cx k).f.evs.getD i default).what = .end_ l)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : At (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (ok : Ok (M.cx k) ((cleanJ e.gone (M.cx k)) (reset w i)).2)
    (okEnd : Ok (M.cx k) (judgeAfter (M.cx k) i w))
    (clean : CleanRule M.S (M.cx k) k rest g ρ st (reset w i) e.gone (M.dead k i))
    (rules : ∀ g' s, Grown g g' → At (M.cx k) g' ρ s ((cleanJ e.gone (M.cx k)) (reset w i)).2.f →
      EndRules (M.cx k) g' ρ l s ((cleanJ e.gone (M.cx k)) (reset w i)).2)
    (local_ : ∀ g', Grown g g' → EndLocal g' ρ l)
    (dead : DeadEdges M k e (M.dead k i ++ l))
    (guard : GuardRule (M.cx k) ρ e (judgeAfter (M.cx k) i w).f)
    (selected : SelectedRule (M.cx k) i w ρ e)
    (edge : EdgeRule M rest k i w g ρ) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [end_machine hf he (Or.inl hw)]
  refine Safe.bind (clean h live ok) fun (_,s) _ ⟨g',hg,ha,hl⟩ => ?_
  have eq := (end_after (e := e) (w := w) hj gone).trans (endsJ_fact (M.cx k) (reset w i) l e.gone)
  have hr := rules g' s hg ha
  have hh := ends_at ha (eq ▸ okEnd) hr (local_ g' hg)
  exact on_live_dead hg (congrArg W.f eq.symm ▸ hh) (hl.ends (l := l)) dead guard selected edge
    (by intro p hp; rw [hw] at hp; cases hp)

#print axioms EndRules.names
#print axioms Fine.ends
#print axioms Live.ends
#print axioms event_end_live
end Ku.Event.Revised
