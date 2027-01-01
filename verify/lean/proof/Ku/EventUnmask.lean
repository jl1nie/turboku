import Ku.EventMask
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- On filling the root, its reachable nodes are covered by the
new value's reference proofs. -/
theorem filled_there {st : St} {o born : Nat} {v : Val}
    (read : st.read {o := o} = .ok v) (full : v ≠ .none)
    (children : ∀ r ∈ refs v, There st r) :
    There st ⟨o,[],true,none,born,true⟩ := by
  obtain ⟨b,hb,_,hv⟩ := read_get read
  change Got.ok b.val = .ok v at hv
  cases hv
  intro k reach
  have hh : ∀ l, Reach st ⟨o,[],true,none,born,true⟩ l →
      l = ⟨o,[],true,none,born,true⟩ ∨ ∃ r ∈ refs b.val, Reach st r l := by
    intro l h
    induction h with
    | here => exact .inl rfl
    | on prev obj arena mem ih =>
      rcases ih with e | ⟨r,hr,reach⟩
      · rw [e] at obj
        rw [hb] at obj
        cases obj
        exact .inr ⟨_,mem,.here⟩
      · exact .inr ⟨r,hr,.on reach obj arena mem⟩
  rcases hh k reach with e | ⟨r,hr,h⟩
  · subst k
    exact ⟨b.val,read,full,fun _ _ h => by cases h⟩
  · exact children r hr k h

theorem root_tells {g : Call} {ρ : Env} {o born : Nat}
    (node : (g.T o).node = true) :
    Tells g ρ (loan .node true) ⟨o,[],true,none,born,true⟩ := by
  have plain : Plain g.S.D (g.T o).ty ⟨o,[],true,none,born,true⟩ := by
    intro e h
    rcases h with rfl | ⟨h,_⟩
    · rfl
    · cases h
  refine ⟨?_,by simp [loan,insides],by simp [loan,insides]⟩
  refine ⟨⟨o,[],true,none,born,true⟩,(g.T o).ty,[],⟨node,plain⟩,rfl,rfl,?_,?_,?_⟩
  · intro h; cases h
  · exact ⟨_,rfl,rfl⟩
  · change [] = endOf g.S.D false (g.T o).ty
    cases (g.T o).ty <;> rfl

theorem filled_handle_val {g : Call} {ρ : Env} {st : St} {o born : Nat} {A : VF}
    (node : (g.T o).node = true) (has : A.has = .full)
    (loan_mem : loan .node true ∈ A.loans)
    (there : There st ⟨o,[],true,none,born,true⟩) :
    Val' g ρ st (.ref o [] true none born true) A := by
  have hr := root_tells (ρ := ρ) (born := born) node
  have rs : refs (.ref o [] true none born true) = [⟨o,[],true,none,born,true⟩] := refs_ref (by simp)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro e; rw [has] at e; cases e
  · intro _ e; cases e
  · intro _ r h; rw [rs] at h; cases List.mem_singleton.mp h
    exact ⟨_,loan_mem,hr⟩
  · intro k h; cases h
  · intro _ r h; rw [rs] at h; cases List.mem_singleton.mp h
    exact ⟨_,loan_mem,hr,fun _ => there⟩

theorem unmask_filled {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact} {x o born : Nat} {v : Val}
    (h : At c g ρ st (mask x f))
    (handle : st.var ρ x = .ok (.ref o [] true none born true))
    (node : (g.T o).node = true)
    (has : (f.vs.getD x {}).has = .full)
    (loan_mem : loan .node true ∈ (f.vs.getD x {}).loans)
    (read : st.read {o := o} = .ok v) (full : v ≠ .none)
    (children : ∀ r ∈ refs v, There st r) : At c g ρ st f := by
  have here := filled_there (born := born) read full children
  have val := filled_handle_val (ρ := ρ) node has loan_mem here
  obtain ⟨dest,b,hd,hb,hl,hv⟩ := var_ok ρ st handle
  refine unmask_at h (fun _ => ⟨dest,b,hd,hb,hl⟩) ?_
  intro dest' b' hd' hb' hl'
  rw [hd] at hd'; cases hd'
  rw [hb] at hb'; cases hb'
  rw [← hv]; exact val

#print axioms filled_there
#print axioms root_tells
#print axioms filled_handle_val
#print axioms unmask_filled
end Ku.Event.Revised
