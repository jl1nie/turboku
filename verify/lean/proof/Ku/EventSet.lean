import Ku.EventHand
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem whole_write_lasts {st st' : St} {o : Nat} {x : Val}
    (hw : st.write { o := o } x = .ok st') (hn : NoArenaAt st o) :
    Lasts st st' := by
  unfold St.write at hw
  simp only [bind] at hw
  obtain ⟨b,hb,hw⟩ := Got.bind_ok hw
  obtain ⟨v,hv,hw⟩ := Got.bind_ok hw
  cases hw
  have hobj : st.objs[o]? = some b := by
    unfold St.obj at hb
    split at hb
    · split at hb
      · rename_i e _; cases hb; exact e
      · simp at hb
    · simp at hb
  intro i b0 b1 hi hi'
  have hn0 := hn i b0 hi
  have hlt := (List.getElem?_eq_some_iff.mp hobj).1
  dsimp only at hi'
  simp only [List.isEmpty_nil, ite_true, List.getElem?_map] at hi'
  by_cases h : i = o
  · subst i
    rw [hobj] at hi; cases hi
    rw [List.getElem?_set_self hlt] at hi'
    simp only [Option.map_some, hn0, Bool.false_eq_true, ite_false, Option.some.injEq] at hi'
    cases hi'
    rfl
  · rw [List.getElem?_set_ne (Ne.symm h), hi] at hi'
    simp only [Option.map_some, hn0, Bool.false_eq_true, ite_false, Option.some.injEq] at hi'
    cases hi'
    rfl

theorem variable_way {g : Call} {ρ : Env} {x o : Nat}
    (hl : ρ.lookup x = some o) : Way g ρ {loc := .var x} false o [] := by
  refine ⟨⟨o,[],false,none,0,false⟩,(g.T o).ty,[],⟨hl,rfl,rfl⟩,rfl,rfl,
    by simp,⟨_,rfl,rfl⟩,?_⟩
  show [] = endOf g.S.D false (g.T o).ty
  cases (g.T o).ty <;> simp [endOf]

theorem write_root_read {st s : St} {o : Nat} {v : Val}
    (hw : st.write {o := o} v = .ok s) (lasts : Lasts st s)
    (hb : ∃ b, st.objs[o]? = some b ∧ b.live = true) :
    s.read {o := o} = .ok v := by
  obtain ⟨b,hb,hl⟩ := hb
  obtain ⟨b',hb',_,h⟩ := (write_objs hw).2 o b hb
  have h' := lasts o b b' hb hb'
  rcases h with ⟨h,_⟩ | ⟨_,_,hset⟩
  · exact (h rfl).elim
  · simp only [Val.set,Base.Got.ok.injEq] at hset
    simp [St.read,St.obj,hb',h'.trans hl,hset,bind,Got.bind,Val.get]

end Ku.Event
