import Ku.EventCore
import Ku.Runs
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
theorem get_set_exists {v u : Val} {way : List Sel} (h : v.get way = .ok u) (x : Val) :
    ∃ v', v.set way x = .ok v' := by
  induction way generalizing v with
  | nil => exact ⟨x,rfl⟩
  | cons s w ih =>
    obtain ⟨z,hz,hg⟩ := Got.bind_ok h
    obtain ⟨z',hw⟩ := ih hg
    cases v <;> cases s <;> try (simp [Val.sel] at hz; done)
    all_goals try (simp [Val.set, hz, hw, bind, Got.bind]; done)
    all_goals
      rename_i t l tag n raw
      by_cases htag : t = tag
      · simp only [Val.sel, htag, ite_true] at hz
        simp [Val.set, Val.sel, htag, hz, hw, bind, Got.bind]
      · cases raw with
        | none => simp [Val.sel, htag] at hz
        | some r => simp [Val.set, htag]

theorem read_write_exists {st : St} {a : Base.At} {u : Val}
    (h : st.read a = .ok u) (x : Val) : ∃ s, st.write a x = .ok s := by
  obtain ⟨b,hb,hu⟩ := Got.bind_ok h
  obtain ⟨v,hv⟩ := get_set_exists hu x
  simp only [St.write, bind, hb, Got.bind, hv]
  exact ⟨_,rfl⟩

theorem nested_write_lasts {st st' : St} {a : Base.At} {x : Val}
    (hw : st.write a x = .ok st') (hn : a.way ≠ []) :
    Lasts st st' := by
  simp only [St.write,bind] at hw
  obtain ⟨b,hb,hw⟩ := Got.bind_ok hw
  obtain ⟨v,hv,hw⟩ := Got.bind_ok hw
  cases hw
  have hobj : st.objs[a.o]? = some b := by
    unfold St.obj at hb
    split at hb
    · split at hb
      · rename_i e _; cases hb; exact e
      · simp at hb
    · simp at hb
  intro i b0 b1 hi hi'
  have hlt := (List.getElem?_eq_some_iff.mp hobj).1
  have hempty : a.way.isEmpty = false := by cases he : a.way <;> simp_all
  dsimp only at hi'
  simp only [hempty, Bool.false_eq_true, ite_false] at hi'
  by_cases h : i = a.o
  · subst i
    rw [hobj] at hi; cases hi
    rw [List.getElem?_set_self hlt] at hi'
    cases hi'
    rfl
  · rw [List.getElem?_set_ne (Ne.symm h), hi] at hi'
    cases hi'
    rfl

/-- A successful read, even of .none at the end of a nested path, makes
the actual nested write succeed without destroying arena objects. -/
theorem nested_write_wr {c : Cx} {g : Call} {ρ : Env} {st : St}
    {a : Base.At} {u x : Val} {q : Loan} {t : Ty}
    (h : st.read a = .ok u) (hn : a.way ≠ [])
    (hm : Mem g.S g.T st) (ht : tyAt g.S.D (g.T a.o).ty a.way = some t)
    (hf : Fits g.S false g.T x t) (way : Way g ρ q false a.o a.way)
    (tab : Tab c g ρ st) (apart : Apart c g ρ q (turns g.S.D t))
    (node : (g.T a.o).node = true → ∀ r ∈ refs x, There st r ∧ Firm g r) :
    ∃ s, st.write a x = .ok s ∧ Wr c g ρ st a x s q t := by
  obtain ⟨s,hs⟩ := read_write_exists h x
  exact ⟨s,hs,⟨hm,hs,nested_write_lasts hs hn,ht,hf,way,tab,apart,node⟩⟩
#print axioms get_set_exists
#print axioms read_write_exists
#print axioms nested_write_lasts
#print axioms nested_write_wr
end Ku.Event
