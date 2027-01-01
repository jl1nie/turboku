import Ku.FirstSet

/-! # A value is taken out of a variable of this call -/
namespace Ku.First
open Ku Ku.Base Ku.Judge Ku.Cover Ku.Event Ku.Event.Revised
set_option autoImplicit false

section
variable {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St} {d : List Nat} {x o : Nat}

/-- Nothing leads to a variable of this call, but by its own name: what leads somewhere from outside leads to what was there before. -/
theorem lone_of (ht : TypCore c g ρ st) (live : Live S g k ρ st d) (mine : g.mine x = true) (ho : ρ.lookup x = some o) : Lone g ρ x o := by
  have start : g.start ≤ o := by have := live.locals x o ho; rwa [mine] at this
  have high : g.globs ≤ o := Nat.le_trans live.globals_le start
  have text := (live.fine.env x o ho).2.2
  have node := (ht.vars x o ho).2
  have firm : ∀ r, Firm g r → r.o ≠ o := by
    rintro r ⟨h | h | h,_⟩ rfl
    · omega
    · rw [text] at h; cases h
    · rw [node] at h; cases h
  refine ⟨ho,fun h => absurd start (Nat.not_le.mpr h),fun z hz => live.injective z x o hz ho,?_,firm⟩
  intro l r _ hf e
  cases l with
  | var z => rw [live.injective z x o (e ▸ hf.1) ho]
  | glob n => obtain ⟨h1,h2,_⟩ := hf; omega
  | text => have := hf.1; rw [e,text] at this; cases this
  | out x d =>
    rcases hf with h | ⟨_,_,_,_,h⟩
    · have := live.outs_before _ _ _ h; omega
    · exact (firm r h e).elim
  | node => have := hf.1; rw [e,node] at this; cases this
  | raw => exact hf.elim

theorem bland_none : Bland g st .none := ⟨by simp [refs],rfl⟩

/-- What is computed for it. -/
def moveFit (c : Cx) (w : W) (x : Nat) : Bool :=
  let h := hand x c w
  c.f.mine.getD x true && !arenaTy c.D (handTy c x) && h.1.v.loans.all (fun l => l.loc != .var x) && marksFit (some x) true w.f h.2.f &&
    h.2.f.nums.has w.f.nums

theorem move_rule {w : W} (ha : AtCore c g ρ st w.f) (live : Live S g k ρ st d) (fit : moveFit c w x = true) : HandMoveRule c g ρ st w x := by
  simp only [moveFit,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,bne_iff_ne,ne_eq,decide_eq_true_eq,List.isEmpty_iff] at fit
  obtain ⟨⟨⟨⟨mine,arena⟩,off⟩,marks⟩,nums⟩ := fit
  have noA : ∀ o, ρ.lookup x = some o → NoArenaAt st o := fun o ho => live.no_arena ho (by rw [ha.typ.D,(ha.typ.vars x o ho).1]; exact arena)
  refine ⟨fun o ho => lone_of ha.typ live ((ha.typ.mine x).trans mine) ho,noA,off,fun o s ho hw => ?_⟩
  exact set_aside (pu := true) (val_write bland_none (live.local_bound ho) (noA o ho) live.injective Same.rfl_ ho hw) ha.cov (fun _ => by simp [Pure,refs]) marks (.inl ⟨⟨by simp,by simp⟩,nums⟩)

/-! ## A text is made -/

theorem text_calmer (live : Live S g k ρ st d) (n : Nat) : Calmer g (textG g n) ρ ρ st st none false ∧ Calmer g (textG g n) ρ ρ st (textSt st n) none false := by
  have fwd : ∀ (i : Nat) (b : Obj), (textSt st n).objs[i]? = some b → st.objs[i]? = some b ∨ (i = st.objs.length ∧ b = {val := .tup (List.replicate n .junk)}) := by
    intro i b hb
    simp only [textSt,newSt] at hb
    rw [List.getElem?_append] at hb
    split at hb
    · exact .inl hb
    · rename_i h
      cases e : i - st.objs.length with
      | zero => rw [e] at hb; exact .inr ⟨by omega,by simpa using hb.symm⟩
      | succ m => rw [e] at hb; simp at hb
  have plain : Bland g st (.tup (List.replicate n .junk)) := by
    have h1 : ∀ n, refsL (List.replicate n .junk) = [] := by intro n; induction n with | zero => rfl | succ n ih => simp [List.replicate_succ,refsL,refs,ih]
    have h2 : ∀ n, noMarks (List.replicate n .junk) = true := by intro n; induction n with | zero => rfl | succ n ih => simp [List.replicate_succ,noMarks,noMark,ih]
    exact ⟨by simp [refs,h1],by simp [noMark,h2]⟩
  refine ⟨⟨rfl,fun l v ht hl => .inr ⟨?_,fun _ e => by cases e⟩,fun i b a hb ha => ⟨b,hb,ha⟩⟩,⟨rfl,fun l v ht hl => ?_,fun i b a hb ha => ?_⟩⟩
  · cases l <;> first | exact hl | exact absurd rfl ht
  · have old : ∀ {l v}, Lies g ρ st l v → (Bland g st v ∧ ∀ y, nameOf l = some y → none = some y ∧ (false = true → Pure st v)) ∨ (Lies g ρ st l v ∧ ∀ y, none = some y → l ≠ .var y) :=
      fun h => .inr ⟨h,fun _ e => by cases e⟩
    cases l with
    | out y e =>
      obtain ⟨j,b,hj,hb,hli,hg⟩ := hl
      rcases fwd _ b hb with h | ⟨_,rfl⟩
      · exact old ⟨j,b,hj,h,hli,hg⟩
      · exact .inl ⟨plain.get hg,fun _ e => by cases e⟩
    | node =>
      obtain ⟨i,b,⟨b1,hb1,ha⟩,hb,hli,rfl⟩ := hl
      rw [hb] at hb1; cases hb1
      rcases fwd _ b hb with h | ⟨_,rfl⟩
      · exact old ⟨i,b,⟨b,h,ha⟩,h,hli,rfl⟩
      · cases ha
    | text => exact absurd rfl ht
    | raw => obtain ⟨_,_,hi,_⟩ := hl; exact hi.elim
    | var y =>
      obtain ⟨i,b,hi,hb,hli,rfl⟩ := hl
      rcases fwd i b hb with h | ⟨e,_⟩
      · exact old ⟨i,b,hi,h,hli,rfl⟩
      · have := live.var_bound (show ρ.lookup y = some i from hi); omega
    | glob m =>
      obtain ⟨i,b,⟨rfl,hi⟩,hb,hli,rfl⟩ := hl
      rcases fwd i b hb with h | ⟨e,_⟩
      · exact old ⟨i,b,⟨rfl,hi⟩,h,hli,rfl⟩
      · have := live.glob_bound; have hi : i < g.globs := hi; omega
  · rcases fwd i b hb with h | ⟨_,rfl⟩
    · exact ⟨b,h,ha⟩
    · cases ha

theorem text_var (live : Live S g k ρ st d) {n y : Nat} {v : Val} (h : (textSt st n).var ρ y = .ok v) : st.var ρ y = .ok v := by
  obtain ⟨i,b,hi,hb,hli,rfl⟩ := Ku.Cover.var_ok _ _ h
  simp only [textSt,newSt] at hb
  rw [List.getElem?_append] at hb
  split at hb
  · exact var_of hi hb hli
  · have := live.var_bound hi; omega

theorem text_asides {f : Fact} (ha : AtCore c g ρ st f) (live : Live S g k ρ st d) (plain : plainMarks f = true) (n : Nat) :
    Aside (textG g n) ρ st f ∧ Aside (textG g n) ρ (textSt st n) f := by
  obtain ⟨ν,h1,h2⟩ := ha.cov.nums
  obtain ⟨c1,c2⟩ := text_calmer live n
  exact ⟨⟨marks_calmer c1 ha.cov (marksFit_same plain),ν,h1,h2⟩,⟨marks_calmer c2 ha.cov (marksFit_same plain),ν,
    ⟨fun y m hv => h1.1 y m (text_var live hv),fun y o w wr i m b node hv => h1.2 y o w wr i m b node (text_var live hv)⟩,h2⟩⟩

end
end Ku.First
