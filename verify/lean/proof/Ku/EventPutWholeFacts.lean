import Ku.EventPutElemLive
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def NumOnly (f f' : Fact) : Prop := f' = {f with nums := f'.nums}

theorem NumOnly.refl (f : Fact) : NumOnly f f := by cases f; rfl
theorem NumOnly.trans {f g h : Fact} (a : NumOnly f g) (b : NumOnly g h) : NumOnly f h := by
  unfold NumOnly at *
  rw [b,a]

theorem nums_only {c : Cx} {w : W} {m : Num.State → Num.State} :
    NumOnly w.f (nums m c w).2.f := by
  unfold nums
  change NumOnly w.f ((if c.nums then upd fun f => {f with nums := m f.nums} else pure ()) c w).2.f
  split
  · rfl
  · exact NumOnly.refl _

theorem counts_only {c : Cx} {w : W} {was : Num.State} {x : Nat} {e : NumE} :
    NumOnly w.f (counts was x e c w).2.f := by
  unfold counts
  simp only [Ku.Judge.ty,bind,ReaderT.bind,StateT.bind,read,readThe,MonadReaderOf.read,
    ReaderT.read,pure,ReaderT.pure,StateT.pure]
  generalize h : (c.f.types.getD x .void) = t
  cases t <;> first | exact nums_only | exact NumOnly.refl _

theorem used_only {c : Cx} {w : W} {x : Nat} :
    NumOnly w.f (used x c w).2.f := by
  unfold used
  change NumOnly w.f ((if x ≥ c.f.names.size then nums (·.lose x) else pure ()) c w).2.f
  split
  · exact nums_only
  · exact NumOnly.refl _

theorem countsAs_only {c : Cx} {w : W} {was : Num.State} {x y : Nat} :
    NumOnly w.f (countsAs was x y c w).2.f := by
  unfold countsAs
  simp only [Ku.Judge.ty,bind,ReaderT.bind,StateT.bind,read,readThe,MonadReaderOf.read,
    ReaderT.read,pure,ReaderT.pure,StateT.pure]
  generalize hx : c.f.types.getD x .void = tx
  generalize hy : c.f.types.getD y .void = ty
  cases tx
  all_goals try
    (simp only [Ty.int,Bool.false_and,Bool.true_and,Bool.false_eq_true,ite_false]
     first | exact used_only | (split <;> first | exact used_only | exact NumOnly.trans counts_only used_only))
  all_goals cases ty <;> simp only [Ty.int,Bool.false_and,Bool.true_and,Bool.false_eq_true,ite_false] <;> first | exact used_only | exact NumOnly.trans counts_only used_only

def sayFact (c : Cx) (f : Fact) (x : Nat) (n : Option Int) : Fact :=
  {f with flags := match n with
    | none => f.flags.filter (·.1 != x)
    | some 0 => (x,none) :: f.flags.filter (·.1 != x)
    | some _ => (x,some ((List.range c.f.names.size).filter fun y => (f.vs.getD y {}).has == .full)) :: f.flags.filter (·.1 != x)}

theorem says_fact {c : Cx} {w : W} {y : Nat} {n : Option Int} :
    (says y n c w).2.f = sayFact c w.f y n := rfl

theorem says_at {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact} {y : Nat} {n : Option Int}
    (h : At c g ρ st f) (known : ∀ z, n = some z → st.var ρ y = .ok (.int z)) :
    At c g ρ st (sayFact c f y n) := by
  refine ⟨{h.cov with flags := ?_},h.typ,h.tab⟩
  intro x l hm
  unfold sayFact at hm
  cases n with
  | none => exact h.cov.flags x l (List.mem_filter.mp hm).1
  | some z =>
    have hv := known z rfl
    by_cases zero : z = 0
    · subst z
      simp only at hm
      rcases List.mem_cons.mp hm with he | he
      · cases he
        intro v he
        rw [hv] at he
        cases he; exact .inr rfl
      · exact h.cov.flags x l (List.mem_filter.mp he).1
    · have eq : (match some z with
          | none => f.flags.filter (·.1 != y)
          | some 0 => (y,none) :: f.flags.filter (·.1 != y)
          | some _ => (y,some ((List.range c.f.names.size).filter fun x => (f.vs.getD x {}).has == .full)) :: f.flags.filter (·.1 != y)) =
          (y,some ((List.range c.f.names.size).filter fun x => (f.vs.getD x {}).has == .full)) :: f.flags.filter (·.1 != y) := by
        cases z with
        | ofNat n => cases n <;> simp_all
        | negSucc n => rfl
      rw [eq] at hm
      rcases List.mem_cons.mp hm with he | he
      · cases he
        intro n' hn _ x hx
        have full : (f.vs.getD x {}).has = .full := by simpa using (List.mem_filter.mp hx).2
        obtain ⟨o,b,ho,hb,hl⟩ := h.cov.there x full
        have hv' : st.var ρ x = .ok b.val := by simp [St.var,Env.obj,ho,St.read,St.obj,hb,hl,bind,Got.bind,Val.get]
        exact ⟨b.val,hv',(h.cov.vars x o b ho hb hl).full full⟩
      · exact h.cov.flags x l (List.mem_filter.mp he).1

#print axioms countsAs_only
#print axioms says_fact
#print axioms says_at
end Ku.Event.Revised
