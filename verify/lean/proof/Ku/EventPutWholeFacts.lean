import Ku.Kept
import Ku.Lend
import Ku.NumLink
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

end Ku.Event.Revised
