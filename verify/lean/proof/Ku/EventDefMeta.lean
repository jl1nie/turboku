import Ku.EventDefJudge
import Ku.EventDefMake
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def defIntCheck (x : Nat) (p : Part) : J Bool :=
  match p with | .take p _ => do return (deref (← ty x)).isSome && (← find p).ty.int | _ => return false

theorem defIntCheck_false {c : Cx} {x : Nat} {f : Fact} {p : Part}
    (noPtr : deref (c.f.types.getD x .void) = none) :
    Tri c (fun w => w.f = f) (defIntCheck x p) fun b w => w.f = f ∧ b = false := by
  cases p <;> try exact tri_pure (fun _ h => ⟨h,rfl⟩)
  unfold defIntCheck ty
  refine by_read ?_
  simp only [noPtr,Option.isSome_none,Bool.false_and]
  exact tri_bind (find_f (c := c) (f := f)) fun _ => tri_pure fun _ h => ⟨h,rfl⟩

theorem defIntList_false {c : Cx} {x : Nat} {f : Fact} {ps : List Part}
    (noPtr : deref (c.f.types.getD x .void) = none) :
    Tri c (fun w => w.f = f) (ps.anyM (defIntCheck x)) fun b w => w.f = f ∧ b = false := by
  induction ps with
  | nil => exact tri_pure fun _ h => ⟨h,rfl⟩
  | cons p ps ih =>
    simp only [List.anyM_cons]
    refine tri_bind (defIntCheck_false noPtr) fun b => ?_
    cases b
    · exact ih.pre fun _ h => h.1
    · exact tri_pure fun _ h => (Bool.noConfusion h.2)

theorem defMetadata_merge {c : Cx} {x : Nat} {f : Fact} {ps : List Part} {gs : List Judge.Got} {all : List Nat}
    (noPtr : deref (c.f.types.getD x .void) = none) :
    Tri c (fun w => w.f = f) (defMetadata x ps gs all) fun G w => w.f = f ∧ G = mergedGot gs all := by
  unfold defMetadata ty
  refine by_read ?_
  simp only [noPtr,Option.isSome_none,Bool.false_and]
  refine tri_bind (defIntList_false (ps := ps) noPtr) fun b => ?_
  cases b
  · exact tri_pure fun _ h => ⟨h.1,rfl⟩
  · exact tri_pure fun _ h => (Bool.noConfusion h.2)

theorem defPrepare_run (c : Cx) (x : Nat) (extra : Bool) (ps : List Part) (w : W) :
    let mid := defPartsJ extra (defPtr c x) ps c w
    defPrepare c x extra ps c w = defMetadata x ps mid.1 (mid.2.f.marks.map (·.var)) c mid.2 := by
  unfold defPrepare
  simp only [bind,ReaderT.bind,StateT.bind,allMarks,get,getThe,MonadStateOf.get,StateT.get,
    pure,ReaderT.pure,StateT.pure,liftM,monadLift,MonadLift.monadLift]
  generalize defPartsJ extra (defPtr c x) ps c w = z
  cases z; rfl

theorem defPrepare_merge {c : Cx} {x : Nat} {extra : Bool} {ps : List Part} {w : W}
    (noPtr : deref (c.f.types.getD x .void) = none) (ok : Ok c (defPrepare c x extra ps c w).2) :
    let mid := defPartsJ extra (defPtr c x) ps c w
    (defPrepare c x extra ps c w).2.f = mid.2.f ∧
      (defPrepare c x extra ps c w).1 = mergedGot mid.1 (mid.2.f.marks.map (·.var)) := by
  simp only [defPrepare_run] at ok ⊢
  exact (defMetadata_merge noPtr).spec _ rfl ok

theorem defTail_nonSame {c : Cx} {x : Nat} {how : Make} {ps : List Part} {w : W} {known : Num.State}
    (ns : how ≠ .same) : (defTail c x how ps known c w).2 = newDefTail c x w := by
  cases how <;> try contradiction
  all_goals unfold defTail newDefTail
  all_goals by_cases h : x < c.f.names.size <;> simp only [h,ite_true,ite_false] <;> rfl

theorem defTail_at {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {x : Nat} {how : Make} {ps : List Part} {known : Num.State}
    (ns : how ≠ .same) (h : At c g ρ st w.f) : At c g ρ st (defTail c x how ps known c w).2.f := by
  rw [defTail_nonSame ns,new_tail_fact]
  split
  · exact ⟨{h.cov with flags := fun y v hv => h.cov.flags y v (List.mem_filter.mp hv).1},h.typ,h.tab⟩
  · exact ⟨{h.cov with},h.typ,h.tab⟩

theorem def_ordinary_after {c : Cx} {i : Nat} {w : W} {e : Ev} {x : Nat} {how : Make} {ps : List Part}
    (hj : (c.f.evs.getD i default).what = .def_ x how ps)
    (ordinary : defOrdinary how) (gone : c.f.gone.map (·.getD i []) = some e.gone) :
    let extra := (c.f.evs.getD i default).extra
    let p := defPrepare c x extra ps c (reset w i)
    judgeAfter c i w = (cleanJ e.gone c (defTail c x how ps w.f.nums c (gets x p.1 c p.2).2).2).2 := by
  unfold judgeAfter reset
  rw [gone,def_ordinary_does hj ordinary,def_ordinary_parts,def_ordinary_split]
  simp only [ReaderT.run,StateT.run,bind,ReaderT.bind,StateT.bind,read,readThe,MonadReaderOf.read,ReaderT.read,
    get,getThe,MonadStateOf.get,StateT.get,liftM,monadLift,MonadLift.monadLift,pure,ReaderT.pure,StateT.pure]
  generalize defPrepare c x (c.f.evs.getD i default).extra ps c { w with gone := [], ends := false, now := i } = a
  cases a
  rfl

#print axioms defPrepare_run
#print axioms defPrepare_merge
#print axioms defTail_nonSame
#print axioms defTail_at
#print axioms def_ordinary_after

#print axioms defIntCheck_false
#print axioms defIntList_false
#print axioms defMetadata_merge
end Ku.Event.Revised
