import Ku.EventDefTailGeneral
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem part_num_more_live {S : World} {c : Cx} {k : Nat} {extra ptr : Bool} {ρ : Env}
    {g : Call} {st : St} {w : W} {l : List (Val × Ty × VF)} {d : List Nat} {e : NumE} {t : Ty}
    (h : AtMore c g ρ st w.f) (live : Live S g k ρ st d) (carry : Carried g ρ st l)
    (settled : Settled g ρ st) (numTy : NumTy c g ρ e)
    (ty : t.int = true ∨ t = .bool ∨ t = .void)
    (ok : Ok c (defPartJ extra ptr (.num e) c w).2) :
    Safe (Part.make st ρ none (.num e)) fun (v,s) =>
      AtMore c g ρ s (defPartJ extra ptr (.num e) c w).2.f ∧ Live S g k ρ s d ∧
        Carried g ρ s (l ++ [(v,t,(defPartJ extra ptr (.num e) c w).1.v)]) ∧
        (∃ n, v = .int n) := by
  have htri := tri_num (st := st) h.tab h.typ settled numTy
  have eqFact : (defPartJ extra ptr (.num e) c w).2 = (num e c w).2 := by
    rw [part_num_judge]
    simp [bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure]; cases num e c w <;> rfl
  have eqGot : (defPartJ extra ptr (.num e) c w).1 = ({} : Judge.Got) := by
    rw [part_num_judge]
    simp [bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure]; cases num e c w <;> rfl
  have hm := (tri_num_more (c := c) (m := w.f.more) (e := e)).spec w rfl (eqFact ▸ ok)
  obtain ⟨cov,ho⟩ := htri.spec w h.cov (eqFact ▸ ok)
  rw [part_num_machine]
  rcases ho with he | ⟨n,s,hs,he,_⟩
  · rw [he]; trivial
  · rw [he]
    have at' : AtMore c g ρ s (defPartJ extra ptr (.num e) c w).2.f := by
      rw [eqFact]
      exact (show AtMore c g ρ st (num e c w).2.f from ⟨⟨cov,h.typ,h.tab⟩,fun p hp => h.more p (hm.symm.trans hp)⟩).same hs
    have said : Said g ρ s (.int n) t ({} : Judge.Got).v :=
      ⟨⟨by simp,by simp,by simp [refs],by simp [codesOf],by simp [refs]⟩,by simp [refs]⟩
    rw [eqGot]
    exact ⟨at',live.same hs,carried_append (carry.same hs) (.int ty) said rfl, n,rfl⟩


#print axioms part_num_more_live
end Ku.Event.Revised
