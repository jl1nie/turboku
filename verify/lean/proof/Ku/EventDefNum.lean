import Ku.EventDefBuild
import Ku.EventLiveWrite
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- No known address is passed by makes. The special cut/at_ case is
therefore exactly the same calculation as the number evaluator. -/
theorem part_num_machine (st : St) (ρ : Env) (e : NumE) :
    Part.make st ρ none (.num e) =
      (e.eval st ρ).bind fun (n,s) => .ok (.int n,s) := by
  cases e with
  | cut lo hi e =>
    cases e <;> simp [Part.make,NumE.eval,St.find,bind,Got.bind]
    all_goals try rfl
    all_goals split <;> try rfl
    all_goals split <;> try rfl
    all_goals split <;> rfl
  | _ => rfl

theorem part_num_judge (extra ptr : Bool) (e : NumE) :
    defPartJ extra ptr (.num e) = (do num e; return {}) := by
  cases e with
  | cut lo hi e => cases e <;> rfl
  | _ => rfl

theorem Carried.same {g : Call} {ρ : Env} {st s : St} {l : List (Val × Ty × VF)}
    (h : Carried g ρ st l) (hs : Same st s) : Carried g ρ s l :=
  fun v t A hm => let ⟨hf,hv,ha⟩ := h v t A hm; ⟨hf,same_said hs hv,ha⟩

/-- I's numeric hypotheses are required only at this concrete prefix.
The actual judgment and evaluator are related by tri_num/Out, not by
a separate assumed success of Part.make. -/
theorem part_num_live {S : World} {c : Cx} {k : Nat} {extra ptr : Bool} {ρ : Env}
    {g : Call} {st : St} {w : W} {l : List (Val × Ty × VF)} {d : List Nat} {e : NumE} {t : Ty}
    (h : At c g ρ st w.f) (live : Live S g k ρ st d) (carry : Carried g ρ st l)
    (settled : Settled g ρ st) (numTy : NumTy c g ρ e)
    (ty : t.int = true ∨ t = .bool ∨ t = .void)
    (ok : Ok c (defPartJ extra ptr (.num e) c w).2) :
    Safe (Part.make st ρ none (.num e)) fun (v,s) =>
      At c g ρ s (defPartJ extra ptr (.num e) c w).2.f ∧ Live S g k ρ s d ∧
        Carried g ρ s (l ++ [(v,t,(defPartJ extra ptr (.num e) c w).1.v)]) := by
  have htri := tri_num (st := st) h.tab h.typ settled numTy
  have eqFact : (defPartJ extra ptr (.num e) c w).2 = (num e c w).2 := by
    rw [part_num_judge]
    simp [bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure]; cases num e c w <;> rfl
  have eqGot : (defPartJ extra ptr (.num e) c w).1 = ({} : Judge.Got) := by
    rw [part_num_judge]
    simp [bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure]; cases num e c w <;> rfl
  obtain ⟨cov,ho⟩ := htri.spec w h.cov (eqFact ▸ ok)
  rw [part_num_machine]
  rcases ho with he | ⟨n,s,hs,he,_⟩
  · rw [he]; trivial
  · rw [he]
    have at' : At c g ρ s (defPartJ extra ptr (.num e) c w).2.f := by
      rw [eqFact]
      exact (show At c g ρ st (num e c w).2.f from ⟨cov,h.typ,h.tab⟩).same hs
    have said : Said g ρ s (.int n) t ({} : Judge.Got).v :=
      ⟨⟨by simp,by simp,by simp [refs],by simp [codesOf],by simp [refs]⟩,by simp [refs]⟩
    rw [eqGot]
    exact ⟨at',live.same hs,carried_append (carry.same hs) (.int ty) said rfl⟩

#print axioms part_num_machine
#print axioms part_num_judge
#print axioms Carried.same
#print axioms part_num_live
end Ku.Event.Revised
