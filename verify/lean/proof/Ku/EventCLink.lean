import Ku.Kept
import Ku.EventNewPart
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem set_fine_grown {g : Call} {k x : Nat} {ρ ρ' : Env} {st st' : St} {v : Val}
    (fine : Fine g.S g.T k ρ st) (fit : Fits g.S false g.T v (g.S.ty k x))
    (ok : Base.set st ρ x v = .ok (st',ρ')) :
    ∃ g', Grown g g' ∧ Fine g'.S g'.T k ρ' st' := by
  obtain ⟨U,le,keep⟩ := set_keeps fine (fits_relax fit) ok
  exact ⟨{g with T := U},⟨U,rfl,le⟩,keep⟩

theorem cleanup_fine_grown {g : Call} {k : Nat} {ρ : Env} {st st' : St} {v : Val}
    {rest : Rest} {pr : Prog} {seen : Nat → Nat → Bool}
    (keep : Keeps g.S pr seen rest) (fine : Fine g.S g.T k ρ st)
    (ok : rest (.vars l ρ) st = .ok (v,st')) :
    ∃ g', Grown g g' ∧ Fine g'.S g'.T k ρ st' := by
  obtain ⟨U,le,h⟩ := keep.vars fine ok
  exact ⟨{g with T := U},⟨U,rfl,le⟩,h⟩

theorem new_part_fine_grown {g : Call} {k : Nat} {ρ : Env} {st : St} {t : Ty}
    (fine : Fine g.S g.T k ρ st) :
    ∃ g', Grown g g' ∧ Fine g'.S g'.T k ρ (pendingSt st) ∧
      Fits g'.S false g'.T (pendingVal st) (.ref t) ∧ (g'.T st.objs.length).node = true := by
  have hg : Grows g.S g.T st (pendingSt st) fun T =>
      T.n > g.T.n ∧ T g.T.n = ⟨t,true,false⟩ :=
    grows_push fine.mem ⟨t,true,false⟩ (.none rfl) (by simp) (by simp) rfl rfl
      (fun U h1 h2 => ⟨by omega,h2⟩)
  obtain ⟨U,le,hf,hlt,he⟩ := fine.grows hg
  have hh : st.objs.length < U.n := by rw [fine.mem.size]; exact hlt
  have slot : U st.objs.length = ⟨t,true,false⟩ := by rw [fine.mem.size,he]
  exact ⟨{g with T := U},⟨U,rfl,le⟩,hf,.shared hh (by rw [slot]) (by rw [slot]),by rw [slot]⟩

#print axioms set_fine_grown
#print axioms cleanup_fine_grown
#print axioms new_part_fine_grown
end Ku.Event.Revised
