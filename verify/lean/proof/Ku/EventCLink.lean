import Ku.EventCore
import Ku.EventTypeKeep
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

end Ku.Event.Revised
