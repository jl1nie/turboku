import Ku.Kept
import Ku.Lend
import Ku.NumLink
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem place_root_after {ρ : Env} {st s : St} {p : Place} {a : Base.At}
    (bare : p.way = [])
    (hp : st.place ρ p = .ok (a,st)) :
    s.place ρ p = .ok (a,s) := by
  cases p with
  | mk root way =>
    simp only at bare
    subst way
    cases root with
    | var x =>
      cases hv : ρ.lookup x <;> simp [St.place,Env.obj,hv,St.at_,bind,Got.bind] at hp ⊢
      exact hp
    | glob o =>
      simp [St.place,St.at_,bind,Got.bind] at hp ⊢
      exact hp

end Ku.Event.Revised
