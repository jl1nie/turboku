import Ku.Kept
import Ku.Lend
import Ku.NumLink
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem part_take_var_copy {st : St} {ρ : Env} {x o : Nat} {v : Val}
    (ho : ρ.lookup x = some o) (hr : st.var ρ x = .ok v)
    (hne : v ≠ .none) (hown : v.owned.isEmpty = true) :
    Part.make st ρ none (.take ⟨.var x,[]⟩ false) = .ok (v,st.saw {o := o}) := by
  have he : st.read {o := o} = .ok v := by
    simpa [St.var,Env.obj,ho,bind,Got.bind] using hr
  rw [Part.make]
  simp only [St.find,St.place,Env.obj,ho,bind,Got.bind,St.at_,he]
  cases v <;> simp_all

theorem part_take_var_move {st s : St} {ρ : Env} {x o : Nat} {v : Val}
    (ho : ρ.lookup x = some o) (hr : st.var ρ x = .ok v)
    (hne : v ≠ .none) (hw : st.write {o := o} .none = .ok s) :
    Part.make st ρ none (.take ⟨.var x,[]⟩ true) = .ok (v,s) := by
  have he : st.read {o := o} = .ok v := by
    simpa [St.var,Env.obj,ho,bind,Got.bind] using hr
  rw [Part.make]
  simp only [St.find,St.place,Env.obj,ho,bind,Got.bind,St.at_,he]
  cases v <;> simp_all

end Ku.Event.Revised
