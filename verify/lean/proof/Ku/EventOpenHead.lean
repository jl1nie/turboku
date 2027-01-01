import Ku.Kept
import Ku.Lend
import Ku.NumLink
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- The uncached opening path uses the actual machine finder and
Judge.there. A cached discriminant has a separate correspondence. -/
theorem open_right_place {pr : Prog} {ρ : Env} {st s : St} {k : Nat}
    {p : Place} {a : Base.At}
    (h : st.place ρ p = .ok (a,s)) :
    St.right pr ρ k p a = .ok () := by
  obtain ⟨root,way⟩ := p
  cases root with
  | glob g => cases way <;> rfl
  | var x =>
    cases way with
    | cons hd tl => rfl
    | nil =>
      cases hx : ρ.lookup x with
      | none => simp [St.place,Env.obj,hx,bind,Got.bind] at h
      | some o =>
        simp [St.place,Env.obj,hx,St.at_,bind,Got.bind] at h
        obtain ⟨rfl,rfl⟩ := h
        simp [St.right,Env.obj,hx,bind,Got.bind]

end Ku.Event.Revised
