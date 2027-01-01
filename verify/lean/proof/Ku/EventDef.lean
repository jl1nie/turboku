import Ku.Kept
import Ku.Lend
import Ku.NumLink
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-! F, def: the actual machine prefix, and the composition of the E
get/store lemmas for the final assignment. The list of parts and the fresh
destination case are separate remaining obligations. -/

/-- The exact judge action gets, coupled to a write into an existing variable.
In addition to the input Cov, E needs a typed value, the semantic
write witness Wr (including the G/Apart obligations) and H/I Aside.
The theorem does not assume a Cov of the output. -/
theorem def_store_cov {c : Cx} {g : Call} {ρ : Env} {st st' : St}
    {w : W} {x o : Nat} {v : Val} {G : Ku.Judge.Got}
    (hc : Cov g ρ st w.f) (hD : g.S.D = c.D)
    (hy : ρ.lookup x = some o)
    (hf : Fits g.S false g.T v (c.f.types.getD x .void))
    (hval : Said g ρ st v (c.f.types.getD x .void) G.v)
    (hfull : G.v.has = .full)
    (wr : Wr c g ρ st { o := o } v st' { loc := .var x }
      (c.f.types.getD x .void))
    (hj : Ok c ((gets x G c) w).2)
    (aside : Aside g ρ st' ((gets x G c) w).2.f) :
    Cov g ρ st' ((gets x G c) w).2.f := by
  have hs := (tri_gets_f hD hf hval hfull (f := w.f)).spec w rfl hj
  exact gets_cov hD hc hy rfl wr hs aside

end Ku.Event
