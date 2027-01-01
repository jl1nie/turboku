import Ku.EventBegin

/-! F, def: the actual machine prefix, and the composition of the E
get/store lemmas for the final assignment. The list of parts and the fresh
destination case are separate remaining obligations. -/
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem def_machine {pr : Prog} {rest : Rest} {n k i : Nat}
    {f : Fun} {e : Ev} {x : Nat} {how : Make} {l : List Part}
    {ρ : Env} {st : St}
    (hf : pr.funs[k]? = some f) (he : f.evs[i]? = some e)
    (hw : e.what = .def_ x how l) :
    step pr rest n (.ev k i ρ) st = (do
      let (l, s) ← makes st ρ l
      let v ← built s ρ how l
      let (s, r) ← Base.set s ρ x v
      doneE rest k e s r) := by
  rw [step_ev hf he]
  simp only [evE, hw]

/-- A literal has no subplace to read and its construction cannot fail. -/
theorem def_literal_parts (st : St) (ρ : Env) (n : Int) :
    makes st ρ [.num (.lit n)] = .ok ([.int n], st) := by rfl

/-- The machine step of the literal case (before assignment and cleanup). -/
theorem def_literal_machine {pr : Prog} {rest : Rest} {n k i x : Nat}
    {f : Fun} {e : Ev} {v : Int} {ρ : Env} {st : St}
    (hf : pr.funs[k]? = some f) (he : f.evs[i]? = some e)
    (hw : e.what = .def_ x .same [.num (.lit v)]) :
    step pr rest n (.ev k i ρ) st = (do
      let (s, r) ← Base.set st ρ x (.int v)
      doneE rest k e s r) := by
  rw [def_machine hf he hw, def_literal_parts]
  rfl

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

#print axioms def_machine
#print axioms def_literal_parts
#print axioms def_literal_machine
#print axioms def_store_cov
end Ku.Event
