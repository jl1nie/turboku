import Ku.EventPut
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem fill_machine {pr : Prog} {rest : Rest} {n k i x : Nat}
    {fn : Fun} {e : Ev} {p : Place} {ρ : Env} {st : St}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .fill p x) :
    step pr rest n (.ev k i ρ) st = (do
      let (v, s) ← st.hand ρ x (pr.solo k x)
      let (a, s) ← s.place ρ p
      doneE rest k e (← s.write a v) ρ) := by
  rw [step_ev hf he]
  simp only [evE, hw]

def fillStores (r : Found) (got : Ku.Judge.Got) (p : Place) : J Unit := do
  for a in r.at_ do store a got r.ty true false
  if let .var n := p.root then
    upd fun f => { f with marks := f.marks.map fun m => if got.young.any (fun (k, y) => k == m.var && y) then { m with young := un m.young [.var n] } else m }

theorem fill_store_tri {c : Cx} {r : Found} {got : Ku.Judge.Got}
    {p : Place} {f : Fact} :
    Tri c (fun w => w.f = f) (fillStores r got p) fun _ w =>
      Sto c r.at_ (fitG c.D r.ty got).v false f w.f ∧
        ∀ a ∈ r.at_, Ku.Cover.Kept c a (fitG c.D r.ty got).v := by
  unfold fillStores
  refine tri_bind (tri_stores (sure := true) (strong := false) (b := {})) fun _ => ?_
  cases hp : p.root <;> simp only
  · exact tri_upd fun w h => ⟨sto_marks h.1 _, h.2⟩
  all_goals exact tri_pure fun _ h => h

#print axioms fill_machine
#print axioms fill_store_tri
end Ku.Event
