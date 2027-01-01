import Ku.EventDefScalarMore
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem event_def_literal_more_live {pr : Prog} {rest : Rest} {fuel k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {M : Form} {g : Call} {w : W} {n : Int}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .def_ x .same [.num (.lit n)])
    (hj : ((M.cx k).f.evs.getD i default).what = .def_ x .same [.num (.lit n)])
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtMore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (world : g.S.ty k x = handTy (M.cx k) x)
    (ty : (handTy (M.cx k) x).int = true) (enabled : (M.cx k).nums = true)
    (rule : AssignDeadRule (M.cx k) g k ρ st (reset w i) x (.int n) {} (M.dead k i))
    (ok : Ok (M.cx k) (gets x {} (M.cx k) (reset w i)).2)
    (numbers : ∀ s ρ', Base.set st ρ x (.int n) = .ok (s,ρ') →
      ∃ ν, Num.Holds w.f.nums ν ∧ numOf ρ' s (Num.upd ν (.var x) n) ∧
        ∀ f, fullOf (M.cx k).f.types (.var x) = some f → f.1 ≤ n ∧ n ≤ f.2)
    (okClean : Ok (M.cx k) (cleanJ e.gone (M.cx k) (defAfter (M.cx k) (gets x {} (M.cx k) (reset w i)).2 x n w.f.nums)).2)
    (clean : ∀ g' s ρ', MoreCleanRule M.S (M.cx k) k rest g' ρ' s (defAfter (M.cx k) (gets x {} (M.cx k) (reset w i)).2 x n w.f.nums) e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : ∀ ρ', GuardRule (M.cx k) ρ' e (judgeAfter (M.cx k) i w).f)
    (selected : ∀ ρ', SelectedRule (M.cx k) i w ρ' e)
    (edge : ∀ ρ', MoreEdgeRule M rest k i w g ρ') :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [def_literal_machine hf he hw]
  have fit : Fits g.S false g.T (.int n) (g.S.ty k x) := by rw [world]; exact .int (.inl ty)
  have scalar : (g.S.ty k x).int = true ∨ g.S.ty k x = .bool := .inl (world.symm ▸ ty)
  have hh := assign_dead_scalar_more (w := reset w i) h live fit scalar (scalar_ready_int _) world literal_said rfl rule ok
  refine Safe.bind hh fun (s,ρ') hs ⟨g',grow,value,hat,hl⟩ => ?_
  obtain ⟨ν,hν,hnum,hrange⟩ := numbers s ρ' hs
  have hnum' := Num.give_right (full := fullOf (M.cx k).f.types) (k := .var x) hν (e := .lit n) (by rfl) (by rfl) hrange
  have hflag := lit_flags_at hat.toAt value
  have hn := at_nums hflag ⟨_,hnum,hnum'⟩
  have hfact := defAfter_fact (w := (gets x {} (M.cx k) (reset w i)).2) (n := n) (known := w.f.nums) ty enabled
  have hm : (defAfter (M.cx k) (gets x {} (M.cx k) (reset w i)).2 x n w.f.nums).f.more =
      (gets x {} (M.cx k) (reset w i)).2.f.more := by
    rw [hfact]
    unfold litFlags
    split <;> rfl
  have after : AtMore (M.cx k) g' ρ' s (defAfter (M.cx k) (gets x {} (M.cx k) (reset w i)).2 x n w.f.nums).f :=
    ⟨hfact.symm ▸ hn,fun p hp => hat.more p (hm.symm.trans hp)⟩
  exact done_more_live_dead grow after hl okClean (clean g' s ρ')
    (congrArg W.f (def_literal_after hj gone ty).symm) dead (guard ρ') (selected ρ') (edge ρ')
    (by intro p hp; rw [hw] at hp; cases hp)


#print axioms event_def_literal_more_live
end Ku.Event.Revised
