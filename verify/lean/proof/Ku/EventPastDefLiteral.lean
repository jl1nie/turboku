import Ku.EventPastSet
import Ku.EventDefLiteralMore
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000
theorem lit_flags_core {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact} {x : Nat} {n : Int}
    (h : AtCore c g ρ st f) (hv : st.var ρ x = .ok (.int n)) :
    AtCore c g ρ st (litFlags c f x n) := by
  unfold litFlags
  split
  · rename_i hx
    refine ⟨{h.cov with flags := ?_},h.typ,h.tab,h.more⟩
    intro y l hm
    split at hm
    · rename_i hn
      rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
        intro v he
        rw [hv] at he
        cases he
        exact .inr (by rw [hn])
      · exact h.cov.flags y l (List.mem_filter.mp h0).1
    · rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
        intro n' hn _ y hy
        rw [hv] at hn
        obtain ⟨o,b,ho,hb,hl⟩ := h.cov.there y (by have := (List.mem_filter.mp hy).2; simpa using this)
        have hv' : st.var ρ y = .ok b.val := by
          simp [St.var,Env.obj,ho,St.read,St.obj,hb,hl,bind,Got.bind,Val.get]
        exact ⟨b.val,hv',(h.cov.vars y o b ho hb hl).full (by have := (List.mem_filter.mp hy).2; simpa using this)⟩
      · exact h.cov.flags y l (List.mem_filter.mp h0).1
  · exact ⟨{h.cov with},h.typ,h.tab,h.more⟩

theorem at_nums_core {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact} {sn : Num.State}
    (h : AtCore c g ρ st f) (hn : ∃ ν, numOf ρ st ν ∧ Num.Holds sn ν) :
    AtCore c g ρ st {f with nums := sn} :=
  ⟨{h.cov with nums := hn},h.typ,h.tab,h.more⟩

theorem event_def_literal_core {pr : Prog} {rest : Rest} {fuel k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {M : Form} {g : Call} {w : W} {n : Int}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .def_ x .same [.num (.lit n)])
    (hj : ((M.cx k).f.evs.getD i default).what = .def_ x .same [.num (.lit n)])
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (world : g.S.ty k x = handTy (M.cx k) x)
    (ty : (handTy (M.cx k) x).int = true) (enabled : (M.cx k).nums = true)
    (rule : AssignDeadRule (M.cx k) g k ρ st (reset w i) x (.int n) {} (M.dead k i))
    (ok : Ok (M.cx k) (gets x {} (M.cx k) (reset w i)).2)
    (numbers : ∀ s ρ', Base.set st ρ x (.int n) = .ok (s,ρ') →
      ∃ ν, Num.Holds w.f.nums ν ∧ numOf ρ' s (Num.upd ν (.var x) n) ∧
        ∀ f, fullOf (M.cx k).f.types (.var x) = some f → f.1 ≤ n ∧ n ≤ f.2)
    (okClean : Ok (M.cx k) (cleanJ e.gone (M.cx k) (defAfter (M.cx k) (gets x {} (M.cx k) (reset w i)).2 x n w.f.nums)).2)
    (clean : ∀ g' s ρ', CoreCleanRule M.S (M.cx k) k rest g' ρ' s (defAfter (M.cx k) (gets x {} (M.cx k) (reset w i)).2 x n w.f.nums) e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : ∀ ρ', CoreGuardRule (M.cx k) ρ' e (judgeAfter (M.cx k) i w).f)
    (selected : ∀ ρ', CoreSelectedRule (M.cx k) i w ρ' e)
    (edge : ∀ ρ', CoreEdgeRule M rest k i w g ρ') :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [def_literal_machine hf he hw]
  have fit : Fits g.S false g.T (.int n) (g.S.ty k x) := by rw [world]; exact .int (.inl ty)
  have hh := assign_core (w := reset w i) h live fit (scalar_ready_int _) world literal_said rfl rule ok
  refine Safe.bind hh fun (s,ρ') hs ⟨g',grow,value,hat,hl⟩ => ?_
  obtain ⟨ν,hν,hnum,hrange⟩ := numbers s ρ' hs
  have hnum' := Num.give_right (full := fullOf (M.cx k).f.types) (k := .var x) hν (e := .lit n) (by rfl) (by rfl) hrange
  have hflag := lit_flags_core hat value
  have hn := at_nums_core hflag ⟨_,hnum,hnum'⟩
  have hfact := defAfter_fact (w := (gets x {} (M.cx k) (reset w i)).2) (n := n) (known := w.f.nums) ty enabled
  have hm : (defAfter (M.cx k) (gets x {} (M.cx k) (reset w i)).2 x n w.f.nums).f.more =
      (gets x {} (M.cx k) (reset w i)).2.f.more := by
    rw [hfact]
    unfold litFlags
    split <;> rfl
  have after : AtCore (M.cx k) g' ρ' s (defAfter (M.cx k) (gets x {} (M.cx k) (reset w i)).2 x n w.f.nums).f :=
    hfact.symm ▸ hn
  exact done_core_live_dead grow after hl okClean (clean g' s ρ')
    (congrArg W.f (def_literal_after hj gone ty).symm) dead (guard ρ') (selected ρ') (edge ρ')
    (by intro p hp; rw [hw] at hp; cases hp)


#print axioms lit_flags_core
#print axioms at_nums_core
#print axioms event_def_literal_core
end Ku.Event.Revised
