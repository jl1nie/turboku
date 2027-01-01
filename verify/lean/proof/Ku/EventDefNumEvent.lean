import Ku.EventDefNumMore
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 500000

theorem def_num_machine {pr : Prog} {rest : Rest} {fuel k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {n : NumE}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .def_ x .same [.num n]) :
    step pr rest fuel (.ev k i ρ) st =
      ((Part.num n).make st ρ none).bind fun (v,s) =>
        (Base.set s ρ x v).bind fun (s',r) => doneE rest k e s' r := by
  rw [step_ev hf he]
  simp only [evE,hw,makes,bind,Got.bind]
  cases (Part.num n).make st ρ none
  · rename_i p; cases p; rfl
  · rfl
  · rfl

theorem defPart_num_eval (c : Cx) (w : W) (extra ptr : Bool) (n : NumE) :
    defPartJ extra ptr (.num n) c w = ({},(num n c w).2) := by
  rw [part_num_judge]
  simp [bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure]
  cases num n c w <;> rfl

theorem defPrepare_num {c : Cx} {x : Nat} {extra : Bool} {w : W} {n : NumE}
    (noPtr : deref (c.f.types.getD x .void) = none) (ok : Ok c (defPrepare c x extra [.num n] c w).2) :
    (defPrepare c x extra [.num n] c w).2.f = (num n c w).2.f ∧
      (defPrepare c x extra [.num n] c w).1 = {} := by
  have h := defPrepare_merge noPtr ok
  change (defPrepare c x extra [.num n] c w).2.f =
    (defPartsJ extra (defPtr c x) [.num n] c w).2.f ∧
    (defPrepare c x extra [.num n] c w).1 =
      mergedGot (defPartsJ extra (defPtr c x) [.num n] c w).1
        ((defPartsJ extra (defPtr c x) [.num n] c w).2.f.marks.map (·.var)) at h
  rw [defPartsJ_cons,defPart_num_eval] at h
  exact h

theorem num_literal_actual {st s : St} {ρ : Env} {n : NumE} {v : Val} {z : Int}
    (h : (Part.num n).make st ρ none = .ok (v,s))
    (lit : defLit .same [.num n] = some z) : v = .int z := by
  cases n <;> simp [defLit] at lit
  rename_i i
  subst i
  simp [Part.make,NumE.eval,bind,Got.bind,pure] at h
  exact h.1.symm

theorem event_def_num_more_live {M : Form} {pr : Prog} {rest : Rest} {fuel k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {g : Call} {w : W} {n : NumE}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .def_ x .same [.num n])
    (hj : ((M.cx k).f.evs.getD i default).what = .def_ x .same [.num n])
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtMore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (world : g.S.ty k x = handTy (M.cx k) x)
    (scalar : (g.S.ty k x).int = true ∨ g.S.ty k x = .bool)
    (noPtr : deref ((M.cx k).f.types.getD x .void) = none)
    (numTy : NumTy (M.cx k) g ρ n)
    (okPart : Ok (M.cx k) (defPartJ ((M.cx k).f.evs.getD i default).extra (defPtr (M.cx k) x) (.num n) (M.cx k) (reset w i)).2)
    (prepare : Ok (M.cx k) (defPrepare (M.cx k) x ((M.cx k).f.evs.getD i default).extra [.num n] (M.cx k) (reset w i)).2)
    (assign : ∀ s v, (Part.num n).make st ρ none = .ok (v,s) →
      let p := defPrepare (M.cx k) x ((M.cx k).f.evs.getD i default).extra [.num n] (M.cx k) (reset w i)
      AssignDeadRule (M.cx k) g k ρ s p.2 x v p.1 (M.dead k i))
    (okGets : let p := defPrepare (M.cx k) x ((M.cx k).f.evs.getD i default).extra [.num n] (M.cx k) (reset w i)
      Ok (M.cx k) (gets x p.1 (M.cx k) p.2).2)
    (nums : ∀ v s s' ρ', (Part.num n).make st ρ none = .ok (v,s) →
      Base.set s ρ x v = .ok (s',ρ') →
      let p := defPrepare (M.cx k) x ((M.cx k).f.evs.getD i default).extra [.num n] (M.cx k) (reset w i)
      ∃ ν, numOf ρ' s' ν ∧ Num.Holds (defTail (M.cx k) x .same [.num n] w.f.nums (M.cx k) (gets x p.1 (M.cx k) p.2).2).2.f.nums ν)
    (okClean : let p := defPrepare (M.cx k) x ((M.cx k).f.evs.getD i default).extra [.num n] (M.cx k) (reset w i)
      Ok (M.cx k) (cleanJ e.gone (M.cx k) (defTail (M.cx k) x .same [.num n] w.f.nums (M.cx k) (gets x p.1 (M.cx k) p.2).2).2).2)
    (clean : ∀ g' s ρ', let p := defPrepare (M.cx k) x ((M.cx k).f.evs.getD i default).extra [.num n] (M.cx k) (reset w i)
      MoreCleanRule M.S (M.cx k) k rest g' ρ' s (defTail (M.cx k) x .same [.num n] w.f.nums (M.cx k) (gets x p.1 (M.cx k) p.2).2).2 e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : ∀ ρ', GuardRule (M.cx k) ρ' e (judgeAfter (M.cx k) i w).f)
    (selected : ∀ ρ', SelectedRule (M.cx k) i w ρ' e)
    (edge : ∀ ρ', MoreEdgeRule M rest k i w g ρ') :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  let c := M.cx k
  let p := defPrepare c x (c.f.evs.getD i default).extra [.num n] c (reset w i)
  obtain ⟨pf,pg⟩ := defPrepare_num noPtr prepare
  have eqPart := defPart_num_eval c (reset w i) (c.f.evs.getD i default).extra (defPtr c x) n
  rw [def_num_machine hf he hw]
  have part := part_num_more_live (w := reset w i) (l := []) h live (by simp [Carried])
    live.settled numTy (t := g.S.ty k x) (scalar.imp id Or.inl) okPart
  refine Safe.bind part fun (v,s) actual ⟨ha,hl,hc,⟨z,hz⟩⟩ => ?_
  subst v
  have hat : AtMore c g ρ s p.2.f := by rw [pf,← congrArg (fun a : Judge.Got × W => a.2.f) eqPart]; exact ha
  have fit : Fits g.S false g.T (.int z) (g.S.ty k x) := .int (scalar.imp id Or.inl)
  have said : Said g ρ s (.int z) (handTy c x) p.1.v := by rw [pg]; exact literal_said
  have full : p.1.v.has = .full := by rw [pg]
  refine Safe.bind (assign_dead_scalar_more hat hl fit scalar (scalar_ready_int _) world said full (assign s (.int z) actual) okGets) fun (s',r) hset ⟨g',grow,val,after,hl'⟩ => ?_
  have ht := defTail_at_more_general (how := .same) (ps := [.num n]) (known := w.f.nums) after
    (fun m hm => by rw [← num_literal_actual actual hm]; exact val) (nums (.int z) s s' r actual hset)
  have eq := def_ordinary_after (w := w) hj (by trivial) gone
  exact done_more_live_dead grow ht hl' okClean (clean g' s' r)
    (congrArg W.f eq).symm dead (guard r) (selected r) (edge r)
    (by intro q hn; rw [hw] at hn; cases hn)

#print axioms defPrepare_num
#print axioms event_def_num_more_live
end Ku.Event.Revised
