import Ku.EventSetFresh
import Ku.EventRebind
import Ku.EventSizeFull
import Ku.EventFlagEdges
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def defAfter (c : Cx) (w : W) (x : Nat) (n : Int) (known : Num.State) : W :=
  ((do
      if x < c.f.names.size then says x (some n) else upd fun f => { f with lit := some (x,n) }
      counts known x (.lit n) : J Unit) c w).2

/-- The actual judge literal definition: the part is a pure numerical
literal, gets receives the default full Got, then flags and numbers are
updated. This shape is valid for both existing and fresh names. -/
theorem def_literal_after {c : Cx} {i : Nat} {w : W} {e : Ev} {x : Nat} {n : Int}
    (hj : (c.f.evs.getD i default).what = .def_ x .same [.num (.lit n)])
    (gone : c.f.gone.map (·.getD i []) = some e.gone)
    (ty : (c.f.types.getD x .void).int = true) :
    judgeAfter c i w = (cleanJ e.gone c (defAfter c (gets x {} c (reset w i)).2 x n w.f.nums)).2 := by
  have hd : deref (c.f.types.getD x .void) = none := by
    cases h : c.f.types.getD x .void <;> simp_all [Ty.int,deref]
  unfold judgeAfter defAfter reset
  rw [gone]
  unfold Ku.Judge.does
  rw [hj]
  -- unfold the pure part and list-containing computations, retaining
  -- gets and flags as the actual Judge operations.
  simp [part,num,allMarks,Ku.Judge.ty,List.mapM_cons,
    bind,ReaderT.bind,StateT.bind,read,readThe,get,getThe,modify,modifyGet,MonadStateOf.get,
    MonadStateOf.modifyGet,MonadReaderOf.read,liftM,monadLift,MonadLift.monadLift,pure,cleanJ]
  dsimp [ReaderT.run,StateT.run,ReaderT.bind,StateT.bind,ReaderT.pure,StateT.pure,pure,bind,StateT.get]
  simp at hd
  have read_eq : ∀ z, (ReaderT.read : J Cx) c z = (c,z) := fun _ => rfl
  simp only [read_eq]
  simp only [hd,Option.isSome_none,Bool.false_eq_true,false_or,ite_false]
  generalize hg : gets x ({} : Ku.Judge.Got) c
    {w with gone := [],ends := false,now := i} = res
  obtain ⟨a,z⟩ := res
  by_cases hx : x < c.f.names.size
  all_goals simp only [hx,ite_true,ite_false,ReaderT.bind,StateT.bind,ReaderT.pure,StateT.pure,pure,bind]
  all_goals try rfl
  all_goals split <;> rfl

/-- This is the exact assignment component of def. In the fresh case
the new variable's type is already reserved in the grown table; in the
existing case Base.set updates the previous object. Neither case assumes
the result Cov: it is derived from E's gets_cov/set_cov. -/
theorem def_assign_at {c : Cx} {g : Call} {ρ : Env} {st : St}
    {w : W} {x : Nat} {v : Val} {G : Ku.Judge.Got}
    (h : At c g ρ st w.f) (rule : SetRule c g ρ st w x v G)
    (fit : Fits g.S false g.T v (handTy c x))
    (said : Said g ρ st v (handTy c x) G.v) (full : G.v.has = .full)
    (ok : Ok c (gets x G c w).2)
    (state : ∀ s ρ', Base.set st ρ x v = .ok (s,ρ') → Typ c g ρ' s ∧ Tab c g ρ' s) :
    Safe (Base.set st ρ x v) fun (s,ρ') => At c g ρ' s (gets x G c w).2.f := by
  have hs := set_cov h.cov rule fit said full ok
  cases he : Base.set st ρ x v with
  | bad z => rw [he] at hs; exact hs.elim
  | stop => trivial
  | ok u =>
    obtain ⟨s,ρ'⟩ := u
    rw [he] at hs
    exact ⟨hs,(state s ρ' he).1,(state s ρ' he).2⟩

theorem literal_said {c : Cx} {g : Call} {ρ : Env} {st : St} {x : Nat} {n : Int} :
    Said g ρ st (.int n) (handTy c x) ({} : Ku.Judge.Got).v := by
  refine ⟨⟨by simp,by simp,by simp [refs],by simp [codesOf],by simp [refs]⟩,?_⟩
  intro _ _ hn
  exact (hn rfl).elim

#print axioms def_literal_after
#print axioms def_assign_at
#print axioms literal_said
end Ku.Event.Revised

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def litFlags (c : Cx) (f : Fact) (x : Nat) (n : Int) : Fact :=
  if x < c.f.names.size then
    {f with flags := if n = 0 then (x,none) :: f.flags.filter (·.1 != x)
      else (x,some ((List.range c.f.names.size).filter fun y => (f.vs.getD y {}).has == .full)) :: f.flags.filter (·.1 != x)}
  else {f with lit := some (x,n)}

def litFlagJ (c : Cx) (x : Nat) (n : Int) : J Unit := do
  if x < c.f.names.size then says x (some n) else upd fun f => { f with lit := some (x,n) }

theorem lit_flags_fact (c : Cx) (w : W) (x : Nat) (n : Int) :
    (litFlagJ c x n c w).2.f = litFlags c w.f x n := by
  unfold litFlagJ litFlags
  by_cases hx : x < c.f.names.size
  · simp only [hx,ite_true]
    simp [says,bind,ReaderT.bind,StateT.bind,read,readThe,MonadReaderOf.read,upd,modify,modifyGet,MonadStateOf.modifyGet,monadLift,MonadLift.monadLift]
    have hr : (ReaderT.read : J Cx) c w = (c,w) := rfl
    rw [hr]
    cases n with
    | ofNat a => cases a <;> rfl
    | negSucc a => rfl
  · simp only [hx,ite_false]
    rfl

theorem counts_int_fact {c : Cx} {w : W} {x : Nat} {e : NumE} {known : Num.State}
    (ty : (c.f.types.getD x .void).int = true) (enabled : c.nums = true) :
    (counts known x e c w).2.f =
      {w.f with nums := Num.give (fullOf c.f.types) known (.var x) e} := by
  simp [counts,nums,Ku.Judge.ty,MonadReaderOf.read,
    bind,ReaderT.bind,StateT.bind,read,readThe,modify,modifyGet,upd,
    MonadStateOf.modifyGet,monadLift,MonadLift.monadLift,pure]
  dsimp [StateT.pure,ReaderT.read,ReaderT.pure,ReaderT.bind,StateT.modifyGet,pure]
  simp at ty
  generalize he : c.f.types[x]?.getD Ty.void = u at *
  cases u <;> first | cases ty | skip
  all_goals simp [Ty.int,ReaderT.bind,bind,StateT.bind,StateT.pure,pure,enabled,StateT.modifyGet]

theorem defAfter_fact {c : Cx} {w : W} {x : Nat} {n : Int} {known : Num.State}
    (ty : (c.f.types.getD x .void).int = true) (enabled : c.nums = true) :
    (defAfter c w x n known).f =
      {litFlags c w.f x n with nums := Num.give (fullOf c.f.types) known (.var x) (.lit n)} := by
  have eq : defAfter c w x n known = (counts known x (.lit n) c (litFlagJ c x n c w).2).2 := by
    unfold defAfter litFlagJ
    by_cases hx : x < c.f.names.size <;> simp only [hx,ite_true,ite_false] <;> rfl
  rw [eq,counts_int_fact ty enabled,lit_flags_fact]

theorem lit_flags_at {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact} {x : Nat} {n : Int}
    (h : At c g ρ st f) (hv : st.var ρ x = .ok (.int n)) :
    At c g ρ st (litFlags c f x n) := by
  unfold litFlags
  split
  · rename_i hx
    refine ⟨{h.cov with flags := ?_},h.typ,h.tab⟩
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
  · exact ⟨{h.cov with},h.typ,h.tab⟩

/-- Complete numeric literal case of def, without a fresh-name premise.
I supplies only valuation/range and destination typing, not the event
or its post-Cov. Other Make/Part cases are separate. -/
theorem event_def_literal {pr : Prog} {rest : Rest} {fuel k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {M : Form} {g : Call} {w : W} {n : Int}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .def_ x .same [.num (.lit n)])
    (hj : ((M.cx k).f.evs.getD i default).what = .def_ x .same [.num (.lit n)])
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : At (M.cx k) g ρ st w.f)
    (ty : (handTy (M.cx k) x).int = true) (enabled : (M.cx k).nums = true)
    (rule : SetRule (M.cx k) g ρ st (reset w i) x (.int n) {})
    (ok : Ok (M.cx k) (gets x {} (M.cx k) (reset w i)).2)
    (state : ∀ s ρ', Base.set st ρ x (.int n) = .ok (s,ρ') → Typ (M.cx k) g ρ' s ∧ Tab (M.cx k) g ρ' s)
    (value : ∀ s ρ', Base.set st ρ x (.int n) = .ok (s,ρ') → s.var ρ' x = .ok (.int n))
    (numbers : ∀ s ρ', Base.set st ρ x (.int n) = .ok (s,ρ') →
      ∃ ν, Num.Holds w.f.nums ν ∧ numOf ρ' s (Num.upd ν (.var x) n) ∧
        ∀ f, fullOf (M.cx k).f.types (.var x) = some f → f.1 ≤ n ∧ n ≤ f.2)
    (okClean : Ok (M.cx k) (cleanJ e.gone (M.cx k) (defAfter (M.cx k) (gets x {} (M.cx k) (reset w i)).2 x n w.f.nums)).2)
    (clean : ∀ s ρ', LocalCleanRule (M.cx k) rest g ρ' s (defAfter (M.cx k) (gets x {} (M.cx k) (reset w i)).2 x n w.f.nums) e.gone)
    (guard : ∀ ρ', GuardRule (M.cx k) ρ' e (judgeAfter (M.cx k) i w).f)
    (selected : ∀ ρ', SelectedAtRule (M.cx k) i w ρ' e)
    (edge : ∀ ρ', LocalEdgeRule M rest k i w g ρ') :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [def_literal_machine hf he hw]
  have hh := def_assign_at (w := reset w i) h rule (.int (.inl ty)) literal_said rfl ok state
  refine Safe.bind hh fun (s,ρ') hs hat => ?_
  obtain ⟨ν,hν,hnum,hrange⟩ := numbers s ρ' hs
  have hnum' := Num.give_right (full := fullOf (M.cx k).f.types) (k := .var x) hν (e := .lit n) (by rfl) (by rfl) hrange
  have hflag := lit_flags_at hat (value s ρ' hs)
  have hn := at_nums hflag ⟨_,hnum,hnum'⟩
  have hfact := defAfter_fact (w := (gets x {} (M.cx k) (reset w i)).2) (n := n) (known := w.f.nums) ty enabled
  exact done_cov (w := w) (i := i) (hfact.symm ▸ hn) okClean (clean s ρ')
    (congrArg W.f (def_literal_after hj gone ty).symm) (guard ρ') (selected ρ') (edge ρ')
    (by intro p hp; rw [hw] at hp; cases hp)

#print axioms lit_flags_fact
#print axioms counts_int_fact
#print axioms lit_flags_at
#print axioms event_def_literal
end Ku.Event.Revised
