import Ku.EventFInductionAll
import Ku.EventIntProg

/-! # Programs of whole numbers: each event, and the theorem -/

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit false
namespace IntProg
section

variable {p : IntProg}

/-! ## All the sites -/

theorem in_type {k i x : Nat} {t : Ty} {ρ : Env} {st : St} {g : Call} {n : Int} (ha : AtCore (p.cx k) g ρ st (p.fact k i))
    (h : InType (p.fact k i) x t) (hv : st.var ρ x = .ok (.int n)) : IsNum t (.int n) := by
  obtain ⟨h1,h2⟩ := h
  obtain ⟨q,hq,h3⟩ := List.any_eq_true.mp h2
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h3
  obtain ⟨ν,h4,h5,_⟩ := ha.cov.nums
  have := h5 q hq
  rw [h3.1,h4.1 x n hv] at this
  exact ⟨h1,n,rfl,Int.le_trans h3.2.1 this.1,Int.le_trans this.2 h3.2.2⟩

theorem def_sites (h : p.Checked) : EventSites p.B p.pr .def_ (DefSite p.B p.pr) :=
  sites_of h fun k i e hh hn rest ih _ ρ st g live ent names => by
    have ok := hh.ok
    unfold evOk at ok
    split at ok <;> rename_i hw <;> first | (rw [hw] at hn; cases hn; done) | skip
    · exact ⟨_,def_int_site quiet (fun _ _ h => h.1) (pr_fn hh.lt) hh.he hw (by rw [judge_ev hh.he]; exact hw) rfl hh.next
        (of_decide_eq_true ok) rest ih ρ st g live ent⟩
    · exact ⟨_,def_num_site quiet (fun _ _ h => h.1) (pr_fn hh.lt) hh.he hw (by rw [judge_ev hh.he]; exact hw) rfl hh.next
        (of_decide_eq_true ok) rest ih ρ st g live ent⟩
    · cases ok

theorem put_sites (h : p.Checked) : EventSites p.B p.pr .put (PutSite p.B p.pr) :=
  sites_of h fun k i e hh hn rest ih _ ρ st g live ent names => by
    have ok := hh.ok
    unfold evOk at ok
    split at ok <;> rename_i hw <;> first | (rw [hw] at hn; cases hn; done) | skip
    · rename_i y x
      have ok := of_decide_eq_true ok
      exact ⟨_,put_int_site quiet (fun _ _ h => h.1) (pr_fn hh.lt) hh.he hw hh.fresh (by rw [judge_ev hh.he]; exact hw) rfl hh.next
        ok rest ih ρ st g live ent names⟩
    · cases ok

theorem swap_sites (h : p.Checked) : EventSites p.B p.pr .swap (SwapSite p.B p.pr) :=
  sites_of h fun k i e hh hn rest ih _ ρ st g live ent names => by
    have ok := hh.ok
    unfold evOk at ok
    split at ok <;> rename_i hw <;> first | (rw [hw] at hn; cases hn; done) | skip
    · rename_i old y x
      have ok := of_decide_eq_true ok
      exact ⟨_,swap_int_site quiet (fun _ _ h => h) (pr_fn hh.lt) hh.he hw hh.fresh (by rw [judge_ev hh.he]; exact hw) rfl hh.next
        ok rest ih ρ st g live ent names⟩
    · cases ok

theorem ret_sites (h : p.Checked) : EventSites p.B p.pr .ret (RetSite p.B p.pr) :=
  sites_of h fun k i e hh hn rest ih _ ρ st g live ent names => by
    have ok := hh.ok
    have hg : e.gone = [] := hh.next.gone
    unfold evOk at ok
    split at ok <;> rename_i hw <;> first | (rw [hw] at hn; cases hn; done) | skip
    · rename_i x
      simp only [Bool.and_eq_true] at ok
      refine ⟨_,ret_int_site quiet (pr_fn hh.lt) hh.he hw hg (by rw [judge_ev hh.he]; exact hw) rfl (of_decide_eq_true ok.1) ?_ rest ih live⟩
      intro g' v grown hv pay _ live' t ht
      have ok2 := ok.2
      cases x with
      | none => rw [ht] at ok2; cases ok2
      | some y =>
        rw [ht] at ok2
        have ok2 : InType (p.fact k i) y t ∧ SameNum t (handTy (p.cx k) y) := of_decide_eq_true ok2
        have ha : AtCore (p.cx k) g ρ st (p.fact k i) := live.1
        obtain ⟨_,fit,_⟩ := pay
        have num : numeric (handTy (p.cx k) y) := ok2.2.eq ▸ .inl ok2.1.1
        have hv : st.hand ρ y false = .ok (v,st) := by have := hv; simp only [retHand,solo] at this; exact this
        have val := numeric_val fit num
        have hy := (hand_num hv (by rcases val with rfl | ⟨n,rfl⟩ <;> rfl)).1
        rcases val with rfl | ⟨n,rfl⟩
        · obtain ⟨o,b,ho,_⟩ := Ku.Cover.var_ok ρ st hy
          refine absurd hy (live.2.1.settled y o ho ?_)
          rw [(ha.typ.vars y o ho).1]; exact num
        · exact in_type ha ok2.1 hy
    · cases ok

theorem call_sites (h : p.Checked) : EventSites p.B p.pr .call (CallSite p.B p.pr) :=
  sites_of h fun k i e hh hn rest ih also ρ st g live ent names => by
    have ok := hh.ok
    unfold evOk at ok
    split at ok <;> rename_i hw <;> first | (rw [hw] at hn; cases hn; done) | skip
    · rename_i r j args
      simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨⟨ok,res⟩,len⟩,given⟩ := ok
      have hj : j < p.length := List.mem_range.mp ok.2.2.1
      have links : CallLinks p.B k i j (handTy (p.B.M.cx k) r) args := by
        refine ⟨fun _ _ h => h,?_,?_,?_⟩
        · intro g ρ st vs ha good hl all
          refine ⟨hj,rfl,⟨_,good⟩,(h.2 j (List.mem_range.mpr hj)).2.1,hl.trans len,?_⟩
          intro n x v hx hv
          have lt := (List.getElem?_eq_some_iff.mp hx).1
          have ha' : args[n]? = some args[n] := List.getElem?_eq_getElem (len ▸ lt)
          obtain ⟨m,h1,h2⟩ := all n _ ha'
          rw [hv] at h1; cases h1
          have := List.all_eq_true.mp given (args[n],x) (List.mem_of_getElem? (i := n) (by simp [List.getElem?_zip_eq_some,ha',hx]))
          exact in_type ha (of_decide_eq_true this) h2
        · intro vs st v s hp
          cases ht : (p.fn j).ret with
          | none => rw [ht] at res; cases res
          | some t =>
            rw [ht] at res
            have := (of_decide_eq_true res : SameNum t _).eq
            exact this ▸ hp t ht
        · intro rest vs st v s also hl hs ha hr
          exact also j vs st v s hj (hl.trans len) hs ha hr
      exact ⟨_,call_int_site quiet links (pr_fn hh.lt) hh.he hw (by rw [judge_ev hh.he]; exact hw) rfl hh.next
        ok rest ih also ρ st g live ent⟩
    · cases ok

theorem control_sites (h : p.Checked) : ControlSites p.B p.pr := by
  intro rest ih also k i ρ st g m hk hm hc live ent names
  have hk := List.mem_range.mp hk
  obtain ⟨e,he,rfl⟩ := what_ev hk hm
  have hh := here h hk he
  have ok := hh.ok
  unfold evOk at ok
  split at ok <;> rename_i hw <;> first | (rw [hw] at hc; cases hc; done) | skip
  all_goals first
    | (obtain ⟨h1,h2,_⟩ := of_decide_eq_true ok
       exact ⟨_,control_site quiet (pr_fn hk) he (by rw [hw]; rfl) (by rw [judge_ev he]) rfl hh.next rfl h1 h2 rest ih ρ st g⟩)
    | cases ok

theorem end_sites (h : p.Checked) : EndSites p.B p.pr := by
  intro rest ih also k i ρ st g m hk hm hc live ent names
  have hk := List.mem_range.mp hk
  obtain ⟨e,he,rfl⟩ := what_ev hk hm
  have hh := here h hk he
  have ok := hh.ok
  unfold evOk at ok
  split at ok <;> rename_i hw <;> first | (rw [hw] at hc; cases hc; done) | skip
  all_goals first
    | (obtain ⟨h1,h2,h3⟩ := of_decide_eq_true ok
       exact ⟨_,end_site quiet (pr_fn hk) he (by rw [judge_ev he,hw]; simp) rfl hh.next rfl h1 h2 h3 rest ih ρ st g⟩)
    | cases ok

theorem contracts (h : p.Checked) : FLocalContracts p.B p.pr := by
  have no : ∀ {m : Theorems.Name} {Site : Rest → Nat → Nat → Env → St → Call → W → Type},
      m ∈ [Theorems.Name.begin_,.fill,.look,.aim,.tag,.change,.check,.size,.open_,.drop] → EventSites p.B p.pr m Site := by
    intro m Site hm
    refine no_sites h fun e hn k i ok => ?_
    subst hn
    unfold evOk at ok
    split at ok <;> rename_i hw <;> first | (cases ok; done) | (rw [hw] at hm; simp [Theorems.Do.name] at hm)
  exact {
    steady := steady h, runs := runs h, sites := control_sites h, def_ := def_sites h, put := put_sites h, swap := swap_sites h
    call := call_sites h, ends := end_sites h, ret := ret_sites h, there := there h, callStep := callStep h, cleanStep := cleanStep
    begin_ := no (by decide), fill := no (by decide), look := no (by decide), aim := no (by decide), tag := no (by decide)
    change := no (by decide), check := no (by decide), size := no (by decide), open_ := no (by decide), drop := no (by decide) }

end
end IntProg

/-- **A checked program does not break**, whatever comes in. -/
theorem int_right {p : IntProg} (h : p.Checked) : Right p.pr 0 := by
  refine f_scoped_right (IntProg.contracts h) fun orc => ?_
  refine ⟨h.1.1,rfl,⟨_,GoodMem.main rfl rfl orc⟩,?_⟩
  rw [h.1.2]
  exact ⟨List.nodup_nil,rfl,fun j x v h => by simp at h⟩

#print axioms int_right

end Ku.Event.Revised
