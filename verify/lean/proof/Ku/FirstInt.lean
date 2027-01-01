import Ku.FirstRight
import Ku.EventIntRight

/-! # `Left` can be had: programs of whole numbers

A program whose functions have whole numbers and truth values only, with calls, loops and `replace`. Everything in `Left` is so for it
(`int_left`), by checks that are computed. So `first_right` holds for it with nothing left open (`first_int`), and `Left` is not empty.
It is `EventIntProg.lean` once more, for a program as `load` gives it. -/
namespace Ku.First
open Ku Ku.Base Ku.Judge Ku.Cover Ku.Event Ku.Event.Revised
set_option autoImplicit false

section
variable (p : Loaded) (C : Cert)

/-- The type of the number that function `k` gives; nothing if it gives none. -/
def numRet (k : Nat) : Option Ty := let t := (S p).ret k; if (numCode t).isSome then some t else none

def Gives (k : Nat) (v : Val) : Prop := ∀ t, numRet p k = some t → IsNum t v

def intCalls : Calls where
  Ret := fun k _ v _ => Gives p k v
  ret := fun _ h => h
  other := {
    Pre := fun todo st => match todo with
      | .call j vs vars => j ∈ functionScope p ∧ vars = [] ∧ (∃ T, GoodMem (S p) T st) ∧ Args (fn p j).params ((S p).ty j) vs
      | .vars [] _ => True
      | _ => False
    Post := fun todo st v s => match todo with
      | .call j _ _ => Gives p j v
      | .vars [] _ => s = st
      | _ => True }
  entry := fun k g _ => ApartEntry (cx p C k) g ∧ ∀ x d q, ¬ g.outs x d q
  grow := by rintro k g g' ρ ⟨T,rfl,le⟩ ⟨h,o⟩; exact ⟨h.grow le,o⟩
  also := fun rest => ∀ j vs st v s, j ∈ functionScope p → vs.length = (fn p j).params.length → (∀ u ∈ vs, Simple u) → Above st.objs.length st →
    rest (.call j vs []) st = .ok (v,s) → Calm st.objs.length st s

abbrev IB : ScopedBoundary := B p C (intCalls p C)

abbrev NextOk (k i : Nat) : Prop := match (mev p C k i).by_ with
  | .any => PlainNext (IB p C) k i (mev p C k i) (at_ C k i)
  | .when [] false n => WhenNext (IB p C) k i (mev p C k i) (at_ C k i) n
  | _ => False

instance (k i : Nat) : Decidable (NextOk p C k i) := by unfold NextOk; split <;> infer_instance

abbrev InType (f : Fact) (x : Nat) (t : Ty) : Prop :=
  t.int = true ∧ (f.nums.span.any fun q => q.1 == .var x && decide (t.range.1 ≤ q.2.1 ∧ q.2.2 ≤ t.range.2)) = true

abbrev QuietOk (k i : Nat) : Prop :=
  let c := cx p C k
  c.f.gone.map (·.getD i []) = some [] ∧ Ok c ((cleanJ [] c) (reset (at_ C k i) i)).2 ∧ Ok c (judgeAfter c i (at_ C k i))

instance (k i : Nat) (w : W) (x : Option Nat) : Decidable (RetInt (IB p C) (pr p C) k i w x) := by
  cases x <;> (unfold RetInt; infer_instance)

def evOk (k i : Nat) (e : Base.Ev) : Bool := match e.what with
  | .def_ x .same [.num (.lit n)] => decide (DefInt (IB p C) (mfun p C k) k i e (at_ C k i) x n)
  | .def_ x .same [.num (.cut lo hi a)] => decide (DefNum (IB p C) (mfun p C k) k i e (at_ C k i) x lo hi a)
  | .put ⟨.var y,[]⟩ x => decide (PutInt (IB p C) (pr p C) (mfun p C k) k i (at_ C k i) y x)
  | .swap old ⟨.var y,[]⟩ x => decide (SwapInt (IB p C) (pr p C) k i (at_ C k i) old y x)
  | .call r (.fn j) args => decide (CallInt (IB p C) (pr p C) (mfun p C k) k i e (at_ C k i) r j args) &&
      (match numRet p j with | some t => decide (SameNum t (handTy (cx p C k) r)) | none => false) &&
      decide (args.length = (fn p j).params.length) &&
      (args.zip (fn p j).params).all fun q => decide (InType (fact C k i) q.1 ((S p).ty j q.2))
  | .ret x => decide (RetInt (IB p C) (pr p C) k i (at_ C k i) x) && (match numRet p k,x with
      | none,_ => true
      | some t,some y => decide (InType (fact C k i) y t ∧ SameNum t (handTy (cx p C k) y))
      | _,_ => false)
  | .join | .either | .head | .out | .point | .end_ [] | .turn [] | .fail [] => decide (QuietOk p C k i)
  | _ => false

def intFnOk (k : Nat) : Bool :=
  decide (EntryFact (S p) (cx p C k) (fn p k).params (fact C k 0)) && (List.range (fn p k).evs.size).all fun i =>
    !((fc C k).facts.getD i none).isSome || (decide (NextOk p C k i) && evOk p C k i (mev p C k i))

/-- Of each function, also one that nobody calls: it is one of whole numbers. -/
def intPrOk : Bool := (List.range p.fs.size).all fun k => (mfun p C k).solo.isEmpty && (mfun p C k).prim == .no &&
  (mfun p C k).evs.all (intEv (fun j => ((pr p C).funs[j]?).map (·.params.length)))

def intOk : Bool := intPrOk p C && (functionScope p).all (intFnOk p C) && (globs p).length == 1 &&
  (match globs p with | [.tup l] => l.length == 256 && l.all (fun | .junk => true | _ => false) | _ => false) &&
  (match (S p).glob 0 with | .arr 256 .u8 => true | _ => false)
end

section
variable {p : Loaded} {C : Cert}

theorem int_quiet : Quiet (IB p C) := ⟨fun _ _ => trivial,fun _ _ _ _ h => h⟩

theorem int_fn (h : intOk p C = true) {k i : Nat} (r : Reached p C k i) : NextOk p C k i ∧ evOk p C k i (mev p C k i) = true := by
  simp only [intOk,Bool.and_eq_true,List.all_eq_true] at h
  have f := h.1.1.1.2 k r.fun_
  simp only [intFnOk,Bool.and_eq_true,List.all_eq_true,List.mem_range] at f
  have e := f.2 i r.lt
  simpa only [r.known,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] using e

theorem int_entry_ok (h : intOk p C = true) {k : Nat} (hk : k ∈ functionScope p) : EntryFact (S p) (cx p C k) (fn p k).params (fact C k 0) := by
  simp only [intOk,Bool.and_eq_true,List.all_eq_true] at h
  have f := h.1.1.1.2 k hk
  simp only [intFnOk,Bool.and_eq_true] at f
  exact of_decide_eq_true f.1

theorem pr_lt {k : Nat} {f : Base.Fun} (h : (pr p C).funs[k]? = some f) : k < p.fs.size ∧ f = mfun p C k := by
  have : k < p.fs.size := by have := (List.getElem?_eq_some_iff.mp h).1; simpa [pr] using this
  rw [pr_fn this] at h; cases h; exact ⟨this,rfl⟩

theorem int_pr (h : intOk p C = true) : IntPr (pr p C) := by
  simp only [intOk,intPrOk,Bool.and_eq_true,List.all_eq_true,List.mem_range,List.isEmpty_iff,beq_iff_eq] at h
  have q := h.1.1.1.1
  refine ⟨fun k x => ?_,fun k f hf => ?_⟩
  · unfold Prog.solo
    cases e : (pr p C).funs[k]? with
    | none => rfl
    | some f => obtain ⟨hk,rfl⟩ := pr_lt e; simp [(q k hk).1.1]
  · obtain ⟨hk,rfl⟩ := pr_lt hf
    exact ⟨(q k hk).1.2,(q k hk).2⟩

theorem int_solo (h : intOk p C = true) (k x : Nat) : (pr p C).solo k x = false := (int_pr h).solo k x

theorem int_plain (h : intOk p C = true) (a : accepts p C = true) {k i : Nat} (r : Reached p C k i) :
    intEv (fun j => ((pr p C).funs[j]?).map (·.params.length)) (mev p C k i) = true :=
  ((int_pr h).ku k _ (pr_fn (fun_ok a r.fun_).1)).2 _ (List.mem_of_getElem? (ev_at r.lt))

theorem int_fresh (h : intOk p C = true) (a : accepts p C = true) {k i : Nat} (r : Reached p C k i) : (mev p C k i).anew = false := by
  have := int_plain h a r; simp only [intEv,Bool.and_eq_true,Bool.not_eq_true'] at this; exact this.2

theorem int_leads (h : intOk p C = true) {k i : Nat} (r : Reached p C k i) : Leads (IB p C) k i (mev p C k i) (at_ C k i) := by
  have n := (int_fn h r).1
  unfold NextOk at n
  split at n
  · exact n.leads
  · rename_i hb; exact n.leads hb hb
  · exact n.elim

theorem in_type {k i x : Nat} {t : Ty} {ρ : Env} {st : St} {g : Call} {n : Int} (ha : AtCore (cx p C k) g ρ st (fact C k i))
    (h : InType (fact C k i) x t) (hv : st.var ρ x = .ok (.int n)) : IsNum t (.int n) := by
  obtain ⟨h1,h2⟩ := h
  obtain ⟨q,hq,h3⟩ := List.any_eq_true.mp h2
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h3
  obtain ⟨ν,h4,h5,_⟩ := ha.cov.nums
  have := h5 q hq
  rw [h3.1,h4.1 x n hv] at this
  exact ⟨h1,n,rfl,Int.le_trans h3.2.1 this.1,Int.le_trans this.2 h3.2.2⟩

/-- The sites of one name, from those of its events. -/
theorem int_sites (a : accepts p C = true) {m : Theorems.Name} {Site : Rest → Nat → Nat → Env → St → Call → W → Type}
    (s : ∀ k i, Reached p C k i → Theorems.Do.name (mev p C k i).what = m → ∀ rest, (IB p C).inv.does rest → (IB p C).also rest → ∀ ρ st g,
      LiveMaskedCore (IB p C).M.S ((IB p C).M.cx k) g k ρ st ((IB p C).M.F k i) ((IB p C).M.pending k i) ((IB p C).M.dead k i) → (IB p C).entry k g ρ →
      (IB p C).Names k i ρ st → ∃ w, Nonempty (Site rest k i ρ st g w)) : EventSites (IB p C) (pr p C) m Site := by
  intro rest ih also k i ρ st g hk hm live ent names
  exact s k i (reached a hk live) (what_ev a hk hm) rest ih also ρ st g live ent names

theorem int_none (h : intOk p C = true) (a : accepts p C = true) {m : Theorems.Name} {Site : Rest → Nat → Nat → Env → St → Call → W → Type}
    (hm : m ∈ [Theorems.Name.begin_,.fill,.look,.aim,.tag,.change,.check,.size,.open_,.drop]) : EventSites (IB p C) (pr p C) m Site :=
  int_sites a fun k i r hn => by
    have ok := (int_fn h r).2
    exfalso; subst hn
    unfold evOk at ok
    split at ok <;> rename_i hw <;> first | (cases ok; done) | (rw [hw] at hm; simp [Theorems.Do.name] at hm)

theorem int_call (h : intOk p C = true) (a : accepts p C = true) : (IB p C).KeepsCall (pr p C) := by
  intro rest n ih _ k args vars st hp
  obtain ⟨hk,rfl,⟨T,good⟩,given⟩ := hp
  have kl := fun_ok a hk
  have f := kl.2
  simp only [funOk,entryOk,Bool.and_eq_true,Option.isNone_iff_eq_none,List.all_eq_true,List.contains_iff_mem,decide_eq_true_eq] at f
  have bound := f.1.2.1.1.1.2
  have lit := f.1.2.1.1.2
  have nodup := f.1.2.1.2
  obtain ⟨h1,h2⟩ := int_entry (int_entry_ok h hk) rfl (fun _ => rfl) rfl good given (dead C k 0)
  have pre : (IB p C).inv.Pre (.ev k 0 (params (fn p k).params args {st with asked := none} []).2)
      (params (fn p k).params args {st with asked := none} []).1 := by
    refine ⟨hk,⟨fun x hx => ?_,fun x n hx => by rw [show (IB p C).lit k 0 = none from lit] at hx; cases hx⟩,_,⟨h1,h2,fun _ h => by cases h⟩,
      ⟨⟨fun _ h => h.elim,fun _ _ _ _ _ h => h.elim,fun _ _ _ _ h => h.elim fun _ h => h.1.elim⟩,fun _ _ _ h => h⟩⟩
    obtain ⟨j,hj⟩ := List.getElem?_of_mem (bound x hx)
    exact ⟨_,(params_look (fn p k).params args {st with asked := none} [] nodup given.size).1 j x hj⟩
  have hh := ih _ _ pre
  have any : ((mfun p C k).mine.any fun x => ([] : Env).any (·.1 == x)) = false := by simp
  have same : {(params (fn p k).params args st []).1 with asked := none} = (params (fn p k).params args {st with asked := none} []).1 ∧
      (params (fn p k).params args st []).2 = (params (fn p k).params args {st with asked := none} []).2 := by
    have : ∀ (l : List Nat) (vs : List Val) (st : St) (ρ : Env),
        {(params l vs st ρ).1 with asked := none} = (params l vs {st with asked := none} ρ).1 ∧
        (params l vs st ρ).2 = (params l vs {st with asked := none} ρ).2 := by
      intro l
      induction l with
      | nil => intro _ _ _; exact ⟨rfl,rfl⟩
      | cons x l ih =>
        intro vs st ρ
        cases vs with
        | nil => exact ⟨rfl,rfl⟩
        | cons v vs => exact ih vs (Base.new st ρ x v).1 (Base.new st ρ x v).2
    exact this _ _ _ _
  have e : step (pr p C) rest n (.call k args []) st =
      (rest (.ev k 0 (params (fn p k).params args {st with asked := none} []).2) (params (fn p k).params args {st with asked := none} []).1).bind
        fun (v,s) => .ok (v,{s with asked := st.asked}) := by
    have prim : (mfun p C k).prim = .no := ((int_pr h).ku k _ (pr_fn kl.1)).1
    have asked : (params (fn p k).params args st []).1.asked = st.asked := by rw [params_objs _ _ _ _ given.size]
    simp only [step,pr_fn kl.1,prim,any,Bool.false_eq_true,ite_false]
    rw [← same.1,← same.2,← asked]
    rfl
  rw [e]
  cases hr : rest (.ev k 0 (params (fn p k).params args {st with asked := none} []).2) (params (fn p k).params args {st with asked := none} []).1 with
  | bad why => rw [hr] at hh; exact hh
  | stop => trivial
  | ok out =>
    obtain ⟨v,s⟩ := out
    rw [hr] at hh
    exact hh _ ⟨h1,h2,fun _ h => by cases h⟩ ⟨⟨fun _ h => h.elim,fun _ _ _ _ _ h => h.elim,fun _ _ _ _ h => h.elim fun _ h => h.1.elim⟩,fun _ _ _ h => h⟩

theorem int_runs (h : intOk p C = true) (a : accepts p C = true) (n : Nat) : (intCalls p C).also (Base.run (pr p C) n) := fun _ _ _ _ _ hj hl hs ha hr =>
  ((run_keeps (int_pr h) n).call (pr_fn (fun_ok a hj).1) hl hs ha hr).1

theorem int_start (h : intOk p C = true) (a : accepts p C = true) (orc : List Nat) :
    (intCalls p C).other.Pre (.call (main p) [] []) { objs := (pr p C).globs.map fun v => { val := v }, orc := orc } := by
  simp only [intOk,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨_,len⟩,raw⟩,ty⟩ := h
  have gl : globs p = [rawObj] := by
    split at raw
    · rename_i l e
      simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at raw
      rw [e]; congr 2
      refine List.eq_replicate_iff.mpr ⟨raw.1,fun b hb => ?_⟩
      have := raw.2 b hb
      split at this
      · rfl
      · cases this
    · cases raw
  have gt : (S p).glob 0 = rawTy := by split at ty <;> first | assumption | cases ty
  have gn : (S p).globs = 1 := by rw [← len]; simp [S,globs]
  have st : ({ objs := (pr p C).globs.map fun v => { val := v }, orc := orc } : St) = mainSt orc := by simp [pr,gl,mainSt]
  rw [st]
  refine ⟨(main_in a).1,rfl,⟨_,GoodMem.main gn gt orc⟩,?_⟩
  rw [(main_in a).2]
  exact ⟨List.nodup_nil,rfl,fun j x v h => by simp at h⟩

theorem int_left (h : intOk p C = true) (a : accepts p C = true) : Left p C (intCalls p C) where
  quiet := int_quiet
  env := fun _ _ h => h
  alsoSame := fun same h j vs st v s hj hl hs ha hr => h j vs st v s hj hl hs ha ((same _ _ fun _ _ _ e => by cases e).trans hr)
  runs := int_runs h a
  start := int_start h a
  callStep := int_call h a
  cleanStep := by
    intro rest n _ _ st
    refine ⟨fun l hp => hp.elim,fun l ρ hp => ?_⟩
    cases l with
    | nil => rfl
    | cons x r => exact hp.elim
  clean := fun rest ih _ k i ρ st g w r _ => by rw [(int_leads h r).gone]; exact clean_none int_quiet ih
  guard := fun k i r ρ => (int_leads h r).guard ρ
  selected := fun k i r _ ρ => (int_leads h r).selected ρ
  begin_ := int_none h a (by decide)
  fill := int_none h a (by decide)
  look := int_none h a (by decide)
  aim := int_none h a (by decide)
  tag := int_none h a (by decide)
  change := int_none h a (by decide)
  check := int_none h a (by decide)
  size := int_none h a (by decide)
  open_ := int_none h a (by decide)
  drop := int_none h a (by decide)
  def_ := int_sites a fun k i r hn rest ih _ ρ st g live ent names => by
    have ok := (int_fn h r).2
    unfold evOk at ok
    split at ok <;> rename_i hw <;> first | (rw [hw] at hn; cases hn; done) | skip
    · exact ⟨_,def_int_site int_quiet (fun _ _ h => h.1) (pr_fn (fun_ok a r.fun_).1) (ev_at r.lt) hw hw rfl (int_leads h r)
        (of_decide_eq_true ok) rest ih ρ st g live ent⟩
    · exact ⟨_,def_num_site int_quiet (fun _ _ h => h.1) (pr_fn (fun_ok a r.fun_).1) (ev_at r.lt) hw hw rfl (int_leads h r)
        (of_decide_eq_true ok) rest ih ρ st g live ent⟩
    · cases ok
  put := int_sites a fun k i r hn rest ih _ ρ st g live ent names => by
    have ok := (int_fn h r).2
    unfold evOk at ok
    split at ok <;> rename_i hw <;> first | (rw [hw] at hn; cases hn; done) | skip
    · exact ⟨_,put_int_site int_quiet (fun _ _ h => h.1) (pr_fn (fun_ok a r.fun_).1) (ev_at r.lt) hw (int_fresh h a r) hw rfl (int_leads h r)
        (of_decide_eq_true ok) rest ih ρ st g live ent names⟩
    · cases ok
  swap := int_sites a fun k i r hn rest ih _ ρ st g live ent names => by
    have ok := (int_fn h r).2
    unfold evOk at ok
    split at ok <;> rename_i hw <;> first | (rw [hw] at hn; cases hn; done) | skip
    · exact ⟨_,swap_int_site int_quiet (fun _ _ h => h) (pr_fn (fun_ok a r.fun_).1) (ev_at r.lt) hw (int_fresh h a r) hw rfl (int_leads h r)
        (of_decide_eq_true ok) rest ih ρ st g live ent names⟩
    · cases ok
  ret := int_sites a fun k i r hn rest ih _ ρ st g live ent names => by
    have ok := (int_fn h r).2
    have hg : (mev p C k i).gone = [] := (int_leads h r).gone
    unfold evOk at ok
    split at ok <;> rename_i hw <;> first | (rw [hw] at hn; cases hn; done) | skip
    · rename_i x
      simp only [Bool.and_eq_true] at ok
      refine ⟨_,ret_int_site int_quiet (pr_fn (fun_ok a r.fun_).1) (ev_at r.lt) hw hg hw rfl (of_decide_eq_true ok.1) ?_ rest ih live⟩
      intro g' v grown hv pay _ live' t ht
      have ok2 := ok.2
      cases x with
      | none => rw [ht] at ok2; cases ok2
      | some y =>
        rw [ht] at ok2
        have ok2 : InType (fact C k i) y t ∧ SameNum t (handTy (cx p C k) y) := of_decide_eq_true ok2
        have ha : AtCore (cx p C k) g ρ st (fact C k i) := live.1
        obtain ⟨_,fit,_⟩ := pay
        have num : numeric (handTy (cx p C k) y) := ok2.2.eq ▸ .inl ok2.1.1
        have hv : st.hand ρ y false = .ok (v,st) := by have := hv; simp only [retHand,int_solo h] at this; exact this
        have val := numeric_val fit num
        have hy := (hand_num hv (by rcases val with rfl | ⟨n,rfl⟩ <;> rfl)).1
        rcases val with rfl | ⟨n,rfl⟩
        · obtain ⟨o,b,ho,_⟩ := Ku.Cover.var_ok ρ st hy
          refine absurd hy (live.2.1.settled y o ho ?_)
          rw [(ha.typ.vars y o ho).1]; exact num
        · exact in_type ha ok2.1 hy
    · cases ok
  call := int_sites a fun k i r hn rest ih also ρ st g live ent names => by
    have ok := (int_fn h r).2
    unfold evOk at ok
    split at ok <;> rename_i hw <;> first | (rw [hw] at hn; cases hn; done) | skip
    · rename_i x j args
      simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨⟨ok,res⟩,len⟩,given⟩ := ok
      have hj : j ∈ functionScope p := ok.2.2.1
      have links : CallLinks (IB p C) k i j (handTy ((IB p C).M.cx k) x) args := by
        refine ⟨fun _ _ h => h,?_,?_,?_⟩
        · intro g ρ st vs ha good hl all
          have f := (fun_ok a hj).2
          simp only [funOk,entryOk,Bool.and_eq_true,decide_eq_true_eq] at f
          refine ⟨hj,rfl,⟨_,good⟩,f.1.2.1.2,hl.trans len,?_⟩
          intro n x v hx hv
          have lt := (List.getElem?_eq_some_iff.mp hx).1
          have ha' : args[n]? = some args[n] := List.getElem?_eq_getElem (len ▸ lt)
          obtain ⟨m,h1,h2⟩ := all n _ ha'
          rw [hv] at h1; cases h1
          have := List.all_eq_true.mp given (args[n],x) (List.mem_of_getElem? (i := n) (by simp [List.getElem?_zip_eq_some,ha',hx]))
          exact in_type ha (of_decide_eq_true this) h2
        · intro vs st v s hp
          cases ht : numRet p j with
          | none => rw [ht] at res; cases res
          | some t =>
            rw [ht] at res
            have := (of_decide_eq_true res : SameNum t _).eq
            exact this ▸ hp t ht
        · intro rest vs st v s also hl hs ha hr
          exact also j vs st v s hj (hl.trans len) hs ha hr
      exact ⟨_,call_int_site int_quiet links (pr_fn (fun_ok a r.fun_).1) (ev_at r.lt) hw hw rfl (int_leads h r)
        ok rest ih also ρ st g live ent⟩
    · cases ok
  ends := by
    intro rest ih also k i ρ st g m hk hm hc live ent names
    have r := reached a hk live
    have hn := what_ev a hk hm
    subst hn
    have ok := (int_fn h r).2
    unfold evOk at ok
    split at ok <;> rename_i hw <;> first | (rw [hw] at hc; cases hc; done) | skip
    all_goals first
      | (obtain ⟨h1,h2,h3⟩ := of_decide_eq_true ok
         exact ⟨_,end_site int_quiet (pr_fn (fun_ok a r.fun_).1) (ev_at r.lt) (by first | exact .inl ⟨hw,hw⟩ | exact .inr (.inl ⟨hw,hw⟩) | exact .inr (.inr ⟨hw,hw⟩)) rfl (int_leads h r) rfl h1 h2 h3 rest ih ρ st g⟩)
      | cases ok

end

/-- **A program of whole numbers that the judge takes does not break.** Nothing is left open here. -/
theorem first_int {p : Loaded} {C : Cert} (takes : accepts p C = true) (scope : Scope p = true) (ints : intOk p C = true) : Right (pr p C) (main p) :=
  first_right takes scope fun _ a => int_left ints a

#print axioms first_int

end Ku.First
