import Ku.EventIntSwap

/-! # Programs of whole numbers

A program whose variables are all whole numbers, with calls, loops and `replace`. What the judge says at each event is written down in
it (`IntFn.facts`); `IntProg.Checked` checks by computation that the judge itself goes from one of these facts to the next. Then all that
`FLocalContracts` asks for is so, and the program does not break: `int_right`, with no other hypothesis.

It is no new judge: it shows that the conditions of F can be met together, by loops and calls too. -/

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit false

structure IntFn where
  params : List Nat := []
  types : Array Ty := #[]
  evs : List Base.Ev := []
  /-- what the judge knows at each event -/
  facts : List Fact := []
  /-- the names that stand for something there -/
  bound : List (List Nat) := []
  lit : List (Option (Nat × Int)) := []
  /-- the type of the result, if there is one -/
  ret : Option Ty := none
  sum : Judge.Sum := {}

abbrev IntProg := List IntFn

namespace IntProg

def fn (p : IntProg) (k : Nat) : IntFn := (p[k]?).getD {}

def D : Defs := {structs := #[],enums := #[],globals := #[],sigs := #[]}

def mf (f : IntFn) : Base.Fun := {params := f.params,evs := f.evs}

def pr (p : IntProg) : Prog := {funs := p.map mf,globs := [rawObj]}

def jf (f : IntFn) : FunI :=
  { name := "", evs := (f.evs.map fun e => {what := e.what,to := e.to,by_ := e.by_}).toArray, types := f.types,
    mine := f.types.map fun _ => true, params := f.params, gone := some (f.evs.map fun _ => []).toArray }

def cx (p : IntProg) (k : Nat) : Cx :=
  {D,fs := (p.map jf).toArray,code := id,t := {sums := (p.map (·.sum)).toArray,globs := #[{}],gets := (p.map fun _ => []).toArray},
   me := k,f := jf (p.fn k),o := {atUse := true},nums := true}

def S (p : IntProg) : World :=
  {D,ty := fun k x => (p.fn k).types.getD x .void,params := fun k => (p.fn k).params.map fun x => (p.fn k).types.getD x .void,
   ret := fun k => (p.fn k).ret.getD .void,globs := 1,glob := fun _ => rawTy}

def fact (p : IntProg) (k i : Nat) : Fact := ((p.fn k).facts[i]?).getD {vs := #[]}

/-- What function `k` gives. -/
def Gives (p : IntProg) (k : Nat) (v : Val) : Prop := ∀ t, (p.fn k).ret = some t → IsNum t v

def M (p : IntProg) : MaskForm :=
  {S := p.S,cx := p.cx,F := p.fact,dead := fun _ _ => [],Ret := fun k _ v _ => p.Gives k v,ret := fun _ h => h,pending := fun _ _ => none}

def other (p : IntProg) : Theorems.Inv where
  Pre := fun todo st => match todo with
    | .call j vs vars => j < p.length ∧ vars = [] ∧ (∃ T, GoodMem p.S T st) ∧ Args (p.fn j).params (p.S.ty j) vs
    | .vars [] _ => True
    | _ => False
  Post := fun todo st v s => match todo with
    | .call j _ _ => p.Gives j v
    | .vars [] _ => s = st
    | _ => True

def B (p : IntProg) : ScopedBoundary where
  M := p.M; scope := List.range p.length; other := p.other
  entry := fun k g _ => ApartEntry (p.cx k) g ∧ ∀ x d q, ¬ g.outs x d q
  grow := by rintro k g g' ρ ⟨T,rfl,le⟩ ⟨h,o⟩; exact ⟨h.grow le,o⟩
  bound := fun k i => ((p.fn k).bound[i]?).getD []
  lit := fun k i => ((p.fn k).lit[i]?).getD none
  also := fun rest => ∀ j vs st v s, j < p.length → vs.length = (p.fn j).params.length → (∀ u ∈ vs, Simple u) → Above st.objs.length st →
    rest (.call j vs []) st = .ok (v,s) → Calm st.objs.length st s

/-! ## The checks -/

abbrev NextOk (p : IntProg) (k i : Nat) (e : Base.Ev) : Prop := match e.by_ with
  | .any => PlainNext p.B k i e {f := p.fact k i}
  | .when [] false n => WhenNext p.B k i e {f := p.fact k i} n
  | _ => False

instance (p : IntProg) (k i : Nat) (e : Base.Ev) : Decidable (NextOk p k i e) := by unfold NextOk; split <;> infer_instance

/-- Variable `x` holds a number of type `t`, by what is known. -/
abbrev InType (f : Fact) (x : Nat) (t : Ty) : Prop :=
  t.int = true ∧ (f.nums.span.any fun q => q.1 == .var x && decide (t.range.1 ≤ q.2.1 ∧ q.2.2 ≤ t.range.2)) = true

abbrev QuietOk (p : IntProg) (k i : Nat) : Prop :=
  let c := p.cx k
  c.f.gone.map (·.getD i []) = some [] ∧ Ok c ((cleanJ [] c) (reset {f := p.fact k i} i)).2 ∧ Ok c (judgeAfter c i {f := p.fact k i})

instance (p : IntProg) (k i : Nat) (w : W) (x : Option Nat) : Decidable (RetInt p.B p.pr k i w x) := by
  cases x <;> (unfold RetInt; infer_instance)

def evOk (p : IntProg) (k i : Nat) (e : Base.Ev) : Bool := match e.what with
  | .def_ x .same [.num (.lit n)] => decide (DefInt p.B (mf (p.fn k)) k i e {f := p.B.M.F k i} x n)
  | .def_ x .same [.num (.cut lo hi a)] => decide (DefNum p.B (mf (p.fn k)) k i e {f := p.B.M.F k i} x lo hi a)
  | .put ⟨.var y,[]⟩ x => decide (PutInt p.B p.pr (mf (p.fn k)) k i {f := p.B.M.F k i} y x)
  | .swap old ⟨.var y,[]⟩ x => decide (SwapInt p.B p.pr k i {f := p.B.M.F k i} old y x)
  | .call r (.fn j) args => decide (CallInt p.B p.pr (mf (p.fn k)) k i e {f := p.B.M.F k i} r j args) &&
      (match (p.fn j).ret with | some t => decide (SameNum t (handTy (p.cx k) r)) | none => false) &&
      decide (args.length = (p.fn j).params.length) &&
      (args.zip (p.fn j).params).all fun q => decide (InType (p.fact k i) q.1 (p.S.ty j q.2))
  | .ret x => decide (RetInt p.B p.pr k i {f := p.B.M.F k i} x) && (match (p.fn k).ret,x with
      | none,_ => true
      | some t,some y => decide (InType (p.fact k i) y t ∧ SameNum t (handTy (p.cx k) y))
      | _,_ => false)
  | .join | .either | .head | .out | .point | .end_ [] | .turn [] | .fail [] => decide (QuietOk p k i)
  | _ => false

def isLit (e : Base.Ev) (x : Nat) (n : Int) : Bool := e.gone.isEmpty && isAny e.by_ && match e.what with
  | .def_ y .same [.num (.lit m)] => y == x && m == n
  | _ => false

def namesOk (p : IntProg) (k i : Nat) (e : Base.Ev) : Bool := e.to.all fun t =>
  (p.B.bound k t).all (fun x => (p.B.bound k i).contains x || (binds e.what).contains x) &&
  match p.B.lit k t with | some (x,n) => isLit e x n | none => true

def eventOk (p : IntProg) (k i : Nat) : Bool :=
  let e := ((p.fn k).evs[i]?).getD {what := .join,to := []}
  intEv (fun j => (p.pr.funs[j]?).map (·.params.length)) e && namesOk p k i e && decide (NextOk p k i e) && evOk p k i e

abbrev fnOk (p : IntProg) (k : Nat) : Prop :=
  EntryFact p.S (p.cx k) (p.fn k).params (p.fact k 0) ∧ (p.fn k).params.Nodup ∧ (p.fn k).facts.length = (p.fn k).evs.length ∧
  (∀ x ∈ p.B.bound k 0, x ∈ (p.fn k).params) ∧ p.B.lit k 0 = none ∧
  ∀ i ∈ List.range (p.fn k).evs.length, eventOk p k i = true

instance (p : IntProg) (k : Nat) : Decidable (fnOk p k) := by
  have a : Decidable (EntryFact p.S (p.cx k) (p.fn k).params (p.fact k 0)) := inferInstance
  have b : Decidable (p.B.lit k 0 = none) := inferInstance
  have d : Decidable (∀ x ∈ p.B.bound k 0, x ∈ (p.fn k).params) := inferInstance
  unfold fnOk; infer_instance

abbrev Checked (p : IntProg) : Prop := (0 < p.length ∧ (p.fn 0).params = []) ∧ ∀ k ∈ List.range p.length, fnOk p k

/-! ## What follows from them -/

section

variable {p : IntProg}

theorem fn_some {k : Nat} (h : k < p.length) : p[k]? = some (p.fn k) := by
  unfold fn; rw [List.getElem?_eq_getElem h]; rfl

theorem pr_fn {k : Nat} (h : k < p.length) : p.pr.funs[k]? = some (mf (p.fn k)) := by
  simp only [pr,List.getElem?_map,fn_some h,Option.map_some]

theorem pr_lt {k : Nat} {f : Base.Fun} (h : p.pr.funs[k]? = some f) : k < p.length ∧ f = mf (p.fn k) := by
  have : k < p.length := by
    have := (List.getElem?_eq_some_iff.mp h).1
    simpa [pr] using this
  rw [pr_fn this] at h; cases h; exact ⟨this,rfl⟩

theorem solo (k x : Nat) : p.pr.solo k x = false := by
  unfold Prog.solo
  cases h : p.pr.funs[k]? with
  | none => rfl
  | some f => obtain ⟨_,rfl⟩ := pr_lt h; rfl

theorem quiet : Quiet p.B := ⟨fun _ _ => trivial,fun _ _ _ _ h => h⟩

theorem judge_ev {k i : Nat} {e : Base.Ev} (h : (p.fn k).evs[i]? = some e) :
    (p.B.M.cx k).f.evs.getD i default = {what := e.what,to := e.to,by_ := e.by_} := by
  show ((p.fn k).evs.map _).toArray.getD i default = _
  simp [Array.getD_eq_getD_getElem?,h]

theorem isAny_eq' {b : Pick} (h : isAny b = true) : b = .any := isAny_eq h

theorem next_leads {k i : Nat} {e : Base.Ev} (he : (p.fn k).evs[i]? = some e) (h : NextOk p k i e) :
    Leads p.B k i e {f := p.B.M.F k i} := by
  unfold NextOk at h
  split at h
  · exact h.leads
  · rename_i hb; exact h.leads hb (by rw [judge_ev he]; exact hb)
  · exact h.elim

structure Here (p : IntProg) (k i : Nat) (e : Base.Ev) : Prop where
  lt : k < p.length
  he : (p.fn k).evs[i]? = some e
  plain : intEv (fun j => (p.pr.funs[j]?).map (·.params.length)) e = true
  names : namesOk p k i e = true
  next : Leads p.B k i e {f := p.B.M.F k i}
  ok : evOk p k i e = true

theorem Here.fresh {k i : Nat} {e : Base.Ev} (h : Here p k i e) : e.anew = false := by
  have := h.plain; simp only [intEv,Bool.and_eq_true,Bool.not_eq_true'] at this; exact this.2

theorem here {k i : Nat} {e : Base.Ev} (h : p.Checked) (hk : k < p.length) (he : (p.fn k).evs[i]? = some e) : Here p k i e := by
  have hi := (List.getElem?_eq_some_iff.mp he).1
  have hh := (h.2 k (List.mem_range.mpr hk)).2.2.2.2.2 i (List.mem_range.mpr hi)
  simp only [eventOk,he,Option.getD_some,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := hh
  exact ⟨hk,he,h1,h2,next_leads he h3,h4⟩

theorem int_pr (h : p.Checked) : IntPr p.pr := by
  refine ⟨solo,fun k f hf => ?_⟩
  obtain ⟨hk,rfl⟩ := pr_lt hf
  refine ⟨rfl,fun e he => ?_⟩
  obtain ⟨i,hi⟩ := List.getElem?_of_mem he
  exact (here h hk hi).plain

theorem what_ev {k i : Nat} {m : Theorems.Name} (hk : k < p.length) (h : Theorems.what p.pr k i = some m) :
    ∃ e, (p.fn k).evs[i]? = some e ∧ Theorems.Do.name e.what = m := by
  unfold Theorems.what at h
  rw [pr_fn hk] at h
  cases he : (p.fn k).evs[i]? with
  | none => simp [mf,he] at h
  | some e => exact ⟨e,rfl,by simpa [mf,he] using h⟩

/-- The sites of one name, from those of its events. -/
theorem sites_of (h : p.Checked) {m : Theorems.Name} {Site : Rest → Nat → Nat → Env → St → Call → W → Type}
    (s : ∀ k i e, Here p k i e → Theorems.Do.name e.what = m → ∀ rest, p.B.inv.does rest → p.B.also rest → ∀ ρ st g,
      LiveMaskedCore p.B.M.S (p.B.M.cx k) g k ρ st (p.B.M.F k i) (p.B.M.pending k i) (p.B.M.dead k i) → p.B.entry k g ρ →
      p.B.Names k i ρ st → ∃ w, Nonempty (Site rest k i ρ st g w)) : EventSites p.B p.pr m Site := by
  intro rest ih also k i ρ st g hk hm live ent names
  have hk := List.mem_range.mp hk
  obtain ⟨e,he,hn⟩ := what_ev hk hm
  exact s k i e (here h hk he) hn rest ih also ρ st g live ent names

theorem no_sites (h : p.Checked) {m : Theorems.Name} {Site : Rest → Nat → Nat → Env → St → Call → W → Type}
    (no : ∀ e, Theorems.Do.name e.what = m → ∀ k i, evOk p k i e ≠ true) : EventSites p.B p.pr m Site :=
  sites_of h fun k i e hh hn => absurd hh.ok (no e hn k i)

theorem steady (h : p.Checked) : Steady p.B p.pr where
  env := fun _ _ h => h
  bound := by
    intro k i fn e t x hk hf he ht hx
    obtain ⟨hk,rfl⟩ := pr_lt hf
    have hh := (here h hk he).names
    have := List.all_eq_true.mp hh t ht
    simp only [Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at this
    exact this.1 x hx
  lit := by
    intro k i fn e t x n hk hf he ht hx
    obtain ⟨hk,rfl⟩ := pr_lt hf
    have hh := (here h hk he).names
    have := List.all_eq_true.mp hh t ht
    simp only [Bool.and_eq_true,hx] at this
    have hl := this.2
    unfold isLit at hl
    simp only [Bool.and_eq_true,List.isEmpty_iff] at hl
    obtain ⟨⟨h1,h2⟩,h3⟩ := hl
    split at h3
    · rename_i hw
      simp only [Bool.and_eq_true,beq_iff_eq] at h3
      obtain ⟨rfl,rfl⟩ := h3
      exact ⟨hw,h1,isAny_eq h2⟩
    · cases h3
  quiet := quiet
  also := fun same h j vs st v s hj hl hs ha hr => h j vs st v s hj hl hs ha ((same _ _ fun _ _ _ e => by cases e).trans hr)

theorem runs (h : p.Checked) (n : Nat) : p.B.also (Base.run p.pr n) := fun _ _ _ _ _ hj hl hs ha hr =>
  ((run_keeps (int_pr h) n).call (pr_fn hj) hl hs ha hr).1

theorem there (h : p.Checked) : Theorems.there p.pr p.B.inv := by
  intro k i ρ st hp
  obtain ⟨hk,_,g,hl,_⟩ := hp
  have hk := List.mem_range.mp hk
  by_cases hi : i < (p.fn k).evs.length
  · have he : (p.fn k).evs[i]? = some (p.fn k).evs[i] := List.getElem?_eq_getElem hi
    unfold Theorems.what
    rw [pr_fn hk]
    simp [mf,he]
  · have a : AtCore (p.B.M.cx k) g ρ st (p.fact k i) := hl.1
    obtain ⟨m,hm,_⟩ := a.cov.made
    have len := (h.2 k (List.mem_range.mpr hk)).2.2.1
    have : (p.fn k).facts[i]? = none := List.getElem?_eq_none (by omega)
    simp [fact,this] at hm

theorem callStep (h : p.Checked) : p.B.KeepsCall p.pr := by
  intro rest n ih _ k args vars st hp
  obtain ⟨hk,rfl,⟨T,good⟩,given⟩ := hp
  obtain ⟨entry,nodup,_,bound,lit,_⟩ := h.2 k (List.mem_range.mpr hk)
  obtain ⟨h1,h2⟩ := int_entry entry rfl (fun _ => rfl) rfl good given []
  have pre : p.B.inv.Pre (.ev k 0 (params (p.fn k).params args {st with asked := none} []).2)
      (params (p.fn k).params args {st with asked := none} []).1 := by
    refine ⟨List.mem_range.mpr hk,⟨fun x hx => ?_,fun x n hx => by rw [lit] at hx; cases hx⟩,_,⟨h1,h2,fun _ h => by cases h⟩,
      ⟨⟨fun _ h => h.elim,fun _ _ _ _ _ h => h.elim,fun _ _ _ _ h => h.elim fun _ h => h.1.elim⟩,fun _ _ _ h => h⟩⟩
    obtain ⟨j,hj⟩ := List.getElem?_of_mem (bound x hx)
    exact ⟨_,(params_look (p.fn k).params args {st with asked := none} [] nodup given.size).1 j x hj⟩
  have hh := ih _ _ pre
  have any : ((mf (p.fn k)).mine.any fun x => ([] : Env).any (·.1 == x)) = false := by simp
  have same : {(params (p.fn k).params args st []).1 with asked := none} = (params (p.fn k).params args {st with asked := none} []).1 ∧
      (params (p.fn k).params args st []).2 = (params (p.fn k).params args {st with asked := none} []).2 := by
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
  have e : step p.pr rest n (.call k args []) st =
      (rest (.ev k 0 (params (p.fn k).params args {st with asked := none} []).2) (params (p.fn k).params args {st with asked := none} []).1).bind
        fun (v,s) => .ok (v,{s with asked := st.asked}) := by
    have prim : (mf (p.fn k)).prim = .no := rfl
    have asked : (params (p.fn k).params args st []).1.asked = st.asked := by rw [params_objs _ _ _ _ given.size]
    simp only [step,pr_fn hk,prim,any,Bool.false_eq_true,ite_false]
    rw [← same.1,← same.2,← asked]
    rfl
  rw [e]
  cases hr : rest (.ev k 0 (params (p.fn k).params args {st with asked := none} []).2) (params (p.fn k).params args {st with asked := none} []).1 with
  | bad why => rw [hr] at hh; exact hh
  | stop => trivial
  | ok out =>
    obtain ⟨v,s⟩ := out
    rw [hr] at hh
    exact hh _ ⟨h1,h2,fun _ h => by cases h⟩ ⟨⟨fun _ h => h.elim,fun _ _ _ _ _ h => h.elim,fun _ _ _ _ h => h.elim fun _ h => h.1.elim⟩,fun _ _ _ h => h⟩

theorem cleanStep : p.B.KeepsClean p.pr := by
  intro rest n _ _ st
  refine ⟨fun l hp => hp.elim,fun l ρ hp => ?_⟩
  cases l with
  | nil => rfl
  | cons x r => exact hp.elim

end
end IntProg
end Ku.Event.Revised
