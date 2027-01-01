import Ku.EventAssignGrow
/-! # A whole number goes into a variable

What `def`, `put`, `swap` and `call` ask of marks and numbers behind an assignment (`Aside`) is an honest condition on the two
facts of the judge when the value is a whole number: it leads nowhere and owns nothing. `carriesMarks` and `carriesNums` check
the facts, `aside_int_old`/`aside_int_new` do the rest, for any state that the boundary lets through. -/
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- From `st` to `s` nothing happened but that `x` is the number `n` now. -/
structure IntSet (g g' : Call) (ρ ρ' : Env) (st s : St) (x : Nat) (n : Int) : Prop where
  start : g'.start = g.start
  back : ∀ l v, l ≠ .text → Lies g' ρ' s l v → (refs v = [] ∧ v.owned = []) ∨ (l ≠ .var x ∧ Lies g ρ st l v)
  arena : ∀ (i : Nat) (b : Obj) (a : Nat), s.objs[i]? = some b → b.arena = some a →
    ∃ b0 : Obj, st.objs[i]? = some b0 ∧ b0.arena = some a
  is_ : ∀ l o, l ≠ .text → Is g ρ st l o → Is g' ρ' s l o
  last : s.last = st.last
  self : s.var ρ' x = .ok (.int n)
  var : ∀ y v, y ≠ x → s.var ρ' y = .ok v → st.var ρ y = .ok v

/-- Who is young, and who is known to be sure, loses nothing by it that matters. -/
def carriesMark (x : Nat) (m m' : MF) : Bool :=
  m'.var == m.var && m'.arenas == m.arenas && m.young.all (fun l => l == .var x || m'.young.contains l) &&
    m'.sure.all (fun y => y == x || m.sure.contains y)

def carriesMarks (x : Nat) (f f' : Fact) : Bool :=
  decide (x < START) && arenaNamesCheck f &&
    f.marks.all (fun m => m.var == x || f'.marks.any (carriesMark x m)) && (f'.last == f.last || f'.last.isEmpty)

theorem carriesMark_use {m m' : MF} (h : carriesMark x m m' = true) : m'.var = m.var ∧ m'.arenas = m.arenas ∧
    (∀ l ∈ m.young, l ≠ .var x → l ∈ m'.young) ∧ (∀ y ∈ m'.sure, y ≠ x → y ∈ m.sure) := by
  simp only [carriesMark,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at h
  exact ⟨h.1.1.1,h.1.1.2,fun l hl hn => (h.1.2 l hl).resolve_left hn,fun y hy hn => (h.2 y hy).resolve_left hn⟩

theorem IntSet.ofNode (h : IntSet g g' ρ ρ' st s x n) (r : Ref) (ho : OfNode s r) : OfNode st r := by
  obtain ⟨b,hb,ha⟩ := ho
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨b0,h1,h2⟩ := h.arena _ b a hb ha
  exact ⟨b0,h1,by rw [h2]; rfl⟩

theorem IntSet.of (h : IntSet g g' ρ ρ' st s x n) (r : Ref) (ho : Of s a since r) : Of st a since r := by
  obtain ⟨h0,b,hb,ha⟩ := ho
  obtain ⟨b0,h1,h2⟩ := h.arena _ b a hb ha
  exact ⟨h0,b0,h1,h2⟩

theorem nameOf_lt {x : Nat} (hx : x < START) (h : nameOf l = some x) : l = .var x := by
  cases l <;> simp only [nameOf,GLOB,Option.some.injEq,reduceCtorEq] at h
  · rw [h]
  · simp only [START] at hx; omega

theorem marks_int {f f' : Fact} (h : IntSet g g' ρ ρ' st s x n) (cov : Cov g ρ st f) (check : carriesMarks x f f' = true) :
    MarksOk g' ρ' s f' := by
  simp only [carriesMarks,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,beq_iff_eq,List.any_eq_true,
    List.isEmpty_iff] at check
  obtain ⟨⟨⟨hx,names⟩,marks⟩,last⟩ := check
  simp only [arenaNamesCheck,Bool.and_eq_true,List.all_eq_true,bne_iff_ne,ne_eq] at names
  have arenas : ∀ m ∈ f.marks, ∀ m' : MF, m'.arenas = m.arenas → ∀ a,
      (m.arenas = [] ∨ ∃ l t o, (l,t) ∈ m.arenas ∧ Is g ρ st l o ∧ a = arena o t) →
      m'.arenas = [] ∨ ∃ l t o, (l,t) ∈ m'.arenas ∧ Is g' ρ' s l o ∧ a = arena o t := by
    intro m hm m' e a h1
    rw [e]
    rcases h1 with h1 | ⟨l,t,o,h1,h2,h3⟩
    · exact .inl h1
    · exact .inr ⟨l,t,o,h1,h.is_ l o (names.2 m hm _ h1) h2,h3⟩
  have sure : ∀ (m m' : MF), (∀ y ∈ m'.sure, y ≠ x → y ∈ m.sure) → ∀ l y v since,
      (∀ l x v, nameOf l = some x → Lies g ρ st l v → x ∈ m.sure → ∀ r ∈ refs v, OfNode st r → since ≤ r.o) →
      nameOf l = some y → Lies g' ρ' s l v → y ∈ m'.sure → ∀ r ∈ refs v, OfNode s r → since ≤ r.o := by
    intro m m' hs l y v since old hn hl hy r hr ho
    have ht : l ≠ .text := by rintro rfl; cases hn
    rcases h.back l v ht hl with e | ⟨hne,hl⟩
    · rw [e.1] at hr; cases hr
    · have : y ≠ x := by rintro rfl; exact hne (nameOf_lt hx hn)
      exact old l y v hn hl (hs y hy this) r hr (h.ofNode r ho)
  refine ⟨?_,?_,?_,?_⟩
  · intro l k v j a since hm hl ho
    have ht : l ≠ .text := by rintro rfl; cases hm
    rcases h.back l v ht hl with e | ⟨hne,hl0⟩
    · rw [e.2] at ho; cases ho
    · obtain ⟨m,hmem,hv,hk⟩ := cov.marks l k v j a since hm hl0 ho
      rcases marks m hmem with e | ⟨m',hmem',hc⟩
      · exfalso
        cases l with
        | var y => simp only [Loc.mark,Option.some.injEq] at hm; exact hne (by rw [hm,← hv,e])
        | out y d =>
          have : k = BEHIND y := by
            simp only [Loc.mark] at hm; split at hm <;> simp_all
          simp only [BEHIND,START] at this hx; omega
        | _ => cases hm
      · obtain ⟨c1,c2,c3,c4⟩ := carriesMark_use hc
        refine ⟨m',hmem',c1.trans hv,arenas m hmem m' c2 a hk.arena,?_,?_⟩
        · intro l v hr ht hl r hm ho
          rcases h.back l v ht hl with e | ⟨hne,hl⟩
          · rw [e.1] at hm; cases hm
          · exact c3 l (hk.young l v hr ht hl r hm (h.of r ho)) hne
        · intro l y v hn hl hy
          exact sure m m' c4 l y v since hk.sure hn hl hy
  · obtain ⟨m,hmem,hv,hy,hs⟩ := cov.made
    rcases marks m hmem with e | ⟨m',hmem',hc⟩
    · exfalso; rw [hv] at e; omega
    · obtain ⟨c1,c2,c3,c4⟩ := carriesMark_use hc
      refine ⟨m',hmem',c1.trans hv,?_,?_⟩
      · intro l v hr ht hl r hm ho hb
        rcases h.back l v ht hl with e | ⟨hne,hl⟩
        · rw [e.1] at hm; cases hm
        · exact c3 l (hy l v hr ht hl r hm (h.ofNode r ho) (h.start ▸ hb)) hne
      · intro l y v hn hl hy r hr ho
        rw [h.start]
        exact sure m m' c4 l y v g.start hs hn hl hy r hr ho
  · intro l v a hr ht hl r hm ho
    rcases h.back l v ht hl with e | ⟨hne,hl⟩
    · rw [e.1] at hm; cases hm
    · obtain ⟨m,hmem,hcl,hy,har⟩ := cov.classes l v a hr ht hl r hm (h.start ▸ h.of r ho)
      rcases marks m hmem with e | ⟨m',hmem',hc⟩
      · exfalso
        simp only [isClass,decide_eq_true_eq] at hcl
        simp only [START] at hx; omega
      · obtain ⟨c1,c2,c3,c4⟩ := carriesMark_use hc
        exact ⟨m',hmem',by rw [c1]; exact hcl,c3 l hy hne,arenas m hmem m' c2 a har⟩
  · rcases last with last | last
    · rw [last,h.last]
      rcases cov.last with e | ⟨l,t,o,h1,h2,h3⟩
      · exact .inl e
      · exact .inr ⟨l,t,o,h1,h.is_ l o (names.1 _ h1) h2,h3⟩
    · exact .inl last

/-- What is known of the number that is stored: between two bounds, or the one that `y` has. -/
inductive Src
  | range (lo hi : Int)
  | same (y : Nat)

def Src.says (ρ : Env) (st : St) (n : Int) : Src → Prop
  | .range lo hi => lo ≤ n ∧ n ≤ hi
  | .same y => st.var ρ y = .ok (.int n)

/-- The bounds of the keys other than `x` were known before; those of `x` follow from where the number came from. -/
def carriesNums (x : Nat) (src : Src) (f f' : Num.State) : Bool :=
  f'.span.all (fun p => if p.1 = .var x then match src with
      | .range lo hi => decide (p.2.1 ≤ lo ∧ hi ≤ p.2.2)
      | .same y => f.span.any fun q => q.1 == .var y && decide (p.2.1 ≤ q.2.1 ∧ q.2.2 ≤ p.2.2)
    else f.span.any fun q => q.1 == p.1 && decide (p.2.1 ≤ q.2.1 ∧ q.2.2 ≤ p.2.2)) &&
  f'.gap.all fun p =>
    let old (a b : Num.Key) := (a == b && decide (p.2 ≤ 0)) || f.gap.any fun q => q.1 == (a,b) && decide (p.2 ≤ q.2)
    match src with
    | .same y => old (if p.1.1 = .var x then .var y else p.1.1) (if p.1.2 = .var x then .var y else p.1.2)
    | .range lo hi =>
      if p.1.1 = .var x then
        if p.1.2 = .var x then decide (p.2 ≤ 0) else f.span.any fun q => q.1 == p.1.2 && decide (hi + p.2 ≤ q.2.1)
      else if p.1.2 = .var x then f.span.any fun q => q.1 == p.1.1 && decide (q.2.2 + p.2 ≤ lo)
      else old p.1.1 p.1.2

theorem nums_int {f f' : Num.State} (h : IntSet g g' ρ ρ' st s x n) (old : ∃ ν, numOf ρ st ν ∧ Num.Holds f ν)
    (src : Src) (hs : src.says ρ st n) (check : carriesNums x src f f' = true) :
    ∃ ν, numOf ρ' s ν ∧ Num.Holds f' ν := by
  obtain ⟨ν,⟨h1,h2⟩,h3,h4⟩ := old
  simp only [carriesNums,Bool.and_eq_true,List.all_eq_true] at check
  obtain ⟨c1,c2⟩ := check
  let μ : Num.Key → Int := fun k => if k = .var x then n else ν k
  have μx : μ (.var x) = n := by simp [μ]
  have μn : ∀ k, k ≠ .var x → μ k = ν k := fun k hk => by simp [μ,hk]
  refine ⟨μ,⟨?_,?_⟩,?_,?_⟩
  · intro y m hv
    by_cases e : y = x
    · subst e; rw [h.self] at hv; cases hv; exact μx
    · rw [μn _ (by simpa using e)]; exact h1 y m (h.var y _ e hv)
  · intro y o w wr i m b node hv
    by_cases e : y = x
    · subst e; rw [h.self] at hv; cases hv
    · rw [μn _ (by simp)]; exact h2 y o w wr i m b node (h.var y _ e hv)
  · intro p hp
    have hc := c1 p hp
    by_cases e : p.1 = .var x
    · rw [e,μx]
      simp only [e,ite_true] at hc
      cases src with
      | range lo hi => have := of_decide_eq_true hc; simp only [Src.says] at hs; omega
      | same y =>
        simp only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
        obtain ⟨q,hq,e1,e2⟩ := hc
        have := h3 q hq; rw [e1,h1 y n hs] at this; omega
    · rw [μn _ e]
      simp only [e,ite_false,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
      obtain ⟨q,hq,e1,e2⟩ := hc
      have := h3 q hq; rw [e1] at this; omega
  · intro p hp
    have hc := c2 p hp
    have gap : ∀ a b, ((a == b && decide (p.2 ≤ 0)) || f.gap.any fun q => q.1 == (a,b) && decide (p.2 ≤ q.2)) = true →
        ν a + p.2 ≤ ν b := by
      intro a b hc
      simp only [Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
      rcases hc with ⟨rfl,hc⟩ | ⟨q,hq,e1,e2⟩
      · omega
      · have := h4 q hq; rw [e1] at this; dsimp only at this; omega
    cases src with
    | same y =>
      have hg := gap _ _ hc
      have val : ∀ k : Num.Key, ν (if k = .var x then .var y else k) = μ k := by
        intro k
        by_cases e : k = .var x
        · rw [ite_eq_left e,e,μx]; exact h1 y n hs
        · rw [ite_eq_right e,μn _ e]
      rw [val,val] at hg; exact hg
    | range lo hi =>
      simp only [Src.says] at hs
      dsimp only at hc
      by_cases e1 : p.1.1 = .var x
      · by_cases e2 : p.1.2 = .var x
        · simp only [e1,e2,ite_true,decide_eq_true_eq] at hc; rw [e1,e2]; omega
        · simp only [e1,e2,ite_true,ite_false,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
          obtain ⟨q,hq,e3,e4⟩ := hc
          have := h3 q hq; rw [e3] at this; rw [e1,μx,μn _ e2]; omega
      · by_cases e2 : p.1.2 = .var x
        · simp only [e1,e2,ite_true,ite_false,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
          obtain ⟨q,hq,e3,e4⟩ := hc
          have := h3 q hq; rw [e3] at this; rw [e2,μx,μn _ e1]; omega
        · simp only [e1,e2,ite_false] at hc
          rw [μn _ e1,μn _ e2]; exact gap _ _ hc

theorem aside_int {f f' : Fact} (h : IntSet g g' ρ ρ' st s x n) (cov : Cov g ρ st f) (src : Src) (hs : src.says ρ st n)
    (marks : carriesMarks x f f' = true) (nums : carriesNums x src f.nums f'.nums = true) : Aside g' ρ' s f' :=
  ⟨marks_int h cov marks,nums_int h cov.nums src hs nums⟩

theorem get_int {n : Int} {w : List Sel} {u : Val} (h : (Val.int n).get w = .ok u) : refs u = [] ∧ u.owned = [] := by
  cases w with
  | nil => cases h; exact ⟨rfl,rfl⟩
  | cons a w => cases a <;> simp [Val.get,Val.sel,bind,Got.bind] at h

theorem obj_ok {st : St} {o : Nat} {b : Obj} (h : st.objs[o]? = some b) (hl : b.live = true) : st.obj o = .ok b := by
  simp [St.obj,h,hl]

theorem var_of {st : St} {ρ : Env} {x o : Nat} {b : Obj} (ho : ρ.lookup x = some o) (h : st.objs[o]? = some b)
    (hl : b.live = true) : st.var ρ x = .ok b.val := by
  simp [St.var,Env.obj,ho,St.read,obj_ok h hl,bind,Got.bind,Val.get]

/-- Writing a whole number over what `x` stood for. -/
theorem int_write {u : St} (noA : NoArenaAt st o) (inj : ∀ x y o, ρ.lookup x = some o → ρ.lookup y = some o → x = y) (same : Same st u)
    (ho : ρ.lookup x = some o) (hw : u.write {o := o} (.int n) = .ok s) : IntSet g g ρ ρ st s x n := by
  have noA : NoArenaAt u o := fun i b hb => noA i b (same.objs ▸ hb)
  have lasts := whole_write_lasts hw noA
  obtain ⟨len,keep⟩ := write_objs hw
  rw [same.objs] at len keep
  have back : ∀ (i : Nat) (b : Obj), s.objs[i]? = some b → ∃ b0 : Obj, st.objs[i]? = some b0 ∧ b.arena = b0.arena ∧ b.live = b0.live ∧
      (i ≠ o ∧ b.val = b0.val ∨ i = o ∧ b.val = .int n) := by
    intro i b hb
    have hi : i < st.objs.length := by rw [← len]; exact (List.getElem?_eq_some_iff.mp hb).1
    have h0 : st.objs[i]? = some st.objs[i] := List.getElem?_eq_getElem hi
    obtain ⟨b',h1,h2,h3⟩ := keep i _ h0
    rw [hb] at h1; cases h1
    refine ⟨_,h0,h2,lasts i _ _ (by rw [same.objs]; exact h0) hb,?_⟩
    rcases h3 with h3 | ⟨h3,_,h4⟩
    · exact .inl h3
    · exact .inr ⟨h3,by simpa [Val.set] using h4.symm⟩
  have at_ : ∃ b0 : Obj, st.objs[o]? = some b0 ∧ b0.live = true := by
    simp only [St.write,bind] at hw
    obtain ⟨c,hc,_⟩ := Got.bind_ok hw
    unfold St.obj at hc; split at hc
    · split at hc
      · rename_i e hl; exact ⟨_,same.objs ▸ e,hl⟩
      · cases hc
    · cases hc
  refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
  · intro l v _ hl
    have main : ∀ (i : Nat) (b : Obj), s.objs[i]? = some b → b.live = true → (refs b.val = [] ∧ b.val.owned = []) ∨
        (i ≠ o ∧ ∃ b0 : Obj, st.objs[i]? = some b0 ∧ b0.live = true ∧ b.val = b0.val) := by
      intro i b hb hli
      obtain ⟨b0,h0,_,hl0,h1⟩ := back i b hb
      rcases h1 with ⟨hne,h1⟩ | ⟨_,h1⟩
      · exact .inr ⟨hne,b0,h0,hl0 ▸ hli,h1⟩
      · exact .inl (by rw [h1]; exact ⟨rfl,rfl⟩)
    cases l with
    | out y e =>
      obtain ⟨j,b,hj,hb,hli,hg⟩ := hl
      obtain ⟨b0,h0,_,hl0,h1⟩ := back j.o b hb
      rcases h1 with ⟨_,h1⟩ | ⟨_,h1⟩
      · exact .inr ⟨by simp,j,b0,hj,h0,hl0 ▸ hli,h1 ▸ hg⟩
      · rw [h1] at hg; exact .inl (get_int hg)
    | node =>
      obtain ⟨i,b,⟨b1,hb1,ha⟩,hb,hli,rfl⟩ := hl
      rw [hb] at hb1; cases hb1
      obtain ⟨b0,h0,ha0,hl0,h1⟩ := back i b hb
      rcases h1 with ⟨_,h1⟩ | ⟨_,h1⟩
      · exact .inr ⟨by simp,i,b0,⟨b0,h0,ha0 ▸ ha⟩,h0,hl0 ▸ hli,h1⟩
      · exact .inl (by rw [h1]; exact ⟨rfl,rfl⟩)
    | var y =>
      obtain ⟨i,b,hi,hb,hli,rfl⟩ := hl
      rcases main i b hb hli with h | ⟨hne,b0,h0,hl0,hv⟩
      · exact .inl h
      · refine .inr ⟨?_,i,b0,hi,h0,hl0,hv⟩
        rintro ⟨rfl⟩
        have hi : ρ.lookup x = some i := hi
        rw [ho] at hi; cases hi; exact hne rfl
    | _ =>
      obtain ⟨i,b,hi,hb,hli,rfl⟩ := hl
      rcases main i b hb hli with h | ⟨hne,b0,h0,hl0,hv⟩
      · exact .inl h
      · exact .inr ⟨by simp,i,b0,hi,h0,hl0,hv⟩
  · intro i b a hb ha
    obtain ⟨b0,h0,ha0,_⟩ := back i b hb
    exact ⟨b0,h0,ha0 ▸ ha⟩
  · intro l i _ hi
    cases l with
    | node =>
      obtain ⟨b,hb,ha⟩ := hi
      obtain ⟨b',h1,h2,_⟩ := keep i b hb
      exact ⟨b',h1,h2 ▸ ha⟩
    | _ => exact hi
  · simp only [St.write,bind] at hw
    obtain ⟨_,_,hw⟩ := Got.bind_ok hw
    obtain ⟨_,_,hw⟩ := Got.bind_ok hw
    cases hw; exact same.last
  · obtain ⟨b0,h0,hl0⟩ := at_
    obtain ⟨b',h1,_,h3⟩ := keep o b0 h0
    obtain ⟨b1,h4,_,h5,h6⟩ := back o b' h1
    rw [h0] at h4; cases h4
    rcases h6 with ⟨h6,_⟩ | ⟨_,h6⟩
    · exact absurd rfl h6
    · rw [var_of ho h1 (h5 ▸ hl0),h6]
  · intro y v hne hv
    obtain ⟨i,b,hi,hb,hli,rfl⟩ := Ku.Cover.var_ok ρ s hv
    obtain ⟨b0,h0,_,hl0,h1⟩ := back i b hb
    rcases h1 with ⟨_,h1⟩ | ⟨rfl,_⟩
    · rw [h1]; exact var_of hi h0 (hl0 ▸ hli)
    · exact absurd (inj y x i hi ho) hne

theorem int_old {S : World} (live : Live S g k ρ st d) (plain : arenaTy g.S.D (g.T o).ty = false)
    (ho : ρ.lookup x = some o) (hs : Base.set st ρ x (.int n) = .ok (s,ρ)) : IntSet g g ρ ρ st s x n := by
  simp only [Base.set,ho,bind] at hs
  obtain ⟨old,_,hs⟩ := Got.bind_ok hs
  obtain ⟨s',hw,e⟩ := Got.bind_ok hs
  cases e
  exact int_write (live.no_arena ho plain) live.injective same_loses ho hw

/-- A whole number in a variable that had no slot yet. -/
theorem int_fresh (bound : ∀ y i, ρ.lookup y = some i → i < st.objs.length) (ho : ρ.lookup x = none) :
    IntSet g (newVarG g k x) ρ (newEnv ρ st x) st (newSt st (.int n)) x n := by
  have back : ∀ (i : Nat) (b : Obj), (newSt st (.int n)).objs[i]? = some b →
      st.objs[i]? = some b ∨ (i = st.objs.length ∧ b = {val := .int n}) := by
    intro i b hb
    rw [List.getElem?_append] at hb
    split at hb
    · exact .inl hb
    · rename_i h
      cases e : i - st.objs.length with
      | zero => rw [e] at hb; exact .inr ⟨by omega,by simpa using hb.symm⟩
      | succ m => rw [e] at hb; simp at hb
  have fwd : ∀ (i : Nat) (b : Obj), st.objs[i]? = some b → (newSt st (.int n)).objs[i]? = some b := by
    intro i b hb
    rw [List.getElem?_append,ite_eq_left (List.getElem?_eq_some_iff.mp hb).1]; exact hb
  have look : ∀ y, y ≠ x → (newEnv ρ st x).lookup y = ρ.lookup y := by
    intro y hy
    have : (y == x) = false := by simpa using hy
    simp [newEnv,List.lookup,this]
  have here : (newEnv ρ st x).lookup x = some st.objs.length := by simp [newEnv,List.lookup]
  refine ⟨rfl,?_,?_,?_,rfl,?_,?_⟩
  · intro l v ht hl
    cases l with
    | out y e =>
      obtain ⟨j,b,hj,hb,hli,hg⟩ := hl
      rcases back _ b hb with h | ⟨_,rfl⟩
      · exact .inr ⟨by simp,j,b,hj,h,hli,hg⟩
      · exact .inl (get_int hg)
    | node =>
      obtain ⟨i,b,⟨b1,hb1,ha⟩,hb,hli,rfl⟩ := hl
      rw [hb] at hb1; cases hb1
      rcases back _ b hb with h | ⟨_,rfl⟩
      · exact .inr ⟨by simp,i,b,⟨b,h,ha⟩,h,hli,rfl⟩
      · cases ha
    | text => exact absurd rfl ht
    | var y =>
      obtain ⟨i,b,hi,hb,hli,rfl⟩ := hl
      rcases back _ b hb with h | ⟨_,rfl⟩
      · by_cases e : y = x
        · subst e
          have hi : (newEnv ρ st y).lookup y = some i := hi
          rw [here] at hi; cases hi; simp at h
        · exact .inr ⟨by simpa using e,i,b,(look y e).symm.trans hi,h,hli,rfl⟩
      · exact .inl ⟨rfl,rfl⟩
    | _ =>
      obtain ⟨i,b,hi,hb,hli,rfl⟩ := hl
      rcases back _ b hb with h | ⟨_,rfl⟩
      · exact .inr ⟨by simp,i,b,hi,h,hli,rfl⟩
      · exact .inl ⟨rfl,rfl⟩
  · intro i b a hb ha
    rcases back _ b hb with h | ⟨_,rfl⟩
    · exact ⟨b,h,ha⟩
    · cases ha
  · intro l i ht hi
    cases l with
    | node => obtain ⟨b,hb,ha⟩ := hi; exact ⟨b,fwd i b hb,ha⟩
    | text => exact absurd rfl ht
    | var y =>
      have hi : ρ.lookup y = some i := hi
      have e : y ≠ x := by rintro rfl; rw [ho] at hi; cases hi
      exact (look y e).trans hi
    | _ => exact hi
  · rw [var_of (b := {val := .int n}) here (by simp) rfl]
  · intro y v hne hv
    obtain ⟨i,b,hi,hb,hli,rfl⟩ := Ku.Cover.var_ok _ _ hv
    rw [look y hne] at hi
    rcases back _ b hb with h | ⟨e,_⟩
    · exact var_of hi h hli
    · subst e
      have := bound y _ hi
      omega

theorem int_new {S : World} (live : Live S g k ρ st d) (ho : ρ.lookup x = none) :
    IntSet g (newVarG g k x) ρ (newEnv ρ st x) st (newSt st (.int n)) x n := int_fresh (fun _ _ => live.var_bound) ho

#print axioms aside_int
#print axioms int_old
#print axioms int_new
end Ku.Event.Revised
