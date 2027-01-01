import Ku.EventMainEntry
import Ku.EventPlain
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-! # Where a function of whole numbers begins

What G has to show for any program, here for functions whose parameters are whole numbers and for a memory that holds nothing
else: the boundary of F at the first event of the function that is called. -/

/-- A value that is no more than a number, or not there. -/
def Simple (v : Val) : Prop := v = .none ∨ v = .junk ∨ ∃ n, v = .int n

theorem Simple.plain (h : Simple v) : refs v = [] ∧ codesOf v = [] ∧ v.owned = [] := by
  rcases h with rfl | rfl | ⟨n,rfl⟩ <;> exact ⟨rfl,rfl,rfl⟩

/-- Memory in which a function of whole numbers can begin: typed by `T`, and what such a function can see of it from the start
(object 0 and the nodes) leads nowhere. Its caller has all of this from `AtCore` and `Live`. -/
structure GoodMem (S : World) (T : Objs) (st : St) : Prop where
  mem : Mem S T st
  typed : Typed S T st
  arenas : ArenasOk S T st
  glob : GlobT S T
  raw : ∃ b, st.objs[0]? = some b ∧ b.live = true ∧ b.val ≠ .none ∧ refs b.val = []
  nodes : ∀ (i : Nat) (b : Obj), st.objs[i]? = some b → b.live = true → b.arena.isSome → refs b.val = []
  text : ∀ o, (T o).text = true → (T o).node = false
  zero : (T 0).node = false
  small : st.small = false

theorem GoodMem.main {S : World} (hg : S.globs = 1) (hT : S.glob 0 = rawTy) (orc : List Nat) :
    GoodMem S {n := 1,of := fun _ => ⟨rawTy,false,false⟩} (mainSt orc) := by
  have typed : Typed S {n := 1,of := fun _ => ⟨rawTy,false,false⟩} (mainSt orc) := by
    refine ⟨?_,?_,?_⟩
    · intro o b h; obtain ⟨rfl,rfl⟩ := main_obj h; exact .inr (raw_fits _ _ _)
    · intro o b h; obtain ⟨rfl,rfl⟩ := main_obj h; simp
    · intro o b _ h; cases h
  refine ⟨⟨rfl,Nat.one_pos,rfl,?_,typed.node,(fun _ _ _ h => by cases h),fun _ _ _ => rfl⟩,typed,⟨?_,.inl (Nat.zero_div 256)⟩,?_,
    ⟨_,rfl,rfl,(fun h => by cases h),raw_plain.1⟩,?_,fun _ h => (by cases h),rfl,rfl⟩
  · intro o b h; obtain ⟨rfl,rfl⟩ := main_obj h; exact raw_fits _ _ _
  · intro i b a h ha; obtain ⟨_,rfl⟩ := main_obj h; cases ha
  · intro n hn
    have : n = 0 := by omega
    subst this; exact ⟨Nat.one_pos,hT.symm,rfl⟩
  · intro i b h _ ha; obtain ⟨_,rfl⟩ := main_obj h; cases ha

/-- This number is of this type. -/
def IsNum (t : Ty) (v : Val) : Prop := t.int = true ∧ ∃ n, v = .int n ∧ t.range.1 ≤ n ∧ n ≤ t.range.2

/-- The names of the parameters, and the numbers that they get. -/
structure Args (l : List Nat) (ty : Nat → Ty) (vs : List Val) : Prop where
  nodup : l.Nodup
  size : vs.length = l.length
  num : ∀ (j x : Nat) (v : Val), l[j]? = some x → vs[j]? = some v → IsNum (ty x) v

/-- Memory and names when the parameters have got their values (`Base.step`, at a call). -/
def params (l : List Nat) (vs : List Val) (st : St) (ρ : Env) : St × Env :=
  (l.zip vs).foldl (fun (st, ρ) (x, v) => Base.new st ρ x v) (st, ρ)

theorem params_objs : ∀ (l : List Nat) (vs : List Val) (st : St) (ρ : Env), vs.length = l.length →
    (params l vs st ρ).1 = {st with objs := st.objs ++ vs.map fun v => {val := v}}
  | [],[],st,ρ,_ => by simp [params]
  | x::l,v::vs,st,ρ,h => by
    have := params_objs l vs (Base.new st ρ x v).1 (Base.new st ρ x v).2 (by simpa using h)
    simp only [params,List.zip_cons_cons,List.foldl_cons] at this ⊢
    rw [this]; simp [Base.new]
  | [],_::_,_,_,h => by simp at h
  | _::_,[],_,_,h => by simp at h

theorem params_look : ∀ (l : List Nat) (vs : List Val) (st : St) (ρ : Env), l.Nodup → vs.length = l.length →
    (∀ (j x : Nat), l[j]? = some x → (params l vs st ρ).2.lookup x = some (st.objs.length + j)) ∧
    ∀ x, x ∉ l → (params l vs st ρ).2.lookup x = ρ.lookup x
  | [],[],st,ρ,_,_ => ⟨fun j x h => by simp at h,fun _ _ => rfl⟩
  | y::l,v::vs,st,ρ,hn,h => by
    obtain ⟨hy,hn⟩ := List.nodup_cons.mp hn
    obtain ⟨h1,h2⟩ := params_look l vs (Base.new st ρ y v).1 (Base.new st ρ y v).2 hn (by simpa using h)
    have e : params (y::l) (v::vs) st ρ = params l vs (Base.new st ρ y v).1 (Base.new st ρ y v).2 := rfl
    rw [e]
    refine ⟨fun j x hj => ?_,fun x hx => ?_⟩
    · cases j with
      | zero =>
        have : y = x := by simpa using hj
        subst this
        rw [h2 y hy]; simp [Base.new,List.lookup]
      | succ j =>
        rw [h1 j x (by simpa using hj)]; simp [Base.new]; omega
    · simp only [List.mem_cons,not_or] at hx
      rw [h2 x hx.2]
      have : (x == y) = false := by simpa using hx.1
      simp [Base.new,List.lookup,this]
  | [],_::_,_,_,_,h => by simp at h
  | _::_,[],_,_,_,h => by simp at h

/-- A call from a memory of numbers, which gets numbers. -/
def intCall (S : World) (c : Cx) (k : Nat) (T0 : Objs) : Call :=
  {start := T0.n,globs := 1,outs := fun _ _ _ => False,near := fun _ _ _ => False,mine := fun x => c.f.mine.getD x true,
    hot := fun _ => True,asks := fun _ => True,inner := [],S,
    T := {n := T0.n + (S.params k).length,of := fun o => if o < T0.n then T0 o else ⟨(S.params k).getD (o - T0.n) .i32,false,false⟩}}

/-- A number that is known of at the start is one of a parameter, and no more is said of it than its type says. -/
def startSpan (c : Cx) (l : List Nat) (p : Num.Key × Int × Int) : Prop := match p.1 with
  | .var x => x ∈ l ∧ p.2.1 ≤ (c.f.types.getD x .void).range.1 ∧ (c.f.types.getD x .void).range.2 ≤ p.2.2
  | .len _ => False

instance (c : Cx) (l : List Nat) (p : Num.Key × Int × Int) : Decidable (startSpan c l p) := by unfold startSpan; split <;> infer_instance

/-- What the judge has to begin with. `l`: the parameters. -/
abbrev EntryFact (S : World) (c : Cx) (l : List Nat) (f : Fact) : Prop :=
  (∀ x ∈ List.range f.vs.size, ((f.vs.getD x {}).has = .full → x ∈ l) ∧ ((f.vs.getD x {}).has = .none → x ∉ l)) ∧
  (∀ x ∈ l, x < f.vs.size ∧ c.f.mine.getD x true = true) ∧
  (∃ m ∈ f.marks, m.var = START) ∧ f.flags = [] ∧ f.last = [] ∧ f.asked = none ∧ f.more = none ∧
  f.nums.gap = [] ∧ (∀ p ∈ f.nums.span, startSpan c l p) ∧
  c.said.inner = [] ∧ (S.globs = 1 ∧ c.D.globals.size = 0) ∧ (∀ v ∈ c.t.globs.toList, v.loans = []) ∧ c.t.nodes.loans = []

theorem int_entry {S : World} {c : Cx} {f : Fact} {k : Nat} {l : List Nat} {vs : List Val} {st : St} {T0 : Objs}
    (h : EntryFact S c l f) (hD : S.D = c.D) (hS : ∀ x, S.ty k x = c.f.types.getD x .void)
    (hp : S.params k = l.map (S.ty k)) (good : GoodMem S T0 st) (args : Args l (S.ty k) vs) (d : List Nat) :
    let p := params l vs {st with asked := none} []
    AtCore c (intCall S c k T0) p.2 p.1 f ∧ Live S (intCall S c k T0) k p.2 p.1 d := by
  obtain ⟨has,inl,made,flags,last,asked,more,gap,span,inner,⟨globs,gsize⟩,tab,nodes⟩ := h
  intro p
  have size0 := good.mem.size
  have pos := good.mem.first
  have objs : p.1 = {st with asked := none,objs := st.objs ++ vs.map fun v => {val := v}} := params_objs l vs _ [] args.size
  obtain ⟨look,miss⟩ := params_look l vs {st with asked := none} [] args.nodup args.size
  have look : ∀ (j x : Nat), l[j]? = some x → p.2.lookup x = some (T0.n + j) := fun j x h => size0 ▸ look j x h
  have len : (S.params k).length = l.length := by rw [hp,List.length_map]
  have name : ∀ {x o : Nat}, p.2.lookup x = some o → ∃ j : Nat, l[j]? = some x ∧ o = T0.n + j := by
    intro x o ho
    by_cases hx : x ∈ l
    · obtain ⟨j,hj⟩ := List.getElem?_of_mem hx
      have := look j x hj
      rw [ho] at this; cases this; exact ⟨j,hj,rfl⟩
    · have := miss x hx
      rw [show (params l vs {st with asked := none} []).2.lookup x = some o from ho] at this; cases this
  have old : ∀ {o : Nat}, o < T0.n → p.1.objs[o]? = st.objs[o]? := by
    intro o ho; rw [objs]; exact List.getElem?_append_left (by rw [size0]; exact ho)
  have slot : ∀ (j x : Nat), l[j]? = some x → ∃ n : Int, p.1.objs[T0.n + j]? = some {val := .int n} ∧
      (S.ty k x).int = true ∧ (S.ty k x).range.1 ≤ n ∧ n ≤ (S.ty k x).range.2 := by
    intro j x hj
    have lt : j < vs.length := by rw [args.size]; exact (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨hi,n,e,hr⟩ := args.num j x _ hj (List.getElem?_eq_getElem lt)
    refine ⟨n,?_,hi,hr⟩
    rw [objs,← size0]; simp [lt,e]
  have some_ : ∀ {o : Nat} {b : Obj}, p.1.objs[o]? = some b → (o < T0.n ∧ st.objs[o]? = some b) ∨
      ∃ (j x : Nat) (n : Int), o = T0.n + j ∧ l[j]? = some x ∧ b = {val := .int n} ∧ (S.ty k x).int = true := by
    intro o b hb
    by_cases ho : o < T0.n
    · exact .inl ⟨ho,old ho ▸ hb⟩
    · have hb' := (List.getElem?_eq_some_iff.mp hb).1
      rw [objs] at hb'
      simp only [List.length_append,List.length_map,args.size,size0] at hb'
      have hj : o - T0.n < l.length := by omega
      obtain ⟨n,h1,h2,_⟩ := slot (o - T0.n) _ (List.getElem?_eq_getElem hj)
      rw [show T0.n + (o - T0.n) = o by omega,hb] at h1
      cases h1
      exact .inr ⟨_,_,n,by omega,List.getElem?_eq_getElem hj,rfl,h2⟩
  have le : Objs.le T0 (intCall S c k T0).T := ⟨Nat.le_add_right _ _,fun o ho => by
    show (if o < T0.n then T0 o else _) = _
    rw [ite_eq_left ho]⟩
  have tyNew : ∀ {j x : Nat}, l[j]? = some x → (intCall S c k T0).T (T0.n + j) = ⟨S.ty k x,false,false⟩ := by
    intro j x hj
    show (if T0.n + j < T0.n then T0 (T0.n + j) else (⟨(S.params k).getD (T0.n + j - T0.n) .i32,false,false⟩ : Is_)) = _
    rw [ite_eq_right (by omega),Nat.add_sub_cancel_left,hp]
    simp [hj]
  have tyHigh : ∀ {o : Nat}, ¬ o < T0.n → ((intCall S c k T0).T o).text = false ∧ ((intCall S c k T0).T o).node = false := by
    intro o ho
    show (if o < T0.n then T0 o else (⟨(S.params k).getD (o - T0.n) .i32,false,false⟩ : Is_)).text = false ∧
      (if o < T0.n then T0 o else (⟨(S.params k).getD (o - T0.n) .i32,false,false⟩ : Is_)).node = false
    rw [ite_eq_right ho]; exact ⟨rfl,rfl⟩
  have typed : Typed S (intCall S c k T0).T p.1 := by
    refine ⟨?_,?_,?_⟩
    · intro o b hb
      rcases some_ hb with ⟨ho,hb⟩ | ⟨j,x,n,rfl,hj,rfl,hi⟩
      · rcases good.typed.fits o b hb with e | h
        · exact .inl e
        · rw [le.2 o ho]; exact .inr (fits_le le h)
      · rw [tyNew hj]; exact .inr (.int (.inl hi))
    · intro o b hb
      rcases some_ hb with ⟨ho,hb⟩ | ⟨j,x,n,rfl,hj,rfl,hi⟩
      · rw [le.2 o ho]; exact good.typed.node o b hb
      · rw [tyNew hj]; simp
    · intro o b hb ht
      rcases some_ hb with ⟨ho,hb⟩ | ⟨j,x,n,rfl,hj,rfl,hi⟩
      · rw [le.2 o ho] at ht ⊢; exact good.typed.text o b hb ht
      · rw [tyNew hj] at ht; cases ht
  have mem : Mem S (intCall S c k T0).T p.1 := by
    have size : p.1.objs.length = (intCall S c k T0).T.n := by rw [objs]; simp [intCall,args.size,len,size0]
    refine ⟨size,Nat.lt_of_lt_of_le pos le.1,?_,?_,typed.node,?_,fun nb o ho => ?_⟩
    · rw [le.2 0 pos]; exact good.mem.plain
    · intro o b hb
      rcases some_ hb with ⟨ho,hb⟩ | ⟨j,x,n,rfl,hj,rfl,hi⟩
      · rw [le.2 o ho]; exact fits_le le (good.mem.fits o b hb)
      · rw [tyNew hj]; exact .int (.inl hi)
    · intro o b hb ht
      rcases some_ hb with ⟨ho,hb⟩ | ⟨j,x,n,rfl,hj,rfl,hi⟩
      · rw [le.2 o ho] at ht ⊢; exact good.mem.text o b hb ht
      · rw [tyNew hj] at ht; cases ht
    · rcases some_ (List.getElem?_eq_getElem (size ▸ ho)) with ⟨ho,_⟩ | ⟨j,x,n,rfl,hj,_,_⟩
      · rw [le.2 o ho]; exact good.mem.bare nb o ho
      · rw [tyNew hj]
  have raw : ∃ b, p.1.objs[0]? = some b ∧ b.live = true ∧ b.val ≠ .none ∧ refs b.val = [] := by
    obtain ⟨b,h1,h2⟩ := good.raw
    exact ⟨b,(old pos).trans h1,h2⟩
  have val : ∀ {x : Nat} {v : Val}, p.1.var p.2 x = .ok v → x ∈ l ∧ ∃ n : Int, v = .int n ∧
      (S.ty k x).range.1 ≤ n ∧ n ≤ (S.ty k x).range.2 := by
    intro x v hv
    obtain ⟨o,b,ho,hb,_,rfl⟩ := Ku.Cover.var_ok _ _ hv
    obtain ⟨j,hj,rfl⟩ := name ho
    obtain ⟨n,h1,_,hr⟩ := slot j x hj
    rw [hb] at h1; cases h1
    exact ⟨List.mem_of_getElem? hj,n,rfl,hr⟩
  -- nothing that this call can see leads anywhere
  have seen : ∀ {l' : Loc} {v : Val}, l' ≠ .text → Lies (intCall S c k T0) p.2 p.1 l' v → refs v = [] := by
    intro l' v ht h
    cases l' with
    | out x d => obtain ⟨_,_,h,_⟩ := h; exact h.elim
    | text => exact absurd rfl ht
    | raw => obtain ⟨_,_,h,_⟩ := h; exact h.elim
    | var x =>
      obtain ⟨o,b,ho,hb,_,rfl⟩ := h
      obtain ⟨j,hj,rfl⟩ := name ho
      obtain ⟨n,h1,_⟩ := slot j x hj
      rw [hb] at h1; cases h1; rfl
    | glob n =>
      obtain ⟨o,b,ho,hb,_,rfl⟩ := h
      obtain ⟨rfl,hn⟩ := ho
      have hn : o < 1 := hn
      have : o = 0 := by omega
      subst this
      obtain ⟨b0,h1,_,_,h2⟩ := raw
      rw [hb] at h1; cases h1; exact h2
    | node =>
      obtain ⟨o,b,ho,hb,hl,rfl⟩ := h
      obtain ⟨b0,h1,h2⟩ := ho
      rw [hb] at h1; cases h1
      rcases some_ hb with ⟨_,hb⟩ | ⟨_,_,_,_,_,rfl,_⟩
      · exact good.nodes o b hb hl h2
      · rfl
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,.inl last,by rw [asked]; trivial,⟨fun _ _ h => (by cases h),fun _ h => h.elim,Nat.zero_le _⟩⟩
    · intro x o h; obtain ⟨j,hj,_⟩ := name h; exact (inl x (List.mem_of_getElem? hj)).1
    · intro x h
      have hx : x < f.vs.size := by
        rw [Array.getD_eq_getD_getElem?] at h
        cases e : f.vs[x]? with
        | none => rw [e] at h; cases h
        | some v => exact (Array.getElem?_eq_some_iff.mp e).1
      obtain ⟨j,hj⟩ := List.getElem?_of_mem ((has x (List.mem_range.mpr hx)).1 h)
      obtain ⟨n,h1,_⟩ := slot j x hj
      exact ⟨_,_,look j x hj,h1,rfl⟩
    · intro x o b ho hb hl
      obtain ⟨j,hj,rfl⟩ := name ho
      obtain ⟨n,h1,_⟩ := slot j x hj
      rw [hb] at h1; cases h1
      have hx := List.mem_of_getElem? hj
      refine ⟨fun h => absurd hx ((has x (List.mem_range.mpr (inl x hx).1)).2 h),fun _ h => (by cases h),?_,?_,?_⟩
      · intro _ r hr; cases hr
      · intro r hr; cases hr
      · intro _ r hr; cases hr
    · intro x d v _ h; obtain ⟨_,_,h,_⟩ := h; exact h.elim
    · intro l' n v k' a s hm h ho
      cases l' with
      | var x =>
        obtain ⟨o,b,ho',hb,_,rfl⟩ := h
        obtain ⟨j,hj,rfl⟩ := name ho'
        obtain ⟨n,h1,_⟩ := slot j x hj
        rw [hb] at h1; cases h1; cases ho
      | out x d => obtain ⟨_,_,h,_⟩ := h; exact h.elim
      | _ => cases hm
    · obtain ⟨m,hm,e⟩ := made
      refine ⟨m,hm,e,fun l' v _ ht h r hr => by (rw [seen ht h] at hr; cases hr),fun l' x v hn h _ r hr => ?_⟩
      have ht : l' ≠ .text := by rintro rfl; cases hn
      rw [seen ht h] at hr; cases hr
    · intro l' v a _ ht h r hr; rw [seen ht h] at hr; cases hr
    · intro x l' h; rw [flags] at h; cases h
    · intro l' v n _ h _ _ r hr; rw [seen (by simp) h] at hr; cases hr
    · refine ⟨fun key => match key with | .var x => (match p.1.var p.2 x with | .ok (.int n) => n | _ => 0) | .len _ => 0,⟨?_,?_⟩,?_,?_⟩
      · intro x n h; dsimp only; rw [h]
      · intro x o w wr i n b node h; obtain ⟨_,_,h,_⟩ := val h; cases h
      · intro q hq
        have hs := span q hq
        obtain ⟨key,a,b⟩ := q
        cases key with
        | len _ => exact hs.elim
        | var x =>
          obtain ⟨hx,h1,h2⟩ := hs
          obtain ⟨j,hj⟩ := List.getElem?_of_mem hx
          obtain ⟨n,h3,_,h4,h5⟩ := slot j x hj
          have hv : p.1.var p.2 x = .ok (.int n) := var_of (look j x hj) h3 rfl
          dsimp only at h1 h2 ⊢
          rw [hv]; rw [hS] at h4 h5
          dsimp only
          exact ⟨Int.le_trans h1 h4,Int.le_trans h5 h2⟩
      · intro q hq; rw [gap] at hq; cases hq
  · refine ⟨fun _ => rfl,inner.symm,fun _ _ => trivial,fun _ _ => trivial,hD,typed,?_,?_,?_,?_,(by rw [gsize]; exact Nat.one_pos),?_,?_,?_⟩
    · intro x o h; obtain ⟨j,hj,rfl⟩ := name h; rw [tyNew hj]; exact ⟨hS x,rfl⟩
    · intro n hn
      have : n = 0 := by simp only [intCall] at hn; omega
      subst this; obtain ⟨b,h1,h2,h3,_⟩ := raw; exact ⟨b,h1,h2,h3⟩
    · obtain ⟨b,h1,h2,_⟩ := raw; exact ⟨b,h1,h2⟩
    · intro n h0 hn; simp only [intCall] at hn; omega
    · intro o h
      by_cases ho : o < T0.n
      · rw [le.2 o ho] at h ⊢; exact good.text o h
      · exact (tyHigh ho).2
    · intro n hn
      have : n = 0 := by simp only [intCall] at hn; omega
      subst this; rw [le.2 0 pos]; exact good.zero
    · intro _ _ _ _ h; exact h.elim
  · refine ⟨fun n v h r hr => by (rw [seen (by simp) h] at hr; cases hr),fun v h r hr => by (rw [seen (by simp) h] at hr; cases hr),?_,?_,fun _ _ _ _ ⟨_, h, _⟩ => h.elim⟩
    · intro n l h
      rw [Array.getD_eq_getD_getElem?] at h
      cases e : c.t.globs[n]? with
      | none => rw [e] at h; cases h
      | some v => rw [e] at h; rw [show (some v).getD {} = v from rfl,tab v (by simpa using Array.mem_of_getElem? e)] at h; cases h
    · intro l h; rw [nodes] at h; cases h
  · intro p h; rw [more] at h; cases h
  · refine ⟨⟨⟨mem,?_,good.glob.le le,?_⟩,le.1,pos,Nat.one_pos,?_,?_,?_,?_,?_,rfl,?_⟩,?_,?_⟩
    · intro x o h
      obtain ⟨j,hj,rfl⟩ := name h
      rw [tyNew hj]
      refine ⟨?_,rfl,rfl⟩
      have := (List.getElem?_eq_some_iff.mp hj).1
      simp only [intCall,len]; omega
    · intro q a h; rw [objs] at h; cases h
    · intro _ _ _ h; exact h.elim
    · intro x o h
      obtain ⟨j,hj,rfl⟩ := name h
      have : (intCall S c k T0).mine x = true := (inl x (List.mem_of_getElem? hj)).2
      rw [this]; exact Nat.le_add_right _ _
    · intro q a h; rw [objs] at h; cases h
    · rw [objs]; exact good.small
    · intro x o _ _ h; obtain ⟨_,_,h,_⟩ := val h; cases h
    · refine ⟨?_,?_⟩
      · intro i b a h ha
        rcases some_ h with ⟨_,h⟩ | ⟨_,_,_,_,_,rfl,_⟩
        · exact (good.arenas.nodes i b a h ha).grow le
        · cases ha
      · rw [objs]; exact good.arenas.last.grow le
    · intro x y o hx hy
      obtain ⟨j,hj,rfl⟩ := name hx
      obtain ⟨i,hi,e⟩ := name hy
      have : j = i := by omega
      subst this; rw [hj] at hi; exact Option.some.inj hi
    · intro x o _ _ h
      obtain ⟨j,hj,rfl⟩ := name h
      obtain ⟨n,h1,_⟩ := slot j x hj
      exact ⟨_,h1,rfl⟩

end Ku.Event.Revised
