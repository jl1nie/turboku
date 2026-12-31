/-!
# What a value looks at moves with the value

A value with a slice in it (`a[..]`, a struct or an owned struct with one, an `Option` of one) looks at a
place. The place is gone at the end of its block; to use the value then is broken. A value goes from hand to hand in
many forms: `let`, assignment, value of a block, `if`, `match`, `break v`, `return v`, `?`, result of a closure,
`replace`, argument, part of a struct. There is one rule for all of them, `hand`: what it looks at goes with it.
Whether the type is an owned one is asked nowhere.

`Rule` says for each form whether that is done; `break` was the one that both versions had forgotten for owned types.
-/
namespace Ku.Move
set_option autoImplicit false
inductive Src
  /-- an array of this function -/
  | loc (a : Nat)
  /-- what came by a parameter -/
  | par (i : Nat)
  deriving DecidableEq
/-- `some l`: it looks at most at these. `none`: it may look at what is gone, so it cannot be used. -/
abbrev D := Option (List Src)
abbrev Abs := List D
inductive Form | let_ | set | block | if_ | match_ | brk | ret | try_ | clo | repl | arg | mk
  deriving DecidableEq
inductive Expr
  /-- a value that looks at nothing -/
  | lit
  /-- `a[..]` -/
  | view (a : Nat)
  | var (x : Nat)
  | mk (e f : Expr)
  /-- `{ let x = e  f }` -/
  | let_ (x : Nat) (e f : Expr)
  /-- `{ e  f }` -/
  | seq (e f : Expr)
  /-- `{ var a: [8]u8  e }` -/
  | arr (a : Nat) (e : Expr)
  | set (x : Nat) (e : Expr)
  /-- `replace(&mut x, e)` -/
  | repl (x : Nat) (e : Expr)
  | if_ (e f : Expr)
  /-- `match e { Some(x) => f, None => g }` -/
  | match_ (e : Expr) (x : Nat) (f g : Expr)
  /-- `I`: what holds in front of every turn. Its value is what a `break` gives. -/
  | loop (I : Abs) (e : Expr)
  | brk (e : Expr)
  | cont
  | ret (e : Expr)
  /-- `e?`. `err`: what goes to the caller has a value too -/
  | try_ (err : Bool) (e : Expr)
  /-- a closure without parameters that is called: `return` in it gives its result -/
  | clo (e : Expr)
  | call (f : Nat) (e g : Expr)
  /-- reads what the value looks at -/
  | use (e : Expr)
structure Fun where
  /-- the result looks at most at what these parameters look at -/
  frm : List Nat
  /-- how many variables; 0 and 1 are the parameters -/
  vars : Nat
  body : Expr

/-! ## What happens -/
/-- The places that a value looks at. -/
abbrev Val := List Nat
structure State where
  live : Nat → Bool
  next : Nat
  orc : List Bool
structure Env where
  v : Nat → Val
  p : Nat → Nat
def Env.set (ρ : Env) (x : Nat) (v : Val) : Env := { ρ with v := fun y => if y = x then v else ρ.v y }
def State.coin (st : State) : Bool × State := match st.orc with
  | [] => (false, st)
  | b :: r => (b, { st with orc := r })
def State.gone (st : State) (i : Nat) : State := { st with live := fun j => if j = i then false else st.live j }
def State.new (st : State) : State := { st with live := fun j => if j = st.next then true else st.live j, next := st.next + 1 }
/-- How it goes on: with a value, or on the way out with one. -/
inductive Res
  | ok (s : State) (ρ : Env) (v : Val)
  | brk (s : State) (ρ : Env) (v : Val)
  | cont (s : State) (ρ : Env)
  | ret (s : State) (ρ : Env) (v : Val)
  | bad
  | out
def Res.then (r : Res) (f : State → Env → Val → Res) : Res := match r with
  | .ok s ρ v => f s ρ v
  | r => r
def Res.gone (i : Nat) : Res → Res
  | .ok s ρ v => .ok (s.gone i) ρ v
  | .brk s ρ v => .brk (s.gone i) ρ v
  | .cont s ρ => .cont (s.gone i) ρ
  | .ret s ρ v => .ret (s.gone i) ρ v
  | r => r
def run (pr : List Fun) : Nat → Expr → State → Env → Res
  | 0, _, _, _ => .out
  | n+1, e, st, ρ => match e with
    | .lit => .ok st ρ []
    | .view a => .ok st ρ [ρ.p a]
    | .var x => .ok st ρ (ρ.v x)
    | .mk e f => (run pr n e st ρ).then fun st ρ v => (run pr n f st ρ).then fun st ρ w => .ok st ρ (v ++ w)
    | .let_ x e f => (run pr n e st ρ).then fun st ρ v => run pr n f st (ρ.set x v)
    | .seq e f => (run pr n e st ρ).then fun st ρ _ => run pr n f st ρ
    | .arr a e => (run pr n e st.new { ρ with p := fun b => if b = a then st.next else ρ.p b }).gone st.next
    | .set x e => (run pr n e st ρ).then fun st ρ v => .ok st (ρ.set x v) []
    | .repl x e => (run pr n e st ρ).then fun st ρ v => .ok st (ρ.set x v) (ρ.v x)
    | .if_ e f => if st.coin.1 then run pr n e st.coin.2 ρ else run pr n f st.coin.2 ρ
    | .match_ e x f g => (run pr n e st ρ).then fun st ρ v => if st.coin.1 then run pr n f st.coin.2 (ρ.set x v) else run pr n g st.coin.2 ρ
    | .loop I e => match run pr n e st ρ with
      | .ok st ρ _ => run pr n (.loop I e) st ρ
      | .cont st ρ => run pr n (.loop I e) st ρ
      | .brk st ρ v => .ok st ρ v
      | r => r
    | .brk e => (run pr n e st ρ).then fun st ρ v => .brk st ρ v
    | .cont => .cont st ρ
    | .ret e => (run pr n e st ρ).then fun st ρ v => .ret st ρ v
    | .try_ err e => (run pr n e st ρ).then fun st ρ v => if st.coin.1 then .ok st.coin.2 ρ v else .ret st.coin.2 ρ (if err then v else [])
    | .clo e => match run pr n e st ρ with
      | .ret st ρ v => .ok st ρ v
      | .ok st ρ v => .ok st ρ v
      | .out => .out
      | _ => .bad
    | .call k e f => (run pr n e st ρ).then fun st ρ v => (run pr n f st ρ).then fun st ρ w => match pr[k]? with
      | none => .bad
      | some fn => match run pr n fn.body st ⟨fun x => if x = 0 then v else if x = 1 then w else [], fun _ => 0⟩ with
        | .ret st _ v => .ok st ρ v
        | .ok st _ v => .ok st ρ v
        | .out => .out
        | _ => .bad
    | .use e => (run pr n e st ρ).then fun st ρ v => if v.all st.live then .ok st ρ [] else .bad

/-! ## The check: one function for each rule -/
/-- A value and all variables, at one point. -/
structure Way where
  A : Abs
  d : D
/-- Behind it, and at each way out: `break`, `continue`, `return`. `none`: nobody comes there. -/
structure Out where
  n : Option Way
  b : Option Way
  c : Option Way
  r : Option Way
abbrev Rule := Form → Bool
/-- **The rule**: what the value looks at goes with the value. (With `false`: it is forgotten.) -/
def hand (R : Rule) (k : Form) (d : D) : D := if R k then d else some []
/-- One value of two. -/
def both : D → D → D
  | some a, some b => some (a ++ b)
  | _, _ => none
/-- The place `a` ends: what may look at it cannot be used. -/
def end1 (a : Nat) : D → D
  | some l => if l.contains (.loc a) then none else some l
  | none => none
def Way.end (a : Nat) (w : Way) : Way := ⟨w.A.map (end1 a), end1 a w.d⟩
/-- Ways meet: of all that is known, both. -/
def meet : Option Way → Option Way → Option Way
  | some a, some b => some ⟨List.zipWith both a.A b.A, both a.d b.d⟩
  | none, b => b
  | a, none => a
def Out.meet (o o' : Out) : Out := ⟨Move.meet o.n o'.n, Move.meet o.b o'.b, Move.meet o.c o'.c, Move.meet o.r o'.r⟩
def Out.end (a : Nat) (o : Out) : Out := ⟨o.n.map (.end a), o.b.map (.end a), o.c.map (.end a), o.r.map (.end a)⟩
/-- What comes behind it. -/
def Out.then (o : Out) (f : Way → Option Out) : Option Out := match o.n with
  | none => some o
  | some w => (f w).map fun o' => ⟨o'.n, Move.meet o.b o'.b, Move.meet o.c o'.c, Move.meet o.r o'.r⟩
def on (w : Way) : Out := ⟨some w, none, none, none⟩
def get (A : Abs) (x : Nat) : D := (A[x]?).join
def le1 : D → D → Bool
  | _, none => true
  | some a, some b => a.all b.contains
  | none, some _ => false
def le (A B : Abs) : Bool := (List.range B.length).all fun x => le1 (get A x) (get B x)
def upto (w : Option Way) (B : Abs) : Bool := match w with
  | none => true
  | some w => le w.A B
def known (sc : List Nat) (A : Abs) : Bool := A.all fun
  | some l => l.all fun
    | .loc a => sc.contains a
    | .par _ => true
  | none => true
def frm (fn : Fun) (d e : D) : D := both (if fn.frm.contains 0 then d else some []) (if fn.frm.contains 1 then e else some [])
section
variable (pr : List Fun) (R : Rule)
/-- `sc`: the arrays that are there now -/
def chk (sc : List Nat) : Expr → Abs → Option Out
  | .lit, A => some (on ⟨A, some []⟩)
  | .view a, A => if sc.contains a then some (on ⟨A, some [.loc a]⟩) else none
  | .var x, A => if (get A x).isSome then some (on ⟨A, get A x⟩) else none
  | .mk e f, A => (chk sc e A).bind fun o => o.then fun w => (chk sc f w.A).bind fun o => o.then fun w' => some (on ⟨w'.A, both (hand R .mk w.d) (hand R .mk w'.d)⟩)
  | .let_ x e f, A => (chk sc e A).bind fun o => o.then fun w => (chk sc f (w.A.set x (hand R .let_ w.d))).map fun o => { o with n := o.n.map fun w => ⟨w.A, hand R .block w.d⟩ }
  | .seq e f, A => (chk sc e A).bind fun o => o.then fun w => chk sc f w.A
  | .arr a e, A => if sc.contains a then none else (chk (a :: sc) e A).map (.end a)
  | .set x e, A => (chk sc e A).bind fun o => o.then fun w => some (on ⟨w.A.set x (hand R .set w.d), some []⟩)
  | .repl x e, A => (chk sc e A).bind fun o => o.then fun w => some (on ⟨w.A.set x (hand R .arg w.d), hand R .repl (get w.A x)⟩)
  | .if_ e f, A => (chk sc e A).bind fun o => (chk sc f A).map fun o' => let o := o.meet o'; { o with n := o.n.map fun w => ⟨w.A, hand R .if_ w.d⟩ }
  | .match_ e x f g, A => (chk sc e A).bind fun o => o.then fun w => (chk sc f (w.A.set x (hand R .match_ w.d))).bind fun o => (chk sc g w.A).map o.meet
  | .loop I e, A => if le A I && known sc I then (chk sc e I).bind fun o => if upto o.n I && upto o.c I then some ⟨o.b, none, none, o.r⟩ else none else none
  | .brk e, A => (chk sc e A).bind fun o => o.then fun w => some ⟨none, some ⟨w.A, hand R .brk w.d⟩, none, none⟩
  | .cont, A => some ⟨none, none, some ⟨A, some []⟩, none⟩
  | .ret e, A => (chk sc e A).bind fun o => o.then fun w => some ⟨none, none, none, some ⟨w.A, hand R .ret w.d⟩⟩
  | .try_ err e, A => (chk sc e A).bind fun o => o.then fun w => some ⟨some ⟨w.A, hand R .try_ w.d⟩, none, none, some ⟨w.A, if err then hand R .try_ w.d else some []⟩⟩
  | .clo e, A => (chk sc e A).bind fun o => if o.b.isNone && o.c.isNone then some ⟨(meet o.n o.r).map fun w => ⟨w.A, hand R .clo w.d⟩, none, none, none⟩ else none
  | .call k e f, A => (chk sc e A).bind fun o => o.then fun w => (chk sc f w.A).bind fun o => o.then fun w' => if w.d.isNone || w'.d.isNone then none else (pr[k]?).map fun fn => on ⟨w'.A, frm fn (hand R .arg w.d) (hand R .arg w'.d)⟩
  | .use e, A => (chk sc e A).bind fun o => o.then fun w => if w.d.isSome then some (on ⟨w.A, some []⟩) else none
end
/-- The result of a function looks only at what it says. -/
def gives (fn : Fun) : Option Way → Bool
  | none => true
  | some w => match w.d with
    | some l => l.all fun
      | .par i => fn.frm.contains i
      | .loc _ => false
    | none => false
def begin_ (fn : Fun) : Abs := (List.range fn.vars).map fun x => some (if x < 2 then [.par x] else [])
def chkFun (pr : List Fun) (R : Rule) (fn : Fun) : Bool := match chk pr R [] fn.body (begin_ fn) with
  | some o => gives fn o.n && gives fn o.r && o.b.isNone && o.c.isNone
  | none => false
def check (R : Rule) (pr : List Fun) (main : Fun) : Bool := chkFun pr R main && pr.all (chkFun pr R)
def always : Rule := fun _ => true

/-! ## It is right -/
/-- `s` stands for the place `i`. `P`: the arguments -/
def Is (P : Nat → Val) (ρ : Env) : Src → Nat → Prop
  | .loc a, i => i = ρ.p a
  | .par j, i => i ∈ P j
def Has (P : Nat → Val) (sc : List Nat) (ρ : Env) (d : D) (v : Val) : Prop :=
  ∀ l, d = some l → (∀ i ∈ v, ∃ s ∈ l, Is P ρ s i) ∧ ∀ a, .loc a ∈ l → a ∈ sc
structure Inv (P : Nat → Val) (sc : List Nat) (st : State) (ρ : Env) : Prop where
  sc : ∀ a ∈ sc, st.live (ρ.p a) = true ∧ ρ.p a < st.next
  par : ∀ j, ∀ i ∈ P j, st.live i = true ∧ i < st.next
def Vars (P : Nat → Val) (sc : List Nat) (ρ : Env) (A : Abs) : Prop := ∀ x, Has P sc ρ (get A x) (ρ.v x)
/-- What was there is there. -/
structure Fr (sc : List Nat) (st : State) (ρ : Env) (st' : State) (ρ' : Env) : Prop where
  next : st.next ≤ st'.next
  live : ∀ i, i < st.next → st'.live i = st.live i
  p : ∀ a ∈ sc, ρ'.p a = ρ.p a
def At (P : Nat → Val) (sc : List Nat) (st : State) (ρ : Env) (w : Option Way) (st' : State) (ρ' : Env) (v : Val) : Prop :=
  ∃ w', w = some w' ∧ Fr sc st ρ st' ρ' ∧ Vars P sc ρ' w'.A ∧ Has P sc ρ' w'.d v
def Good (P : Nat → Val) (sc : List Nat) (st : State) (ρ : Env) (o : Out) : Res → Prop
  | .ok s r v => At P sc st ρ o.n s r v
  | .brk s r v => At P sc st ρ o.b s r v
  | .cont s r => At P sc st ρ o.c s r []
  | .ret s r v => At P sc st ρ o.r s r v
  | .bad => False
  | .out => True

variable {P : Nat → Val} {sc : List Nat} {st st' st'' : State} {ρ ρ' ρ'' : Env}
theorem Fr.refl : Fr sc st ρ st ρ := ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl⟩
theorem Fr.trans (a : Fr sc st ρ st' ρ') (b : Fr sc st' ρ' st'' ρ'') : Fr sc st ρ st'' ρ'' :=
  ⟨Nat.le_trans a.next b.next, fun i h => (b.live i (Nat.lt_of_lt_of_le h a.next)).trans (a.live i h), fun x h => (b.p x h).trans (a.p x h)⟩
theorem Inv.on (h : Inv P sc st ρ) (f : Fr sc st ρ st' ρ') : Inv P sc st' ρ' :=
  ⟨fun a m => by have := h.sc a m; rw [f.p a m, f.live _ this.2]; exact ⟨this.1, Nat.lt_of_lt_of_le this.2 f.next⟩,
   fun j i m => by have := h.par j i m; rw [f.live _ this.2]; exact ⟨this.1, Nat.lt_of_lt_of_le this.2 f.next⟩⟩
theorem Has.nil : Has P sc ρ (some []) [] := fun l e => by cases e; exact ⟨by simp, by simp⟩
theorem Has.empty {d : D} (h : ∀ l, d = some l → ∀ a, .loc a ∈ l → a ∈ sc) : Has P sc ρ d [] := fun l e => ⟨by simp, h l e⟩
theorem Has.same {d v} (h : Has P sc ρ d v) (e : ρ'.p = ρ.p) : Has P sc ρ' d v := fun l q => by
  refine ⟨fun i m => ?_, (h l q).2⟩
  obtain ⟨s, ms, t⟩ := (h l q).1 i m
  refine ⟨s, ms, ?_⟩; cases s <;> simpa [Is, e] using t
theorem Has.later {d v} (h : Has P sc ρ d v) (f : Fr sc st ρ st' ρ') : Has P sc ρ' d v := fun l e => by
  refine ⟨fun i m => ?_, (h l e).2⟩
  obtain ⟨t, mt, z⟩ := (h l e).1 i m
  refine ⟨t, mt, ?_⟩
  cases t with
  | par => exact z
  | loc b => simp only [Is] at z ⊢; rw [z, f.p b ((h l e).2 b mt)]
/-- It is there: every place that such a value looks at. -/
theorem Has.there {l v} (h : Has P sc ρ (some l) v) (i : Inv P sc st ρ) : ∀ j ∈ v, st.live j = true ∧ j < st.next := by
  intro j m
  obtain ⟨t, mt, z⟩ := (h _ rfl).1 j m
  cases t with
  | par k => exact i.par k j z
  | loc b => rw [z]; exact i.sc b ((h _ rfl).2 b mt)
theorem Has.both_l {d e v} (h : Has P sc ρ d v) (h' : ∀ l, e = some l → ∀ a, .loc a ∈ l → a ∈ sc) : Has P sc ρ (both d e) v := by
  intro l q; cases d <;> cases e <;> simp [both] at q
  subst q; rename_i l l'
  refine ⟨fun i m => ?_, fun a m => ?_⟩
  · obtain ⟨s, ms, t⟩ := (h _ rfl).1 i m; exact ⟨s, by simp [ms], t⟩
  · rcases List.mem_append.1 m with m | m
    · exact (h _ rfl).2 a m
    · exact h' _ rfl a m
theorem Has.both_r {d e v} (h : Has P sc ρ e v) (h' : ∀ l, d = some l → ∀ a, .loc a ∈ l → a ∈ sc) : Has P sc ρ (both d e) v := by
  intro l q; cases d <;> cases e <;> simp [both] at q
  subst q; rename_i l l'
  refine ⟨fun i m => ?_, fun a m => ?_⟩
  · obtain ⟨s, ms, t⟩ := (h _ rfl).1 i m; exact ⟨s, by simp [ms], t⟩
  · rcases List.mem_append.1 m with m | m
    · exact h' _ rfl a m
    · exact (h _ rfl).2 a m
theorem Has.add {d e v w} (h : Has P sc ρ d v) (h' : Has P sc ρ e w) : Has P sc ρ (both d e) (v ++ w) := by
  intro l q
  have a := (h.both_l fun l e => (h' l e).2) l q
  have b := (h'.both_r fun l e => (h l e).2) l q
  exact ⟨fun i m => (List.mem_append.1 m).elim (a.1 i) (b.1 i), a.2⟩
theorem Has.less {d e v} (h : Has P sc ρ d v) (l : le1 d e = true) (k : ∀ l, e = some l → ∀ a, .loc a ∈ l → a ∈ sc) : Has P sc ρ e v := by
  intro m q; subst q
  cases d with
  | none => simp [le1] at l
  | some l' =>
    simp only [le1, List.all_eq_true, List.contains_iff_mem] at l
    exact ⟨fun i mi => by obtain ⟨s, ms, t⟩ := (h _ rfl).1 i mi; exact ⟨s, l s ms, t⟩, k _ rfl⟩

/-- What is known names only arrays that are there: that is so for each part, whoever comes there or not. -/
def Kn (sc : List Nat) (d : D) : Prop := ∀ l, d = some l → ∀ a, .loc a ∈ l → a ∈ sc
def KnA (sc : List Nat) (A : Abs) : Prop := ∀ x, Kn sc (get A x)
def KnW (sc : List Nat) (w : Option Way) : Prop := ∀ w', w = some w' → KnA sc w'.A ∧ Kn sc w'.d
structure KnO (sc : List Nat) (o : Out) : Prop where
  n : KnW sc o.n
  b : KnW sc o.b
  c : KnW sc o.c
  r : KnW sc o.r
theorem Kn.nil : Kn sc (some []) := fun l e => by cases e; simp
theorem Kn.both {d e} (h : Kn sc d) (h' : Kn sc e) : Kn sc (both d e) := by
  intro l q; cases d <;> cases e <;> simp [Move.both] at q
  subst q; intro a m
  exact (List.mem_append.1 m).elim (h _ rfl a) (h' _ rfl a)
theorem get_zip (A B : Abs) (x) : get (List.zipWith both A B) x = both (get A x) (get B x) := by
  simp only [get, List.getElem?_zipWith]
  cases A[x]? with
  | none => cases B[x]? <;> simp [both]
  | some a => cases B[x]? with
    | none => cases a <;> simp [both]
    | some b => simp
theorem get_map (a) (A : Abs) (x) : get (A.map (end1 a)) x = end1 a (get A x) := by
  simp only [get, List.getElem?_map]; cases A[x]? <;> simp [end1]
theorem get_set (A : Abs) (x y d) : get (A.set x d) y = if y = x then (if x < A.length then d else none) else get A y := by
  simp only [get, List.getElem?_set]
  by_cases h : x = y
  · subst h; by_cases q : x < A.length <;> simp [q]
  · simp [h, Ne.symm h]
theorem KnA.set {A x d} (h : KnA sc A) (k : Kn sc d) : KnA sc (A.set x d) := by
  intro y; rw [get_set]; split
  · split
    · exact k
    · intro l e; cases e
  · exact h y
theorem KnW.meet {w w'} (h : KnW sc w) (h' : KnW sc w') : KnW sc (meet w w') := by
  cases w with
  | none => simpa [Move.meet] using h'
  | some a => cases w' with
    | none => simpa [Move.meet] using h
    | some b =>
      intro z e; simp [Move.meet] at e; subst e
      exact ⟨fun x => by rw [get_zip]; exact ((h _ rfl).1 x).both ((h' _ rfl).1 x), (h _ rfl).2.both (h' _ rfl).2⟩
theorem KnW.none : KnW sc none := fun _ e => by cases e
theorem KnW.some {A d} (h : KnA sc A) (k : Kn sc d) : KnW sc (some ⟨A, d⟩) := fun _ e => by cases e; exact ⟨h, k⟩
theorem KnO.on {A d} (h : KnA sc A) (k : Kn sc d) : KnO sc (on ⟨A, d⟩) := ⟨.some h k, .none, .none, .none⟩
theorem KnO.then {o : Out} {f o'} (h : KnO sc o) (e : o.then f = some o') (k : ∀ w o', o.n = some w → KnA sc w.A → Kn sc w.d → f w = some o' → KnO sc o') : KnO sc o' := by
  simp only [Out.then] at e; split at e
  · cases e; exact h
  · rename_i w q
    obtain ⟨o'', e₁, rfl⟩ := Option.map_eq_some_iff.1 e
    have i := k w o'' q (h.n w q).1 (h.n w q).2 e₁
    exact ⟨i.n, h.b.meet i.b, h.c.meet i.c, h.r.meet i.r⟩
theorem Kn.end1 {a d} (h : Kn (a :: sc) d) : Kn sc (end1 a d) := by
  intro l e b m
  cases d with
  | none => cases e
  | some l' =>
    simp only [Move.end1] at e; split at e
    · cases e
    · rename_i n
      cases e
      rcases List.mem_cons.1 (h _ rfl b m) with rfl | k
      · exact absurd (List.contains_iff_mem.2 m) n
      · exact k
theorem KnW.end {a w} (h : KnW (a :: sc) w) : KnW sc (w.map (.end a)) := by
  intro z e; obtain ⟨w', rfl, rfl⟩ := Option.map_eq_some_iff.1 e
  exact ⟨fun x => by simp only [Way.end, get_map]; exact ((h _ rfl).1 x).end1, (h _ rfl).2.end1⟩
theorem known_ok {A} (h : known sc A = true) : KnA sc A := by
  intro x l e a m
  simp only [get] at e
  cases q : A[x]? with
  | none => rw [q] at e; cases e
  | some d =>
    rw [q] at e; simp at e; subst e
    have := (List.all_eq_true.1 h) _ (List.mem_of_getElem? q)
    simpa using (List.all_eq_true.1 this) _ m
theorem KnW.map {k} {w : Option Way} (h : KnW sc w) : KnW sc (w.map fun w => ⟨w.A, hand always k w.d⟩) := by
  intro z e; obtain ⟨w', rfl, rfl⟩ := Option.map_eq_some_iff.1 e; exact h _ rfl

theorem At.meet_l {w w' v} (h : At P sc st ρ w st' ρ' v) (k : KnW sc w') : At P sc st ρ (meet w w') st' ρ' v := by
  obtain ⟨z, rfl, f, a, d⟩ := h
  cases w' with
  | none => exact ⟨z, rfl, f, a, d⟩
  | some y => exact ⟨_, rfl, f, fun x => by rw [get_zip]; exact (a x).both_l ((k _ rfl).1 x), d.both_l (k _ rfl).2⟩
theorem At.meet_r {w w' v} (h : At P sc st ρ w' st' ρ' v) (k : KnW sc w) : At P sc st ρ (meet w w') st' ρ' v := by
  obtain ⟨z, rfl, f, a, d⟩ := h
  cases w with
  | none => exact ⟨z, rfl, f, a, d⟩
  | some y => exact ⟨_, rfl, f, fun x => by rw [get_zip]; exact (a x).both_r ((k _ rfl).1 x), d.both_r (k _ rfl).2⟩
theorem At.from {w v} (f : Fr sc st ρ st' ρ') (h : At P sc st' ρ' w st'' ρ'' v) : At P sc st ρ w st'' ρ'' v := by
  obtain ⟨z, e, g, a, d⟩ := h; exact ⟨z, e, f.trans g, a, d⟩
theorem Good.from {o r} (f : Fr sc st ρ st' ρ') (h : Good P sc st' ρ' o r) : Good P sc st ρ o r := by
  cases r with
  | bad => exact h
  | out => trivial
  | _ => exact At.from f h
theorem Good.then {o o' : Out} {f r g} (h : Good P sc st ρ o r) (k : KnO sc o) (e : o.then f = some o')
    (kf : ∀ w o', o.n = some w → KnA sc w.A → Kn sc w.d → f w = some o' → KnO sc o')
    (n : ∀ w o' s q v, f w = some o' → Fr sc st ρ s q → Vars P sc q w.A → Has P sc q w.d v → Good P sc s q o' (g s q v)) : Good P sc st ρ o' (r.then g) := by
  simp only [Out.then] at e
  cases q : o.n with
  | none =>
    rw [q] at e; cases e
    cases r with
    | ok s r v => obtain ⟨_, x, _⟩ := h; rw [q] at x; cases x
    | _ => exact h
  | some w =>
    rw [q] at e
    obtain ⟨o'', e₁, rfl⟩ := Option.map_eq_some_iff.1 e
    have kk := kf w o'' q (k.n w q).1 (k.n w q).2 e₁
    cases r with
    | bad => exact h
    | out => trivial
    | brk s r v => exact h.meet_l kk.b
    | cont s r => exact h.meet_l kk.c
    | ret s r v => exact h.meet_l kk.r
    | ok s r v =>
      obtain ⟨w', x, f, a, d⟩ := h; rw [q] at x; cases x
      have z := Good.from f (n w o'' s r v e₁ f a d)
      simp only [Res.then]
      cases y : g s r v with
      | ok => rw [y] at z; exact z
      | brk => rw [y] at z; exact At.meet_r z k.b
      | cont => rw [y] at z; exact At.meet_r z k.c
      | ret => rw [y] at z; exact At.meet_r z k.r
      | bad => rw [y] at z; exact z
      | out => trivial
theorem Good.meet_l {o o' r} (h : Good P sc st ρ o r) (k : KnO sc o') : Good P sc st ρ (o.meet o') r := by
  cases r with
  | bad => exact h
  | out => trivial
  | ok => exact At.meet_l h k.n
  | brk => exact At.meet_l h k.b
  | cont => exact At.meet_l h k.c
  | ret => exact At.meet_l h k.r
theorem Good.meet_r {o o' r} (h : Good P sc st ρ o' r) (k : KnO sc o) : Good P sc st ρ (o.meet o') r := by
  cases r with
  | bad => exact h
  | out => trivial
  | ok => exact At.meet_r h k.n
  | brk => exact At.meet_r h k.b
  | cont => exact At.meet_r h k.c
  | ret => exact At.meet_r h k.r
theorem KnO.meet {o o'} (h : KnO sc o) (h' : KnO sc o') : KnO sc (o.meet o') := ⟨h.n.meet h'.n, h.b.meet h'.b, h.c.meet h'.c, h.r.meet h'.r⟩

theorem hand_ok {k d} : hand always k d = d := rfl
theorem bind_some {α β} {a : Option α} {f : α → Option β} {b} (h : a.bind f = some b) : ∃ x, a = some x ∧ f x = some b := Option.bind_eq_some_iff.1 h
theorem chk_kn (pr) : ∀ {e : Expr} {sc A o}, KnA sc A → chk pr always sc e A = some o → KnO sc o
  | .lit, sc, A, o, k, h => by cases h; exact .on k .nil
  | .view a, sc, A, o, k, h => by
    simp only [chk] at h; split at h
    · rename_i m; cases h; exact .on k fun l e b q => by cases e; simp at q; subst q; simpa using m
    · cases h
  | .var x, sc, A, o, k, h => by
    simp only [chk] at h; split at h
    · cases h; exact .on k (k x)
    · cases h
  | .mk e f, sc, A, o, k, h => by
    obtain ⟨o₁, h₁, h⟩ := bind_some h
    refine (chk_kn pr k h₁).then h fun w _ _ a d h => ?_
    obtain ⟨o₂, h₂, h⟩ := bind_some h
    refine (chk_kn pr a h₂).then h fun w' _ _ a' d' h => ?_
    cases h; exact .on a' (d.both d')
  | .let_ x e f, sc, A, o, k, h => by
    obtain ⟨o₁, h₁, h⟩ := bind_some h
    refine (chk_kn pr k h₁).then h fun w _ _ a d h => ?_
    obtain ⟨o₂, h₂, rfl⟩ := Option.map_eq_some_iff.1 h
    have := chk_kn pr (a.set d) h₂
    exact ⟨this.n.map, this.b, this.c, this.r⟩
  | .seq e f, sc, A, o, k, h => by
    obtain ⟨o₁, h₁, h⟩ := bind_some h
    exact (chk_kn pr k h₁).then h fun w _ _ a d h => chk_kn pr a h
  | .arr a e, sc, A, o, k, h => by
    simp only [chk] at h; split at h
    · cases h
    · obtain ⟨o₁, h₁, rfl⟩ := Option.map_eq_some_iff.1 h
      have := chk_kn (sc := a :: sc) pr (fun x l e b m => List.mem_cons_of_mem _ (k x l e b m)) h₁
      exact ⟨this.n.end, this.b.end, this.c.end, this.r.end⟩
  | .set x e, sc, A, o, k, h => by
    obtain ⟨o₁, h₁, h⟩ := bind_some h
    refine (chk_kn pr k h₁).then h fun w _ _ a d h => ?_
    cases h; exact .on (a.set d) .nil
  | .repl x e, sc, A, o, k, h => by
    obtain ⟨o₁, h₁, h⟩ := bind_some h
    refine (chk_kn pr k h₁).then h fun w _ _ a d h => ?_
    cases h; exact .on (a.set d) (a x)
  | .if_ e f, sc, A, o, k, h => by
    obtain ⟨o₁, h₁, h⟩ := bind_some h
    obtain ⟨o₂, h₂, rfl⟩ := Option.map_eq_some_iff.1 h
    have := (chk_kn pr k h₁).meet (chk_kn pr k h₂)
    exact ⟨this.n.map, this.b, this.c, this.r⟩
  | .match_ e x f g, sc, A, o, k, h => by
    obtain ⟨o₁, h₁, h⟩ := bind_some h
    refine (chk_kn pr k h₁).then h fun w _ _ a d h => ?_
    obtain ⟨o₂, h₂, h⟩ := bind_some h
    obtain ⟨o₃, h₃, rfl⟩ := Option.map_eq_some_iff.1 h
    exact (chk_kn pr (a.set d) h₂).meet (chk_kn pr a h₃)
  | .loop I e, sc, A, o, k, h => by
    simp only [chk] at h; split at h
    · rename_i q; simp only [Bool.and_eq_true] at q
      obtain ⟨o₁, h₁, h⟩ := bind_some h
      have := chk_kn pr (known_ok q.2) h₁
      split at h
      · cases h; exact ⟨this.b, .none, .none, this.r⟩
      · cases h
    · cases h
  | .brk e, sc, A, o, k, h => by
    obtain ⟨o₁, h₁, h⟩ := bind_some h
    refine (chk_kn pr k h₁).then h fun w _ _ a d h => ?_
    cases h; exact ⟨.none, .some a d, .none, .none⟩
  | .cont, sc, A, o, k, h => by cases h; exact ⟨.none, .none, .some k .nil, .none⟩
  | .ret e, sc, A, o, k, h => by
    obtain ⟨o₁, h₁, h⟩ := bind_some h
    refine (chk_kn pr k h₁).then h fun w _ _ a d h => ?_
    cases h; exact ⟨.none, .none, .none, .some a d⟩
  | .try_ err e, sc, A, o, k, h => by
    obtain ⟨o₁, h₁, h⟩ := bind_some h
    refine (chk_kn pr k h₁).then h fun w _ _ a d h => ?_
    cases h; exact ⟨.some a d, .none, .none, .some a (by split; exact d; exact .nil)⟩
  | .clo e, sc, A, o, k, h => by
    obtain ⟨o₁, h₁, h⟩ := bind_some h
    have := chk_kn pr k h₁
    split at h
    · cases h; exact ⟨(this.n.meet this.r).map, .none, .none, .none⟩
    · cases h
  | .call j e f, sc, A, o, k, h => by
    obtain ⟨o₁, h₁, h⟩ := bind_some h
    refine (chk_kn pr k h₁).then h fun w _ _ a d h => ?_
    obtain ⟨o₂, h₂, h⟩ := bind_some h
    refine (chk_kn pr a h₂).then h fun w' _ _ a' d' h => ?_
    split at h; · cases h
    obtain ⟨fn, _, rfl⟩ := Option.map_eq_some_iff.1 h
    exact .on a' (Kn.both (by split; exact d; exact .nil) (by split; exact d'; exact .nil))
  | .use e, sc, A, o, k, h => by
    obtain ⟨o₁, h₁, h⟩ := bind_some h
    refine (chk_kn pr k h₁).then h fun w _ _ a d h => ?_
    split at h
    · cases h; exact .on a .nil
    · cases h

theorem Vars.kn {A} (h : Vars P sc ρ A) : KnA sc A := fun x l e => (h x l e).2
theorem Vars.set {A x d v} (h : Vars P sc ρ A) (q : Has P sc ρ d v) : Vars P sc (ρ.set x v) (A.set x d) := by
  intro y; rw [get_set]; simp only [Env.set]
  by_cases e : y = x
  · simp only [e, ite_true]; split
    · exact q.same rfl
    · intro l e; cases e
  · simp only [e, ite_false]; exact (h y).same rfl
theorem Fr.set {x v} : Fr sc st ρ st (ρ.set x v) := ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl⟩
theorem Fr.coin : Fr sc st ρ st.coin.2 ρ := by
  have : st.coin.2.next = st.next ∧ st.coin.2.live = st.live := by unfold State.coin; split <;> exact ⟨rfl, rfl⟩
  exact ⟨by rw [this.1]; exact Nat.le_refl _, fun _ _ => by rw [this.2], fun _ _ => rfl⟩
theorem le_ok {A B} (h : Vars P sc ρ A) (l : le A B = true) (k : KnA sc B) : Vars P sc ρ B := by
  intro x
  by_cases q : x < B.length
  · exact (h x).less ((List.all_eq_true.1 l) x (List.mem_range.2 q)) (k x)
  · intro l e; simp [get, List.getElem?_eq_none (Nat.not_lt.1 q)] at e
theorem At.end {a w v} (n : a ∉ sc) (i : Inv P sc st ρ)
    (h : At P (a :: sc) st.new { ρ with p := fun b => if b = a then st.next else ρ.p b } w st' ρ' v) :
    At P sc st ρ (w.map (.end a)) (st'.gone st.next) ρ' v := by
  obtain ⟨z, rfl, f, vs, d⟩ := h
  have ne : ∀ b ∈ sc, b ≠ a := fun b m e => n (e ▸ m)
  have one : ∀ {d v}, Has P (a :: sc) ρ' d v → Has P sc ρ' (end1 a d) v := by
    intro d v h l e
    refine ⟨?_, Kn.end1 (fun l e => (h l e).2) l e⟩
    cases d with
    | none => cases e
    | some l' =>
      simp only [end1] at e; split at e
      · cases e
      · cases e; exact (h _ rfl).1
  refine ⟨_, rfl, ⟨?_, fun j l => ?_, fun b m => ?_⟩, fun x => by simp only [Way.end, get_map]; exact one (vs x), one d⟩
  · have := f.next; simp only [State.new] at this; simp only [State.gone]; omega
  · have := f.live j (by simp only [State.new]; omega)
    have q : j ≠ st.next := Nat.ne_of_lt l
    simp only [State.gone, q, ite_false, this, State.new]
  · rw [f.p b (List.mem_cons_of_mem _ m)]; simp [ne b m]
theorem fresh {a A} (n : a ∉ sc) (i : Inv P sc st ρ) (h : Vars P sc ρ A) :
    Inv P (a :: sc) st.new { ρ with p := fun b => if b = a then st.next else ρ.p b } ∧ Vars P (a :: sc) { ρ with p := fun b => if b = a then st.next else ρ.p b } A := by
  have ne : ∀ b ∈ sc, b ≠ a := fun b m e => n (e ▸ m)
  refine ⟨⟨fun b m => ?_, fun j k m => ?_⟩, fun x l e => ⟨fun j m => ?_, fun b m => List.mem_cons_of_mem _ ((h x l e).2 b m)⟩⟩
  · by_cases q : b = a
    · simp [q, State.new]
    · have m := (List.mem_cons.1 m).resolve_left q
      have := i.sc b m
      simp only [q, ite_false, State.new, Nat.ne_of_lt this.2, this.1]; exact ⟨trivial, by omega⟩
  · have := i.par j k m
    simp only [State.new, Nat.ne_of_lt this.2, ite_false, this.1]; exact ⟨trivial, by omega⟩
  · obtain ⟨s, ms, t⟩ := (h x l e).1 j m
    refine ⟨s, ms, ?_⟩
    cases s with
    | par => exact t
    | loc b => have := ne b ((h x l e).2 b ms); simpa [Is, this] using t

theorem run_ok {pr : List Fun} (all : ∀ fn ∈ pr, chkFun pr always fn = true) : ∀ {n} {e : Expr} {P sc A o st ρ}, chk pr always sc e A = some o → Inv P sc st ρ → Vars P sc ρ A → Good P sc st ρ o (run pr n e st ρ)
  | 0, _, _, _, _, _, _, _, _, _, _ => trivial
  | n+1, e, P, sc, A, o, st, ρ, h, i, vs => by
    have kn := vs.kn
    cases e with
    | lit => cases h; exact ⟨_, rfl, .refl, vs, .nil⟩
    | view a =>
      simp only [chk] at h; split at h
      · rename_i m; cases h
        exact ⟨_, rfl, .refl, vs, fun l e => by cases e; exact ⟨fun j m => ⟨.loc a, by simp, by simpa [Is] using m⟩, fun b q => by simp at q; subst q; simpa using m⟩⟩
      · cases h
    | var x =>
      simp only [chk] at h; split at h
      · cases h; exact ⟨_, rfl, .refl, vs, vs x⟩
      · cases h
    | mk e f =>
      obtain ⟨o₁, h₁, h⟩ := bind_some h
      refine (run_ok all h₁ i vs).then (chk_kn pr kn h₁) h (fun w _ _ a d h => ?_) fun w o' s q v h fr vs d => ?_
      · obtain ⟨o₂, h₂, h⟩ := bind_some h
        refine (chk_kn pr a h₂).then h fun w' _ _ a' d' h => ?_
        cases h; exact .on a' (d.both d')
      · obtain ⟨o₂, h₂, h⟩ := bind_some h
        refine (run_ok all h₂ (i.on fr) vs).then (chk_kn pr vs.kn h₂) h (fun w' _ _ a' d' h => ?_) fun w' o' s' q' v' h fr' vs' d' => ?_
        · cases h; exact .on a' (Kn.both (fun l e => (d l e).2) d')
        · cases h
          exact ⟨_, rfl, .refl, vs', Has.add (d.later fr') d'⟩
    | let_ x e f =>
      obtain ⟨o₁, h₁, h⟩ := bind_some h
      refine (run_ok all h₁ i vs).then (chk_kn pr kn h₁) h (fun w _ _ a d h => ?_) fun w o' s q v h fr vs d => ?_
      · obtain ⟨o₂, h₂, rfl⟩ := Option.map_eq_some_iff.1 h
        have := chk_kn pr (a.set d) h₂
        exact ⟨this.n.map, this.b, this.c, this.r⟩
      · obtain ⟨o₂, h₂, rfl⟩ := Option.map_eq_some_iff.1 h
        have g := (run_ok (n := n) all h₂ ((i.on fr).on .set) (vs.set d)).from (Fr.set (st := s) (ρ := q))
        cases y : run pr n f s (q.set x v) with
        | ok => rw [y] at g; obtain ⟨w', e, r⟩ := g; exact ⟨w', by simp [e, hand_ok], r⟩
        | _ => rw [y] at g; exact g
    | seq e f =>
      obtain ⟨o₁, h₁, h⟩ := bind_some h
      exact (run_ok all h₁ i vs).then (chk_kn pr kn h₁) h (fun w _ _ a d h => chk_kn pr a h) fun w o' s q v h fr vs d => run_ok all h (i.on fr) vs
    | arr a e =>
      simp only [chk] at h; split at h
      · cases h
      · rename_i m
        have m : a ∉ sc := by simpa using m
        obtain ⟨o₁, h₁, rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨i', vs'⟩ := fresh m i vs
        have g := run_ok (n := n) all h₁ i' vs'
        simp only [run]
        generalize run pr n e _ _ = r at g
        cases r with
        | bad => exact g
        | out => trivial
        | ok => exact At.end m i g
        | brk => exact At.end m i g
        | cont => exact At.end m i g
        | ret => exact At.end m i g
    | set x e =>
      obtain ⟨o₁, h₁, h⟩ := bind_some h
      refine (run_ok all h₁ i vs).then (chk_kn pr kn h₁) h (fun w _ _ a d h => ?_) fun w o' s q v h fr vs d => ?_
      · cases h; exact .on (a.set d) .nil
      · cases h; exact ⟨_, rfl, .set, vs.set d, .nil⟩
    | repl x e =>
      obtain ⟨o₁, h₁, h⟩ := bind_some h
      refine (run_ok all h₁ i vs).then (chk_kn pr kn h₁) h (fun w _ _ a d h => ?_) fun w o' s q v h fr vs d => ?_
      · cases h; exact .on (a.set d) (a x)
      · cases h; exact ⟨_, rfl, .set, vs.set d, (vs x).same rfl⟩
    | if_ e f =>
      obtain ⟨o₁, h₁, h⟩ := bind_some h
      obtain ⟨o₂, h₂, rfl⟩ := Option.map_eq_some_iff.1 h
      have map : ∀ {o : Out} {r}, Good P sc st ρ o r → Good P sc st ρ { o with n := o.n.map fun w => ⟨w.A, hand always .if_ w.d⟩ } r := by
        intro o r g
        cases r with
        | ok => obtain ⟨w', e, r⟩ := g; exact ⟨w', by simp [e, hand_ok], r⟩
        | _ => exact g
      simp only [run]; split
      · exact map (((run_ok all h₁ (i.on .coin) vs).from .coin).meet_l (chk_kn pr kn h₂))
      · exact map (((run_ok all h₂ (i.on .coin) vs).from .coin).meet_r (chk_kn pr kn h₁))
    | match_ e x f g =>
      obtain ⟨o₁, h₁, h⟩ := bind_some h
      refine (run_ok all h₁ i vs).then (chk_kn pr kn h₁) h (fun w _ _ a d h => ?_) fun w o' s q v h fr vs d => ?_
      · obtain ⟨o₂, h₂, h⟩ := bind_some h
        obtain ⟨o₃, h₃, rfl⟩ := Option.map_eq_some_iff.1 h
        exact (chk_kn pr (a.set d) h₂).meet (chk_kn pr a h₃)
      · obtain ⟨o₂, h₂, h⟩ := bind_some h
        obtain ⟨o₃, h₃, rfl⟩ := Option.map_eq_some_iff.1 h
        have kd : Kn sc w.d := fun l e => (d l e).2
        split
        · exact ((run_ok all h₂ (((i.on fr).on .coin).on .set) (vs.set d)).from (Fr.trans .coin .set)).meet_l (chk_kn pr vs.kn h₃)
        · exact ((run_ok all h₃ ((i.on fr).on .coin) vs).from .coin).meet_r (chk_kn pr (vs.kn.set kd) h₂)
    | loop I e =>
      have h' := h
      simp only [chk] at h; split at h
      · rename_i q; simp only [Bool.and_eq_true] at q
        obtain ⟨o₁, h₁, h⟩ := bind_some h
        split at h
        · rename_i uu; simp only [Bool.and_eq_true] at uu
          cases h
          have ki := known_ok q.2
          have g := run_ok (n := n) all h₁ i (le_ok vs q.1 ki)
          have rest : ∀ {w s r v}, upto w I = true → At P sc st ρ w s r v → Good P sc st ρ ⟨o₁.b, none, none, o₁.r⟩ (run pr n (.loop I e) s r) := by
            intro w s r v u g
            obtain ⟨w', rfl, fr, vs', _⟩ := g
            refine Good.from fr (run_ok (A := I) all ?_ (i.on fr) (le_ok vs' u ki))
            have : le I I = true := by
              simp only [le, List.all_eq_true]; intro x _
              cases get I x <;> simp [le1]
            simp only [chk, this, q.2, Bool.and_self, ite_true, h₁, Option.bind_some, uu.1, uu.2]
          simp only [run]
          generalize run pr n e st ρ = r at g
          cases r with
          | bad => exact g
          | out => trivial
          | ok => exact rest uu.1 g
          | cont => exact rest uu.2 g
          | brk => exact g
          | ret => exact g
        · cases h
      · cases h
    | brk e =>
      obtain ⟨o₁, h₁, h⟩ := bind_some h
      refine (run_ok all h₁ i vs).then (chk_kn pr kn h₁) h (fun w _ _ a d h => ?_) fun w o' s q v h fr vs d => ?_
      · cases h; exact ⟨.none, .some a d, .none, .none⟩
      · cases h; exact ⟨_, rfl, .refl, vs, d⟩
    | cont => cases h; exact ⟨_, rfl, .refl, vs, .nil⟩
    | ret e =>
      obtain ⟨o₁, h₁, h⟩ := bind_some h
      refine (run_ok all h₁ i vs).then (chk_kn pr kn h₁) h (fun w _ _ a d h => ?_) fun w o' s q v h fr vs d => ?_
      · cases h; exact ⟨.none, .none, .none, .some a d⟩
      · cases h; exact ⟨_, rfl, .refl, vs, d⟩
    | try_ err e =>
      obtain ⟨o₁, h₁, h⟩ := bind_some h
      refine (run_ok all h₁ i vs).then (chk_kn pr kn h₁) h (fun w _ _ a d h => ?_) fun w o' s q v h fr vs d => ?_
      · cases h; exact ⟨.some a d, .none, .none, .some a (by split; exact d; exact .nil)⟩
      · cases h
        by_cases c : s.coin.1 = true
        · simp only [c, ite_true]; exact ⟨_, rfl, .coin, vs, d⟩
        · simp only [c]
          refine ⟨_, rfl, .coin, vs, ?_⟩
          cases err
          · exact .nil
          · exact d
    | clo e =>
      obtain ⟨o₁, h₁, h⟩ := bind_some h
      have k := chk_kn pr kn h₁
      have g := run_ok (n := n) all h₁ i vs
      split at h
      · rename_i no; simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at no
        cases h
        have map : ∀ {w : Option Way} {s r v}, At P sc st ρ w s r v → At P sc st ρ (w.map fun w => ⟨w.A, hand always .clo w.d⟩) s r v := by
          intro w s r v g; obtain ⟨w', e, r⟩ := g; exact ⟨w', by simp [e, hand_ok], r⟩
        simp only [run]
        generalize run pr n e st ρ = r at g
        cases r with
        | bad => exact g
        | out => trivial
        | ok => exact map (At.meet_l g k.r)
        | ret => exact map (At.meet_r g k.n)
        | brk => obtain ⟨_, x, _⟩ := g; rw [no.1] at x; cases x
        | cont => obtain ⟨_, x, _⟩ := g; rw [no.2] at x; cases x
      · cases h
    | use e =>
      obtain ⟨o₁, h₁, h⟩ := bind_some h
      refine (run_ok all h₁ i vs).then (chk_kn pr kn h₁) h (fun w _ _ a d h => ?_) fun w o' s q v h fr vs d => ?_
      · split at h
        · cases h; exact .on a .nil
        · cases h
      · split at h
        · rename_i sm; cases h
          obtain ⟨l, e⟩ := Option.isSome_iff_exists.1 sm
          have i' := i.on fr
          have : v.all s.live = true := by
            rw [List.all_eq_true]; intro j m
            obtain ⟨t, mt, z⟩ := (d l e).1 j m
            cases t with
            | par k => exact (i'.par k j z).1
            | loc b => rw [z]; exact (i'.sc b ((d l e).2 b mt)).1
          simp only [this, ite_true]; exact ⟨_, rfl, .refl, vs, .nil⟩
        · cases h
    | call j e f =>
      obtain ⟨o₁, h₁, h⟩ := bind_some h
      refine (run_ok all h₁ i vs).then (chk_kn pr kn h₁) h (fun w _ _ a d h => ?_) fun w o' s q v h fr vs d => ?_
      · obtain ⟨o₂, h₂, h⟩ := bind_some h
        refine (chk_kn pr a h₂).then h fun w' _ _ a' d' h => ?_
        split at h; · cases h
        obtain ⟨fn, _, rfl⟩ := Option.map_eq_some_iff.1 h
        exact .on a' (Kn.both (by split; exact d; exact .nil) (by split; exact d'; exact .nil))
      · obtain ⟨o₂, h₂, h⟩ := bind_some h
        have kd : Kn sc w.d := fun l e => (d l e).2
        refine (run_ok all h₂ (i.on fr) vs).then (chk_kn pr vs.kn h₂) h (fun w' _ _ a' d' h => ?_) fun w' o' s' q' v' h fr' vs' d' => ?_
        · split at h; · cases h
          obtain ⟨fn, _, rfl⟩ := Option.map_eq_some_iff.1 h
          exact .on a' (Kn.both (by split; exact kd; exact .nil) (by split; exact d'; exact .nil))
        · split at h
          · cases h
          · rename_i sm
            obtain ⟨fn, hf, rfl⟩ := Option.map_eq_some_iff.1 h
            have ir := (i.on fr).on fr'
            have d := d.later fr'
            cases e₁ : w.d with
            | none => simp [e₁] at sm
            | some l => cases e₂ : w'.d with
              | none => simp [e₂] at sm
              | some l' =>
                rw [e₁] at d; rw [e₂] at d'
                have c := all fn (List.mem_of_getElem? hf)
                simp only [chkFun] at c; split at c
                · rename_i oc hc
                  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at c
                  have g := run_ok (n := n) (P := fun j => if j = 0 then v else if j = 1 then v' else []) (st := s') (ρ := ⟨fun x => if x = 0 then v else if x = 1 then v' else [], fun _ => 0⟩) all hc
                    ⟨by simp, fun j k m => by
                      split at m
                      · exact d.there ir k m
                      · split at m
                        · exact d'.there ir k m
                        · cases m⟩
                    (fun x l e => by
                      simp only [get, begin_, List.getElem?_map] at e
                      by_cases q : x < fn.vars
                      · simp only [List.getElem?_range q, Option.map_some, Option.join_some, Option.some.injEq] at e
                        subst e
                        by_cases z : x < 2
                        · simp only [z, ite_true]
                          exact ⟨fun j m => ⟨_, List.mem_singleton.2 rfl, m⟩, by simp⟩
                        · have : x ≠ 0 ∧ x ≠ 1 := by omega
                          simp [this]
                      · simp [List.getElem?_eq_none (by simpa using Nat.not_lt.1 q : (List.range fn.vars).length ≤ x)] at e)
                  have back : ∀ {w s'' r v''}, gives fn w = true → At (fun j => if j = 0 then v else if j = 1 then v' else []) [] s' ⟨fun x => if x = 0 then v else if x = 1 then v' else [], fun _ => 0⟩ w s'' r v'' →
                      At P sc s' q' (some ⟨w'.A, frm fn (hand always .arg (some l)) (hand always .arg (some l'))⟩) s'' q' v'' := by
                    intro w s'' r v'' gv ⟨z, e, fr'', _, dz⟩
                    subst e
                    refine ⟨_, rfl, ⟨fr''.next, fr''.live, fun _ _ => rfl⟩, vs', ?_⟩
                    simp only [gives] at gv; split at gv
                    · rename_i lz ez
                      have dz := dz _ ez
                      rw [List.all_eq_true] at gv
                      intro lo eo
                      refine ⟨fun j m => ?_, ?_⟩
                      · obtain ⟨t, mt, z⟩ := dz.1 j m
                        have := gv t mt
                        cases t with
                        | loc => cases this
                        | par k =>
                          simp only [Is] at z
                          simp only [hand_ok, frm] at eo
                          split at z
                          · rename_i k0; subst k0
                            simp only [this, ite_true] at eo
                            obtain ⟨t, a, b⟩ := (d _ rfl).1 j z
                            split at eo <;> simp only [both, Option.some.injEq] at eo <;> subst eo <;> exact ⟨t, List.mem_append.2 (.inl a), b⟩
                          · split at z
                            · rename_i k1; subst k1
                              simp only [this, ite_true] at eo
                              obtain ⟨t, a, b⟩ := (d' _ rfl).1 j z
                              split at eo <;> simp only [both, Option.some.injEq] at eo <;> subst eo <;> exact ⟨t, List.mem_append.2 (.inr a), b⟩
                            · cases z
                      · exact Kn.both (sc := sc) (by split; exact fun l e => (d l e).2; exact .nil) (by split; exact fun l e => (d' l e).2; exact .nil) lo eo
                    · cases gv
                  simp only [on, e₁, e₂, hf]
                  generalize run pr n fn.body s' _ = r at g
                  cases r with
                  | bad => exact g
                  | out => trivial
                  | ok => exact back c.1.1.1 g
                  | ret => exact back c.1.1.2 g
                  | brk => obtain ⟨_, x, _⟩ := g; rw [c.1.2] at x; cases x
                  | cont => obtain ⟨_, x, _⟩ := g; rw [c.2] at x; cases x
                · cases c

/-- At the start there is nothing. -/
def init (orc : List Bool) : State := ⟨fun _ => false, 0, orc⟩
def nobody : Env := ⟨fun _ => [], fun _ => 0⟩
/-- **No value is used after what it looks at has gone**, by whatever form it came there, for any number of steps. -/
theorem moves_safe {pr main} (h : check always pr main = true) (n orc) : run pr n main.body (init orc) nobody ≠ .bad := by
  simp only [check, Bool.and_eq_true, List.all_eq_true] at h
  have c := h.1
  simp only [chkFun] at c; split at c
  · rename_i o hc
    have g := run_ok (n := n) (P := fun _ => []) (st := init orc) (ρ := nobody) h.2 hc ⟨by simp, by simp⟩ (fun x l e => by
      simp only [get, begin_, List.getElem?_map] at e
      refine ⟨by simp [nobody], fun a m => ?_⟩
      by_cases q : x < main.vars
      · simp only [List.getElem?_range q, Option.map_some, Option.join_some, Option.some.injEq] at e
        subst e; split at m <;> simp at m
      · simp [List.getElem?_eq_none (by simpa using Nat.not_lt.1 q : (List.range main.vars).length ≤ x)] at e)
    intro b; rw [b] at g; exact g
  · cases c
#print axioms moves_safe
end Ku.Move
