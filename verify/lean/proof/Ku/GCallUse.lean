import Ku.GCallParts
import Ku.EventInLocCore
import Ku.GFirm
/-! # G 4: what the caller knows once the judge has looked at a call

`callUse` asks for each place that the callee uses (`Sum.touch`): what it stands for here is there and is looked at, and nothing that the callee writes
is used by another name. Here that is turned into words on the references that the machine finds (`outsAt`). -/
namespace Ku.G
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
variable {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact}

theorem LessV.trans {u v w : VF} (h : LessV u v) (k : LessV v w) : LessV u w :=
  ⟨k.1.trans h.1, k.2.1.trans h.2.1, k.2.2.elim (fun e => by rw [e]; exact h.2.2) .inr⟩
theorem Less.trans (h : Less f f1) (k : Less f1 f2) : Less f f2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.rest
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := k.rest
  refine ⟨k.size.trans h.size, fun x => LessV.trans (h.vs x) (k.vs x), fun l u hu => ?_, k.marks.trans h.marks, fun p hp => h.flags p (k.flags p hp),
    ⟨k1.trans h1, k2.trans h2, k3.trans h3, k4.trans h4, k5.trans h5, k6.trans h6⟩, k.asked.elim (fun e => by rw [e]; exact h.asked) .inr⟩
  obtain ⟨u1, i1, i2⟩ := h.outs l u hu; obtain ⟨u2, j1, j2⟩ := k.outs l u1 i1; exact ⟨u2, j1, LessV.trans i2 j2⟩
theorem Less.clean (h : Less f f') (hc : Clean c f' l) : Clean c f l := by
  obtain ⟨h1, h2, h3, h4, _⟩ := h.rest
  intro a b d
  have := hc a b d
  rw [h1, h2, h3, h4] at this
  refine ⟨this.1, fun o => ?_⟩
  have := this.2 o
  cases l <;> simp only [PastExempt, h3] at this ⊢ <;> exact this
theorem Less.renewed (h : Less f f') (hr : Renewed c g ρ st f) : Renewed c g ρ st f' := by
  obtain ⟨h1, h2, h3, _⟩ := h.rest
  intro old x d k r a b n s cl pr
  rw [h3]
  refine hr (h2 ▸ old) x d k r a b n s (Less.clean h cl) ?_
  intro o y e he
  have := pr (h2 ▸ o) y e he
  simpa only [PastExempt, h3] using this
theorem Tri.frame {H : Prop} {m : J α} (h : Tri c P m Q) : Tri c (fun w => P w ∧ H) m fun a w => Q a w ∧ H := ⟨h.mono, fun w hw he => ⟨h.spec w hw.1 he, hw.2⟩⟩
theorem tri_lentNow {P : W → Prop} : Tri c P lentNow fun _ w => P w := ⟨fun _ h => h, fun _ h _ => h⟩

/-- What `looks` says of a place: nobody began an arena again behind it, or it got another value since, or the caller is told. -/
structure Ready (c : Cx) (f : Fact) (l : Loc) : Prop where
  clean : Clean c f l
  asks : AsksFor c f l
  past : PastRecorded c f l
theorem tri_looks_ready {l : Loc} : Tri c (fun w => w.f = f) (looks l) fun _ w => w.f = f ∧ Ready c f l :=
  (both (both tri_looks tri_looks_asks) tri_looks_recorded).post fun _ _ h => ⟨h.1.1.1, h.1.1.2, h.1.2.2, h.2.2⟩
theorem Less.ready (h : Less f f') (hr : Ready c f' l) : Ready c f l := by
  refine ⟨Less.clean h hr.clean, fun n e => ?_, fun o y d e => ?_⟩
  · rw [← h.rest.2.2.2.1]; exact hr.asks n e
  · have := hr.past (h.rest.2.1 ▸ o) y d e
    simpa only [PastExempt, h.rest.2.2.1] using this
/-- And a variable has no value that went bad. -/
def Whole' (f : Fact) (l : Loc) : Prop := ∀ y, l = .var y → ∀ w, (f.vs.getD y {}).has ≠ .bad w

/-- What `seenAs` makes of a loan of the callee: for the references that it finds at its place, and from there on by its way. -/
def Stands (c : Cx) (g : Call) (ρ : Env) (st : St) (first : Nat → Ref → Prop) (l : Loan) (b : List Loan) : Prop := match l.loc with
  | .out x d => ∃ m : List Loan, b = m.map (fun a => { a.then_ l with w := a.w && l.w }) ∧ Told g ρ st (outsAt st first x d) m ∧
      ∀ k, firmAt c g st first x d k → Hits g m k
  | .var _ => True
  | _ => b = [l]
/-- This is by one name what is used by another one, and a write there changes what lies there. -/
def clash (c : Cx) (s : Judge.Sum) (turn : List Nat) (m : Loc) (x y : Loan) : Bool :=
  let own := match x.loc with | .var _ | .out .. | .glob _ => true | _ => false
  let deep := !turn.isEmpty && ((insides y.way).any turn.contains || s.inner.any fun (u, e) => u == m && turn.contains e)
  x.loc == y.loc && (own && !(x.far || y.far) || deep) && (!(c.exact x.loc) || meets x.way y.way)

/-- One reference of the callee leads to what is changed, and another one of the same name into it. -/
def below (c : Cx) (turn : List Nat) (x y : Loan) : Bool :=
  x.loc == y.loc && (!(c.exact x.loc) || meets x.way y.way) && (insides (if c.exact x.loc then y.way.drop x.way.length else y.way)).any turn.contains

/-- **What is known of a call that the judge lets pass**, of a function that has no variables of others. `used`: what the places that it looks at stand for. -/
structure Uses (c : Cx) (g : Call) (ρ : Env) (st : St) (f : Fact) (fn : FunI) (s : Judge.Sum) (first : Nat → Ref → Prop) (used : List (Loc × List Loan)) : Prop where
  touch : ∀ l ∈ s.touch, ∃ b, (l, b) ∈ used ∧ Stands c g ρ st first { loc := l, w := true } b
  seen : ∀ p ∈ used, ∀ a ∈ p.2, (Seen c a.loc ∧ Whole' f a.loc) ∧ ((∀ n, p.1 ≠ .glob n) → Ready c f a.loc)
  needs : ∀ n ∈ s.needs, Ready c f (.glob n)
  apart : ∀ p ∈ s.writes, ∃ b, Stands c g ρ st first { loc := p.1, way := p.2.1, w := true } b ∧
    ∀ q ∈ used, ∀ x ∈ b, ∀ y ∈ q.2, (q.1 ≠ p.1 → clash c s p.2.2 q.1 x y = false) ∧ (q.1 = p.1 → oneRef fn.types p.1 = false → below c p.2.2 x y = false)
  inner : ∀ p ∈ s.inner, ∃ b, Stands c g ρ st first { loc := p.1 } b ∧ ∀ a ∈ b, (∀ n, a.loc ≠ .glob n) ∧ a.loc ≠ .node ∧ a.loc ≠ .text

theorem tri_stands (own : Own c g ρ) (ht : TypCore c g ρ st) (hb : Tab c g ρ st) (hc : Cov g ρ st f) (late : Renewed c g ρ st f) {as_ : List (Nat × Judge.Got)} {via : List Loan}
    {ρ' : Env} {first : Nat → Ref → Prop} (hh : Handed g ρ st as_ via ρ' first) {fn : FunI} {a : Loan} :
    Tri c (fun w => w.f = f) (callAs as_ via true fn a) fun b w => w.f = f ∧ Stands c g ρ st first a b := by
  have no : callLost true fn a.loc = false := rfl
  unfold callAs Stands
  rw [no]
  simp only [Bool.false_eq_true, ite_false]
  cases e : a.loc with
  | out x d => exact tri_seenAs_led own ht hb hc late hh e
  | var x => unfold seenAs; rw [e]; exact tri_pure fun _ h => ⟨h, trivial⟩
  | _ => unfold seenAs; rw [e]; exact tri_pure fun _ h => ⟨h, rfl⟩

theorem tri_callUse {s : Judge.Sum} {fn : FunI} (own : Own c g ρ) (ht : TypCore c g ρ st) (hb : Tab c g ρ st) (hc : Cov g ρ st f) (late : Renewed c g ρ st f) {as_ : List (Nat × Judge.Got)} {via : List Loan}
    {ρ' : Env} {first : Nat → Ref → Prop} (hh : Handed g ρ st as_ via ρ' first) (plain : fn.caught = []) :
    Tri c (fun w => w.f = f) (callUse c s fn as_ true (callLost true fn) (callAs as_ via true fn) via) fun r w => Less f w.f ∧ Uses c g ρ st f fn s first r.1 := by
  have stands : ∀ a : Loan, Tri c (fun w => w.f = f) (callAs as_ via true fn a) fun b w => w.f = f ∧ Stands c g ρ st first a b := fun a => tri_stands own ht hb hc late hh
  unfold callUse
  -- What each place stands for.
  refine tri_bind (tri_mapM (Z := fun l (p : Loc × List Loan) => p.1 = l ∧ Stands c g ρ st first { loc := l, w := true } p.2) fun l _ =>
    tri_bind (stands _) fun b => tri_pure fun w h => ⟨h.1, rfl, h.2⟩) fun used => ?_
  let H1 : Prop := ∀ l ∈ s.touch.filter (!callLost true fn ·), ∃ b ∈ used, b.1 = l ∧ Stands c g ρ st first { loc := l, w := true } b.2
  let Z2 (p : Loc × List S × List Nat) : Prop := ∃ b, Stands c g ρ st first { loc := p.1, way := p.2.1, w := true } b ∧ ∀ q ∈ used, ∀ x ∈ b, ∀ y ∈ q.2, (q.1 ≠ p.1 → clash c s p.2.2 q.1 x y = false) ∧ (q.1 = p.1 → oneRef fn.types p.1 = false → below c p.2.2 x y = false)
  let H2 : Prop := ∀ p ∈ s.writes, Z2 p
  let H3 : Prop := ∀ n ∈ s.needs, Ready c f (.glob n)
  let Z4 (p : Loc × List Loan) : Prop := ∀ a ∈ p.2, (Seen c a.loc ∧ Whole' f a.loc) ∧ ((∀ n, p.1 ≠ .glob n) → Ready c f a.loc)
  let H4 : Prop := ∀ p ∈ used, Z4 p
  let Z5 (p : Loc × Nat) : Prop := ∃ b, Stands c g ρ st first { loc := p.1 } b ∧ ∀ a ∈ b, (∀ n, a.loc ≠ .glob n) ∧ a.loc ≠ .node ∧ a.loc ≠ .text
  -- Nothing of it is changed by another name.
  refine tri_bind (Q := fun _ w => w.f = f ∧ H1 ∧ H2) ((tri_each (I := fun w => w.f = f ∧ H1) (Z := Z2) fun p _ _ => tri_bind (Tri.frame (stands _)) fun a => ?_).post fun _ w h => ⟨h.1.1, h.1.2, h.2⟩) fun _ => ?_
  · let Y1 (q : Loc × List Loan) : Prop := q.1 = p.1 → oneRef fn.types p.1 = false → ∀ x ∈ a, ∀ y ∈ q.2, below c p.2.2 x y = false
    let Y2 (q : Loc × List Loan) : Prop := q.1 ≠ p.1 → ∀ x ∈ a, ∀ y ∈ q.2, clash c s p.2.2 q.1 x y = false
    refine tri_bind (tri_each (I := fun w => (w.f = f ∧ Stands c g ρ st first { loc := p.1, way := p.2.1, w := true } a) ∧ H1) (Z := Y1) fun q _ _ => ?_) fun _ => tri_bind
      ((tri_each (I := fun w => ((w.f = f ∧ Stands c g ρ st first { loc := p.1, way := p.2.1, w := true } a) ∧ H1) ∧ ∀ q ∈ used, Y1 q) (Z := Y2) fun q _ _ => ?_)) fun _ =>
      tri_pure fun w h => ⟨⟨h.1.1.1.1, h.1.1.2⟩, ⟨a, h.1.1.1.2, fun q hq x hx y hy => ⟨fun ne => h.2 q hq ne x hx y hy, fun e o => h.1.2 q hq e o x hx y hy⟩⟩, _, rfl⟩
    · dsimp only
      refine tri_ite (fun _ => ?_) fun h => tri_pure fun w hw => ⟨hw, fun e o x _ y _ => ?_, _, rfl⟩
      · refine tri_bind (tri_each (Z := fun x => ∀ y ∈ q.2, below c p.2.2 x y = false) fun x _ _ => ?_) fun _ => tri_pure fun w h => ⟨h.1, fun _ _ => h.2, _, rfl⟩
        refine tri_bind (tri_each (Z := fun y => below c p.2.2 x y = false) fun y _ _ => ?_) fun _ => tri_pure fun w h => ⟨h.1, h.2, _, rfl⟩
        refine by_look' (m := exact x.loc) (c.exact x.loc) (fun _ => rfl) ?_
        refine tri_ite (fun _ => tri_bind (Q := fun _ _ => False) tri_err fun _ => tri_pure fun _ h => h.elim) fun h => tri_pure fun w hw => ⟨hw, ?_, _, rfl⟩
        exact Bool.eq_false_iff.mpr h
      · have : p.2.2 = [] := by
          cases ht : p.2.2 with
          | nil => rfl
          | cons t l => exact absurd (by simp [e, o, ht]) h
        simp [below, this]
    · dsimp only
      refine tri_ite (fun _ => ?_) fun h => tri_pure fun w hw => ⟨hw, fun ne => absurd ?_ h, _, rfl⟩
      · refine tri_bind (tri_each (Z := fun x => ∀ y ∈ q.2, clash c s p.2.2 q.1 x y = false) fun x _ _ => ?_) fun _ => tri_pure fun w h => ⟨h.1, fun _ => h.2, _, rfl⟩
        refine tri_bind (tri_each (Z := fun y => clash c s p.2.2 q.1 x y = false) fun y _ _ => ?_) fun _ => tri_pure fun w h => ⟨h.1, h.2, _, rfl⟩
        refine by_look' (m := exact x.loc) (c.exact x.loc) (fun _ => rfl) ?_
        refine tri_ite (fun _ => tri_bind (Q := fun _ _ => False) tri_err fun _ => tri_pure fun _ h => h.elim) fun h => tri_pure fun w hw => ⟨hw, ?_, _, rfl⟩
        exact Bool.eq_false_iff.mpr h
      · simp [plain, ne]
  refine by_seq tri_lentNow fun busy => ?_
  simp only [ite_true]
  -- The global variables that it looks at before they get another value.
  refine tri_bind (Q := fun _ w => Less f w.f ∧ H1 ∧ H2 ∧ H3) ((tri_each (I := fun w => w.f = f ∧ H1 ∧ H2) (Z := fun n => Ready c f (.glob n)) fun n _ _ =>
    tri_bind (Tri.frame tri_looks_ready) fun _ => tri_pure fun w h => ⟨⟨h.1.1, h.2⟩, h.1.2, _, rfl⟩).post fun _ w h => ⟨h.1.1 ▸ less_refl, h.1.2.1, h.1.2.2, h.2⟩) fun _ => ?_
  -- Each place is there, and is looked at.
  refine tri_bind (Q := fun _ w => Less f w.f ∧ H1 ∧ H2 ∧ H3 ∧ H4) ((tri_each (I := fun w => Less f w.f ∧ H1 ∧ H2 ∧ H3) (Z := Z4) fun p _ _ => ?_).post fun _ w h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2, h.2⟩) fun _ => ?_
  · refine tri_bind (tri_each (Z := fun a => (Seen c a.loc ∧ Whole' f a.loc) ∧ ((∀ n, p.1 ≠ .glob n) → Ready c f a.loc)) fun a _ _ => ?_) fun _ => tri_pure fun w h => ⟨h.1, h.2, _, rfl⟩
    have tail : ∀ by_, Tri c (fun w => (Less f w.f ∧ H1 ∧ H2 ∧ H3) ∧ (Seen c a.loc ∧ Whole' f a.loc) ∧ ((∀ n, p.1 ≠ .glob n) → Ready c f a.loc)) (do act a .read by_ (some busy); pure (ForInStep.yield PUnit.unit))
        fun s w => (Less f w.f ∧ H1 ∧ H2 ∧ H3) ∧ ((Seen c a.loc ∧ Whole' f a.loc) ∧ ((∀ n, p.1 ≠ .glob n) → Ready c f a.loc)) ∧ ∃ b', s = .yield b' := fun by_ =>
      tri_bind (Tri.frame (Tri.frame (tri_act_read (F := fun f' => Less f f') fun _ _ h h' => Less.trans h' h))) fun _ => tri_pure fun w h => ⟨h.1, h.2, _, rfl⟩
    have rest : ∀ by_, Tri c (fun w => (Less f w.f ∧ H1 ∧ H2 ∧ H3) ∧ ((∀ n, p.1 ≠ .glob n) → Ready c f a.loc)) (do
        touch a.loc
        match a.loc with
          | .var y => do
            let v ← vf y
            match v.has with
              | .bad w => do
                err (toString w ++ toString " (" ++ toString y ++ toString ", in " ++ toString fn.name ++ toString ")")
                act a .read by_ (some busy)
                pure (ForInStep.yield PUnit.unit)
              | _ => do
                act a .read by_ (some busy)
                pure (ForInStep.yield PUnit.unit)
          | _ => do
            act a .read by_ (some busy)
            pure (ForInStep.yield PUnit.unit))
        fun s w => (Less f w.f ∧ H1 ∧ H2 ∧ H3) ∧ ((Seen c a.loc ∧ Whole' f a.loc) ∧ ((∀ n, p.1 ≠ .glob n) → Ready c f a.loc)) ∧ ∃ b', s = .yield b' := fun by_ => by
      refine tri_bind (Tri.frame (Tri.frame (tri_touch fun f' => Less f f'))) fun _ => Tri.pre (P := fun w => (Less f w.f ∧ H1 ∧ H2 ∧ H3) ∧ Seen c a.loc ∧ ((∀ n, p.1 ≠ .glob n) → Ready c f a.loc)) ?_ fun w h => ⟨⟨h.1.1.1, h.1.2⟩, h.1.1.2, h.2⟩
      split
      · rename_i y ey
        refine by_vf fun v => ?_
        split
        · exact tri_bind (Q := fun _ _ => False) tri_err fun _ => Tri.no (tail by_)
        · rename_i nb
          refine (tail by_).pre fun w h => ⟨h.2.1, ⟨h.2.2.1, fun z ez why e => ?_⟩, h.2.2.2⟩
          rw [ey] at ez; cases ez
          rcases (h.2.1.1.vs y).2.2 with k | ⟨k, k'⟩
          · exact nb why (by rw [h.1, k, e])
          · exact nb k (by rw [h.1, k'])
      · rename_i no
        exact (tail by_).pre fun w h => ⟨h.1, ⟨h.2.1, fun y e => (no y e).elim⟩, h.2.2⟩
    refine tri_ite (fun _ => ?_) fun h => ?_
    · refine tri_bind (Q := fun _ w => (Less f w.f ∧ H1 ∧ H2 ∧ H3) ∧ ((∀ n, p.1 ≠ .glob n) → Ready c f a.loc)) ?_ fun _ => rest _
      refine Tri.post (Tri.frame (tri_fix (F := fun f' => Less f f') (Q := fun _ w => Less f w.f ∧ Ready c f a.loc) ((tri_looks (f := f)).post fun _ _ _ => trivial) fun f' hf => tri_looks_ready.post fun _ w h => ⟨h.1 ▸ hf, Less.ready hf h.2⟩))
        fun _ w h => ⟨⟨h.1.1, h.2⟩, fun _ => h.1.2⟩
    · refine Tri.pre (rest _) fun w hw => ⟨hw, fun ng => absurd ?_ h⟩
      split
      · rename_i n e; exact absurd e (ng n)
      · rfl
  -- A reference into an enum or a list: only a variable has one.
  refine tri_bind (Q := fun _ w => Less f w.f ∧ H1 ∧ H2 ∧ H3 ∧ H4 ∧ ∀ q ∈ s.inner, Z5 q) ((tri_each (I := fun w => Less f w.f ∧ H1 ∧ H2 ∧ H3 ∧ H4) (Z := Z5) fun p _ _ => ?_).post
    fun _ w h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2, h.2⟩) fun _ => tri_pure fun w h => ⟨h.1, ?_, h.2.2.2.2.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.2⟩
  · refine tri_bind (Q := fun b w => (Less f w.f ∧ H1 ∧ H2 ∧ H3 ∧ H4) ∧ Stands c g ρ st first { loc := p.1 } b) ?_ fun b => ?_
    · refine (Tri.frame (tri_fix (F := fun f' => Less f f') (Q := fun b w => Less f w.f ∧ Stands c g ρ st first { loc := p.1 } b) ((stands _).post fun _ _ _ => trivial) fun f' hf =>
        (tri_stands own ht hb (Less.cov hf hc) (Less.renewed hf late) hh).post fun _ w h => ⟨h.1 ▸ hf, h.2⟩)).post fun _ w h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩
    · refine tri_bind (tri_each (Z := fun a => (∀ n, a.loc ≠ .glob n) ∧ a.loc ≠ .node ∧ a.loc ≠ .text) fun a _ _ => ?_) fun _ => tri_pure fun w h => ⟨h.1.1, ⟨b, h.1.2, h.2⟩, _, rfl⟩
      refine tri_ite (fun _ => tri_bind (Q := fun _ _ => False) tri_err fun _ => tri_pure fun _ h => h.elim) fun h => tri_pure fun w hw => ⟨hw, ?_, _, rfl⟩
      cases e : a.loc <;> simp_all
  · intro l hl
    obtain ⟨b, h1, h2, h3⟩ := h.2.1 l (List.mem_filter.mpr ⟨hl, rfl⟩)
    exact ⟨b.2, by rw [← h2]; exact h1, h3⟩
#print axioms tri_callUse
end Ku.G
