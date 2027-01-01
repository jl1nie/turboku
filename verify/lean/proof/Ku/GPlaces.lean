import Ku.GInLoc
/-! # G 4: the places of one who is called, in the words of the caller

A function speaks of what lies outside of it as `out x d`: where its variable `x` leads by `d` references. `seenAs` says which places of
the caller that is. Here: what the machine hands over is told by that, whatever it is. This takes the place of CallLink.lean, which was made
for an older form of `Call.outs`: a place is an object with the way into it now. -/
namespace Ku.G
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-! ## From one reference to the next -/
/-- `r` lies where `k` leads. Of a slice: in all of what it is a slice of. -/
def Next (st : St) (k r : Ref) : Prop := ∃ b u, st.objs[k.o]? = some b ∧ b.live = true ∧ b.val.get k.way = .ok u ∧ r ∈ refs u
/-- By so many more. -/
def By (st : St) (P : Ref → Prop) : Nat → Ref → Prop
  | 0 => P
  | n + 1 => fun r => ∃ k, By st P n k ∧ Next st k r
/-- By any number of them. -/
inductive Any (st : St) (P : Ref → Prop) : Ref → Prop
  | here : P r → Any st P r
  | on : Any st P k → Next st k r → Any st P r
theorem by_flip : By st (fun r => ∃ k, P k ∧ Next st k r) n r ↔ By st P (n + 1) r := by
  induction n generalizing r with
  | zero => exact Iff.rfl
  | succ n ih =>
    constructor
    · rintro ⟨k, h, h1⟩; exact ⟨k, ih.mp h, h1⟩
    · rintro ⟨k, h, h1⟩; exact ⟨k, ih.mpr h, h1⟩
theorem Any.mono (h : ∀ r, P r → Any st Q r) (hr : Any st P r) : Any st Q r := by
  induction hr with
  | here hp => exact h _ hp
  | on _ h1 ih => exact .on ih h1

/-- These references are told by these loans, and there is something where they lead if the caller asks for that place. -/
def Told (g : Call) (ρ : Env) (st : St) (P : Ref → Prop) (l : List Loan) : Prop :=
  ∀ r, P r → ∃ a ∈ l, Tells g ρ a r ∧ (g.hot a.loc ∨ Firm g r → There st r)
/-- (H) If an arena began again in the caller, then a node is found behind one of its parameters only in a place that got another value since:
`looks` asks for that by the type (`Clean`). Before, there is nothing to ask. -/
def Renewed (c : Cx) (g : Call) (ρ : Env) (st : St) (f : Fact) : Prop := f.old = true → ∀ x d k r, From g ρ (.out x d) k → Next st k r → OfNode st r →
  Seen c (.out x d) → Clean c f (.out x d) → PastRecorded c f (.out x d) → .out x d ∈ f.renew
theorem Told.mono (h : Told g ρ st P l) (hs : ∀ a ∈ l, a ∈ k) : Told g ρ st P k := fun r hr => have ⟨a, ha, hi⟩ := h r hr; ⟨a, hs a ha, hi⟩
theorem Told.less (h : Told g ρ st P l) (hs : ∀ r, Q r → P r) : Told g ρ st Q l := fun r hr => h r (hs r hr)

theorem tells_same {a b : Loan} (h : Tells g ρ a r) (h1 : b.loc = a.loc) (h2 : b.way = a.way) : Tells g ρ b r := by
  unfold Tells Way at *; rw [h1, h2]; exact h

/-- Two things that are so of one run. -/
theorem both {m : J α} (h : Tri c P m Q) (h' : Tri c P m Q') : Tri c P m fun a w => Q a w ∧ Q' a w :=
  ⟨h.mono, fun w hw he => ⟨h.spec w hw he, h'.spec w hw he⟩⟩
theorem every {ι : Type} [Inhabited ι] {m : J α} {Q : ι → α → W → Prop} (h : ∀ i, Tri c P m (Q i)) : Tri c P m fun a w => ∀ i, Q i a w :=
  ⟨(h default).mono, fun w hp he i => (h i).spec w hp he⟩
instance : Inhabited Ref := ⟨⟨0, [], false, none, 0, false⟩⟩

variable {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact} {P Q : Ref → Prop} {l k : List Loan}
/-- **One reference on**, from one that is told. -/
theorem tri_inLoc_next (ht : TypCore c g ρ st) (hb : Tab c g ρ st) (hc : Cov g ρ st f) (late : Renewed c g ρ st f) {a : Loan} {k q : Ref}
    (h : Tells g ρ a k) (good : g.hot a.loc ∨ Firm g k → There st k) (hn : Next st k q) :
    Tri c (fun w => w.f = f) (inLoc a.loc) fun r w => w.f = f ∧ ∃ m ∈ r.1, Tells g ρ m q ∧ (g.hot m.loc ∨ Firm g q → There st q) := by
  obtain ⟨b, u, ho, hl, hu, hq⟩ := hn
  obtain ⟨k0, _, r0, h1, h2, h3, _⟩ := id h.1
  -- Who looks there asks for it.
  have seen := both (tri_inLoc_clean (c := c) (f := f) (l := a.loc)) (tri_inLoc_recorded (c := c) (f := f) (l := a.loc))
  by_cases hT : There st k
  · have hN : b.arena.isSome = true → ∀ k' ∈ refs b.val, There st k' := fun ha k' hk' k2 hk2 => by
      refine hT k2 ?_
      have : ∀ {r1 r2}, Reach st r1 r2 → r1 ∈ refs b.val → Reach st k r2 := by
        intro r1 r2 h1 h2
        induction h1 with
        | here => exact .on .here ho ha h2
        | on _ h4 h5 h6 ih => exact .on ih h4 h5 h6
      exact this hk2 hk'
    refine (both (tri_inLoc_from ht hb hc ⟨k0, r0, h1, h2, h3⟩ ho hl hu hN) seen).post fun r w hw => ⟨hw.1.1, ?_⟩
    obtain ⟨m, hm, t1, t2⟩ := hw.1.2 q hq
    refine ⟨m, hm, t1, t2 fun x d e hold hnode => ?_⟩
    have hu' := hu
    rw [h3, get_app] at hu'
    obtain ⟨v0, g1, g2⟩ := Got.bind_ok hu'
    rw [e] at h1 hw ⊢
    exact late hold x d k0 q h1 ⟨b, v0, by rw [h2]; exact ho, hl, g1, refs_of g2 q hq⟩ hnode hw.2.1.2.2 hw.2.1.2.1 hw.2.2.2
  · exact seen.post fun r w hw => absurd (good (.inl (ht.hot _ hw.1.2.2))) hT
/-- **One reference on**: what the judge says leads on tells all that the machine finds. -/
theorem tri_ahead (ht : TypCore c g ρ st) (hb : Tab c g ρ st) (hc : Cov g ρ st f) (late : Renewed c g ρ st f) (h : Told g ρ st P l) :
    Tri c (fun w => w.f = f) (ahead l) fun r w => w.f = f ∧ Told g ρ st (fun r => ∃ k, P k ∧ Next st k r) r := by
  unfold ahead
  refine tri_bind (tri_mapM (Z := fun a r => ∀ k, Tells g ρ a k → (g.hot a.loc ∨ Firm g k → There st k) → ∀ q, Next st k q →
    ∃ m ∈ r, Tells g ρ m q ∧ (g.hot m.loc ∨ Firm g q → There st q)) fun a _ => ?_) fun r => tri_pure fun w hw => ⟨hw.1, ?_⟩
  · by_cases e : a.loc = .text
    · -- There are no references in a text.
      rw [e]
      refine tri_pure fun w hw => ⟨hw, fun k hk _ q hn => ?_⟩
      exfalso
      obtain ⟨b, u, ho, hl, hu, hq⟩ := hn
      obtain ⟨k0, _, r0, h1, h2, _⟩ := hk.1
      rw [e] at h1
      have hT : (g.T k.o).text = true := by rw [← h2]; exact h1.1
      have hq := refs_of hu q hq
      rcases ht.typed.fits k.o b ho with e | e
      · rw [e] at hq; simp [refs] at hq
      · obtain ⟨_, h9⟩ := ht.typed.text k.o b ho hT; rw [h9] at e; rw [text_refs e] at hq; simp at hq
    · rw [show (a.loc == Loc.text) = false by simpa using e]
      refine tri_bind (Q := fun r w => w.f = f ∧ ∀ k, Tells g ρ a k → (g.hot a.loc ∨ Firm g k → There st k) → ∀ q, Next st k q →
        ∃ m ∈ r.1, Tells g ρ m q ∧ (g.hot m.loc ∨ Firm g q → There st q)) ?_ fun r => tri_pure fun w hw => ⟨hw.1, fun k h1 h2 q h3 => ?_⟩
      · refine ((every fun k : Ref => every fun q : Ref => ?_ : Tri c _ _ fun r w => ∀ k q : Ref, w.f = f ∧ (Tells g ρ a k → (g.hot a.loc ∨ Firm g k → There st k) → Next st k q →
            ∃ m ∈ r.1, Tells g ρ m q ∧ (g.hot m.loc ∨ Firm g q → There st q)))).post fun r w hw => ⟨(hw default default).1, fun k h1 h2 q h3 => (hw k q).2 h1 h2 h3⟩
        by_cases hh : Tells g ρ a k ∧ (g.hot a.loc ∨ Firm g k → There st k) ∧ Next st k q
        · exact (tri_inLoc_next ht hb hc late hh.1 hh.2.1 hh.2.2).post fun r w hw => ⟨hw.1, fun _ _ _ => hw.2⟩
        · exact (tri_inLoc_clean (c := c) (f := f) (l := a.loc)).post fun r w hw => ⟨hw.1, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hh⟩
      · obtain ⟨m, hm, t1, t2⟩ := hw.2 k h1 h2 q h3
        split
        · exact ⟨_, List.mem_map_of_mem hm, t1, t2⟩
        · exact ⟨m, hm, t1, t2⟩
  · rintro r ⟨k, hk, hn⟩
    obtain ⟨a, ha, h1, h2⟩ := h k hk
    obtain ⟨m, hm, hz⟩ := hw.2 a ha
    obtain ⟨n, hn, h3⟩ := hz k h1 h2 r hn
    exact ⟨n, mem_uns.mpr (.inr ⟨m, hm, hn⟩), h3⟩
theorem tri_aheadBy (ht : TypCore c g ρ st) (hb : Tab c g ρ st) (hc : Cov g ρ st f) (late : Renewed c g ρ st f) : ∀ {n l} {P : Ref → Prop}, Told g ρ st P l →
    Tri c (fun w => w.f = f) (aheadBy n l) fun r w => w.f = f ∧ Told g ρ st (By st P n) r
  | 0, _, _, h => tri_pure fun _ hw => ⟨hw, h⟩
  | n + 1, l, P, h => by
    unfold aheadBy
    refine ⟨fun w he => (tri_ahead ht hb hc late h).mono w ((tri_aheadBy ht hb hc late (n := n) (l := ((ahead l c) w).1) (P := fun _ => False) (fun _ h => h.elim)).mono _ he), fun w hw he => ?_⟩
    have h0 := (tri_aheadBy ht hb hc late (n := n) (l := ((ahead l c) w).1) (P := fun _ => False) (fun _ h => h.elim)).mono _ he
    have h1 := (tri_ahead ht hb hc late h).spec w hw h0
    have h2 := (tri_aheadBy ht hb hc late (n := n) h1.2).spec _ h1.1 he
    exact ⟨h2.1, fun o ho => h2.2 o (by_flip.mpr ho)⟩
/-- **By any number of references**: it stops only where nothing new comes. -/
theorem tri_aheadAll (ht : TypCore c g ρ st) (hb : Tab c g ρ st) (hc : Cov g ρ st f) (late : Renewed c g ρ st f) : ∀ {n l}, Told g ρ st P l →
    Tri c (fun w => w.f = f) (aheadAll n l) fun r w => w.f = f ∧ Told g ρ st (Any st P) r
  | 0, _, _ => tri_bind (Q := fun _ _ => False) tri_err fun _ => tri_pure fun _ h => h.elim
  | n + 1, l, h => by
    unfold aheadAll
    -- What `l` tells: that is all we need of it.
    have hl : Told g ρ st (fun r => ∃ a ∈ l, Tells g ρ a r ∧ (g.hot a.loc ∨ Firm g r → There st r)) l := fun _ h => h
    have rec_ := fun (r : List Loan) => tri_aheadAll ht hb hc late (n := n) (l := un l r) (h.mono fun a ha => mem_un.mpr (.inl ha))
    refine tri_bind (tri_ahead ht hb hc late hl) fun r => tri_ite (fun e => tri_pure fun w hw => ⟨hw.1, fun q hq => ?_⟩) fun _ => (rec_ r).pre fun _ h => h.1
    have hs := sub_mem e
    induction hq with
    | here hp => exact h _ hp
    | on _ h1 ih =>
      obtain ⟨a, ha, hi⟩ := hw.2 _ ⟨_, ih, h1⟩
      exact ⟨a, hs a (mem_un.mpr (.inr ha)), hi⟩
theorem tri_aheadFrom (ht : TypCore c g ρ st) (hb : Tab c g ρ st) (hc : Cov g ρ st f) (late : Renewed c g ρ st f) (h : Told g ρ st P l) :
    Tri c (fun w => w.f = f) (aheadFrom n d l) fun r w => w.f = f ∧ Told g ρ st (fun o => if d ≥ 3 then Any st (By st P n) o else By st P n o) r := by
  unfold aheadFrom
  have h0 : ∀ m r, Told g ρ st (By st P n) r → Tri c (fun w => w.f = f) (aheadAll m r) fun r w => w.f = f ∧ Told g ρ st (Any st (By st P n)) r := fun m r hr => tri_aheadAll ht hb hc late hr
  have pl : Tri c (fun w : W => w.f = f) places fun _ w => w.f = f := ⟨fun _ h => h, fun _ h _ => h⟩
  refine tri_bind (tri_aheadBy ht hb hc late h) fun r => tri_pull' ?_ fun hr => ?_
  · refine tri_ite (fun _ => ?_) fun _ => tri_pure fun _ h => h
    exact tri_bind (Q := fun _ _ => False) ⟨fun _ h => h, fun _ h _ => h⟩ fun n => (tri_aheadAll (P := fun _ => False) ht hb hc late fun _ h => h.elim).no
  · refine tri_ite (fun e => ?_) fun e => tri_pure fun w hw => ⟨hw, by simpa only [ite_eq_right e] using hr⟩
    refine tri_bind pl fun m => ?_
    simpa only [ite_eq_left e] using h0 m r hr

/-! ## The one who is called -/
/-- **What `out x d` of a function is when it begins**; `first x`: what the value leads to that `x` gets, or, for a variable outside of a
closure, that lies there. From 3 on it is all that comes behind. -/
def outsAt (st : St) (first : Nat → Ref → Prop) (x : Nat) : Nat → Ref → Prop
  | 1 => first x
  | 2 => By st (first x) 1
  | 3 => Any st (By st (first x) 2)
  | _ => fun _ => False
/-- A variable as a place. -/
def slot (o : Nat) : Ref := ⟨o, [], false, none, 0, false⟩
/-- **What the machine hands over**: when the function begins, memory is `st`, and its variables are `ρ'`. A parameter leads to what the
value leads to that it gets; a variable outside of a closure is one of the objects that the closure has. -/
structure Handed (g : Call) (ρ : Env) (st : St) (as_ : List (Nat × Judge.Got)) (via : List Loan) (ρ' : Env) (first : Nat → Ref → Prop) : Prop where
  told : ∀ x a, as_.lookup x = some a → Told g ρ st (first x) a.v.loans
  outer : ∀ x o, as_.lookup x = none → ρ'.lookup x = some o → Told g ρ st (· = slot o) (outerOf via x)
  first : ∀ x r, as_.lookup x = none → first x r → ∃ o, ρ'.lookup x = some o ∧ Next st (slot o) r
theorem join_nil : ∀ l, S.join l [] = l
  | [] => rfl
  | a :: l => by
    unfold S.join
    split
    · simp_all
    · rename_i e _; cases e; rw [join_nil]
    · simp_all
/-- The places of one who is called: `as_` tells where `out x d` is. -/
theorem tri_seenAs_out (ht : TypCore c g ρ st) (hb : Tab c g ρ st) (hc : Cov g ρ st f) (late : Renewed c g ρ st f) {as_ : List (Nat × Judge.Got)} {via : List Loan}
    {ρ' : Env} {first : Nat → Ref → Prop} (hh : Handed g ρ st as_ via ρ' first) (e : a.loc = .out x d) (ha : a.way = []) :
    Tri c (fun w => w.f = f) (seenAs as_ via a) fun r w => w.f = f ∧ Told g ρ st (outsAt st first x d) r := by
  -- From where on, and how many references.
  have key : ∃ P : Ref → Prop, Told g ρ st P (whence as_ via x d).1 ∧
      ∀ r, outsAt st first x d r → if d ≥ 3 then Any st (By st P (whence as_ via x d).2) r else By st P (whence as_ via x d).2 r := by
    unfold whence
    cases hx : as_.lookup x with
    | some v =>
      refine ⟨first x, hh.told x v hx, fun r hr => ?_⟩
      match d with
      | 0 => exact hr.elim
      | 1 => exact hr
      | 2 => exact hr
      | 3 => exact hr
      | _ + 4 => exact hr.elim
    | none =>
      refine ⟨fun m => ∃ o, ρ'.lookup x = some o ∧ m = slot o, fun m ⟨o, h1, h2⟩ => hh.outer x o hx h1 m h2, fun r hr => ?_⟩
      have one : ∀ r, first x r → ∃ k, (∃ o, ρ'.lookup x = some o ∧ k = slot o) ∧ Next st k r := fun r h =>
        have ⟨o, h1, h2⟩ := hh.first x r hx h; ⟨_, ⟨o, h1, rfl⟩, h2⟩
      have up : ∀ n r, By st (first x) n r → By st (fun m => ∃ o, ρ'.lookup x = some o ∧ m = slot o) (n + 1) r := by
        intro n
        induction n with
        | zero => exact one
        | succ n ih => exact fun r ⟨k, h1, h2⟩ => ⟨k, ih k h1, h2⟩
      match d with
      | 0 => exact hr.elim
      | 1 => exact up 0 r hr
      | 2 => exact up 1 r hr
      | 3 => exact Any.mono (fun r h => .here (up 2 r h)) hr
      | _ + 4 => exact hr.elim
  obtain ⟨P, h1, h2⟩ := key
  unfold seenAs
  rw [e]
  refine tri_bind (tri_aheadFrom ht hb hc late h1) fun r => tri_pure fun w hw => ⟨hw.1, fun q hq => ?_⟩
  obtain ⟨m, hm, t1, t2⟩ := hw.2 q (h2 q hq)
  refine ⟨_, List.mem_map_of_mem hm, tells_same t1 rfl ?_, t2⟩
  simp only [Loan.then_, ha]
  exact join_nil _
#print axioms tri_seenAs_out
end Ku.G
