import Ku.GPlaces
/-! # G 5: where a parameter may lead by somebody else's hands

Behind a parameter there may be a global variable or a node, and there somebody else may put another reference: the tables say where those lead
(`Rely.shown`, `Tab.far`). `firmAt` is the least that is closed under that, as it is when a function begins. **The judge has looked at all of it**:
when it turns the places of the callee into those of the caller, it goes the same way by the same tables (`tri_seenAs_led`). So where the callee
has a reference into an enum or a list, there is none of these places (GCallUse.lean, `firm_noin`). -/
namespace Ku.G
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- What the tables say of an object. -/
def Tbl (c : Cx) (g : Call) (o : Nat) (l : Loan) : Prop := (o < g.globs ∧ InT c (.glob o) l) ∨ ((g.T o).node = true ∧ InT c .node l)
/-- One reference on. -/
def Further (c : Cx) (g : Call) (P : Ref → Prop) (F : Loan → Prop) (l : Loan) : Prop := (∃ r, P r ∧ Tbl c g r.o l) ∨ ∃ k, F k ∧ InT c k.loc l
/-- By `n` references from `P` and `F` on. -/
def Led (c : Cx) (g : Call) (st : St) (P : Ref → Prop) (F : Loan → Prop) : Nat → Loan → Prop
  | 0 => F
  | n + 1 => Further c g (By st P n) (Led c g st P F n)
/-- By any number of them. -/
inductive LedAny (c : Cx) (g : Call) (st : St) (P : Ref → Prop) (F : Loan → Prop) : Loan → Prop
  | here : F l → LedAny c g st P F l
  | tab : Any st P r → Tbl c g r.o l → LedAny c g st P F l
  | on : LedAny c g st P F k → InT c k.loc l → LedAny c g st P F l
def None' : Loan → Prop := fun _ => False
/-- **`Call.near` of a function when it begins**; `first x`: as in `outsAt`. -/
def nearAt (c : Cx) (g : Call) (st : St) (first : Nat → Ref → Prop) (x : Nat) : Nat → Loan → Prop
  | 2 => Led c g st (first x) None' 1
  | 3 => LedAny c g st (By st (first x) 2) (Led c g st (first x) None' 2)
  | _ => None'
theorem led_flip : Led c g st (fun r => ∃ k, P k ∧ Next st k r) (Further c g P F) n l ↔ Led c g st P F (n + 1) l := by
  induction n generalizing l with
  | zero => exact Iff.rfl
  | succ n ih =>
    constructor
    · exact fun h => h.imp (fun ⟨r, h, h1⟩ => ⟨r, by_flip.mp h, h1⟩) fun ⟨k, h, h1⟩ => ⟨k, ih.mp h, h1⟩
    · exact fun h => h.imp (fun ⟨r, h, h1⟩ => ⟨r, by_flip.mpr h, h1⟩) fun ⟨k, h, h1⟩ => ⟨k, ih.mpr h, h1⟩

/-- The places of it. -/
def firmAt (c : Cx) (g : Call) (st : St) (first : Nat → Ref → Prop) (x d : Nat) (l : Loc) : Prop := ∃ a, nearAt c g st first x d a ∧ a.loc = l
/-- The same place and way. -/
def Alike (a b : Loan) : Prop := a.loc = b.loc ∧ a.way = b.way
/-- This loan, or one behind a parameter of the caller from where it may be reached. -/
def Hits (g : Call) (b : List Loan) (l : Loan) : Prop := ∃ a ∈ b, Alike a l ∨ ∃ y e, a.loc = .out y e ∧ a.way = [] ∧ g.near y e l
theorem Hits.mono (h : Hits g b l) (hs : ∀ a ∈ b, a ∈ r) : Hits g r l := have ⟨a, ha, hi⟩ := h; ⟨a, hs a ha, hi⟩
/-- What was promised to the caller itself, for what it looks at (`Rely`). -/
structure Own (c : Cx) (g : Call) (ρ : Env) : Prop where
  shown : ∀ y d k, g.outs y d k → ∀ l, Tbl c g k.o l → g.near y (min (d + 1) 3) l
  locals : ∀ x o, ρ.lookup x = some o → g.globs ≤ o ∧ (g.T o).node = false
  kinds : ∀ o, o < g.globs → (g.T o).node = false ∧ (g.T o).text = false
  text : ∀ o, (g.T o).text = true → (g.T o).node = false
  deep : ∀ x d l, g.firm x d l → 2 ≤ d
/-- What `inLoc` answers for one place. -/
def Onto (c : Cx) (l : Loc) (r : List Loan) : Prop := (∀ l', InT c l l' → ∃ m ∈ r, Alike m l') ∧ ∀ y e, l = .out y e → ∃ m ∈ r, m.loc = .out y (min (e + 1) 3) ∧ m.way = []
theorem Onto.mono (h : Onto c l b) (hs : ∀ a ∈ b, ∃ a' ∈ r, Alike a' a) : Onto c l r := by
  refine ⟨fun l' h' => ?_, fun y e h' => ?_⟩
  · obtain ⟨m, hm, e⟩ := h.1 l' h'; obtain ⟨m', h1, h2⟩ := hs m hm; exact ⟨m', h1, h2.1.trans e.1, h2.2.trans e.2⟩
  · obtain ⟨m, hm, e⟩ := h.2 y e h'; obtain ⟨m', h1, h2⟩ := hs m hm; exact ⟨m', h1, h2.1.trans e.1, h2.2.trans e.2⟩

variable {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact} {P : Ref → Prop} {F : Loan → Prop} {l b : List Loan}
theorem hits_on (hb : Tab c g ρ st) (h : Hits g b k) (ho : InT c k.loc l') (hr : ∀ a ∈ b, Onto c a.loc r) : Hits g r l' := by
  obtain ⟨a, ha, e | ⟨y, e, h1, _, h2⟩⟩ := h
  · obtain ⟨m, hm, e'⟩ := (hr a ha).1 l' (e.1 ▸ ho); exact ⟨m, hm, .inl e'⟩
  · obtain ⟨m, hm, e1, e2⟩ := (hr a ha).2 y e h1; exact ⟨m, hm, .inr ⟨y, _, e1, e2, hb.far _ _ _ _ ⟨_, h2, rfl⟩ ho⟩⟩
theorem hits_tbl (own : Own c g ρ) (hb : Tab c g ρ st) (ha : a ∈ b) (h : Tells g ρ a q) (ho : Tbl c g q.o l') (hr : ∀ a ∈ b, Onto c a.loc r) : Hits g r l' := by
  obtain ⟨k0, _, _, h1, h2, _⟩ := h.1
  rw [← h2] at ho
  have spot : ∀ n, Spot g n k0 → InT c n l' := by
    intro n hn
    rcases here_cases hn with ⟨rfl, h3⟩ | ⟨rfl, h3⟩ | ⟨rfl, h3⟩ <;> rcases ho with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · exact h5
    · rw [(own.kinds _ h3).1] at h4; cases h4
    · rw [(own.kinds _ h4).2] at h3; cases h3
    · rw [own.text _ h3] at h4; cases h4
    · rw [(own.kinds _ h4).1] at h3; cases h3
    · exact h5
  cases e : a.loc <;> rw [e] at h1
  · rcases ho with ⟨h4, _⟩ | ⟨h4, _⟩
    · have := (own.locals _ _ h1.1).1; omega
    · rw [(own.locals _ _ h1.1).2] at h4; cases h4
  · obtain ⟨m, hm, e'⟩ := (hr a ha).1 l' (e ▸ spot (.glob _) ⟨h1.1, h1.2.1⟩); exact ⟨m, hm, .inl e'⟩
  · rename_i y d
    rcases h1 with h1 | ⟨n, h1, _, h3, _⟩
    · obtain ⟨m, hm, e1, e2⟩ := (hr a ha).2 y d e; exact ⟨m, hm, .inr ⟨y, _, e1, e2, own.shown _ _ _ h1 _ ho⟩⟩
    · obtain ⟨m, hm, e1, e2⟩ := (hr a ha).2 y d e; exact ⟨m, hm, .inr ⟨y, _, e1, e2, hb.far _ _ _ _ h1.firm (spot n h3)⟩⟩
  · obtain ⟨m, hm, e'⟩ := (hr a ha).1 l' (e ▸ spot .node h1.1); exact ⟨m, hm, .inl e'⟩
  · obtain ⟨m, hm, e'⟩ := (hr a ha).1 l' (e ▸ spot .text h1.1); exact ⟨m, hm, .inl e'⟩
  · exact h1.elim

theorem tri_inLoc_onto {l : Loc} : Tri c (fun w => w.f = f) (inLoc l) fun r w => w.f = f ∧ Onto c l r.1 := by
  unfold inLoc
  refine tri_bind (tri_touch (· = f)) fun _ => tri_bind tri_looks' fun _ => ?_
  cases l with
  | var x => exact by_seq (tri_usable.post fun _ _ h => h.1) fun _ => by_vf fun _ => tri_pure fun _ hw => ⟨hw.2.1, fun _ h => h.elim, fun _ _ h => by cases h⟩
  | glob n => exact by_read (tri_pure fun _ h => ⟨h.1, fun _ ha => ⟨_, List.mem_map_of_mem ha, rfl, rfl⟩, fun _ _ h => by cases h⟩)
  | out x d =>
    refine by_get fun k0 => by_seq ((tri_forM (Z := fun _ => True) fun a _ => ?_).post fun _ _ h => h.1) fun _ =>
      by_behind (tri_pure fun _ hw => ⟨hw.2.1, fun _ h => h.elim, fun y e h => by cases h; exact ⟨_, loans_un.mpr (.inl (List.mem_singleton.mpr rfl)), rfl, rfl⟩⟩)
    split
    · exact tri_err
    · exact tri_pure fun _ h => ⟨h, trivial⟩
  | node => exact by_read (tri_pure fun _ h => ⟨h.1, fun _ ha => ⟨_, List.mem_map_of_mem ha, rfl, rfl⟩, fun _ _ h => by cases h⟩)
  | text => exact tri_pure fun _ h => ⟨h.1, fun _ h => h.elim, fun _ _ h => by cases h⟩
  | raw => exact tri_pure fun _ h => ⟨h.1, fun _ h => h.elim, fun _ _ h => by cases h⟩
theorem tri_ahead_onto : Tri c (fun w => w.f = f) (ahead l) fun r w => w.f = f ∧ ∀ a ∈ l, Onto c a.loc r := by
  unfold ahead
  refine tri_bind (tri_mapM (Z := fun a r => Onto c a.loc r) fun a _ => ?_) fun r => tri_pure fun w hw => ⟨hw.1, fun a ha => ?_⟩
  · by_cases e : a.loc = .text
    · rw [e]; exact tri_pure fun w hw => ⟨hw, fun _ h => h.elim, fun _ _ h => by cases h⟩
    · rw [show (a.loc == Loc.text) = false by simpa using e]
      refine tri_bind (Q := fun r w => w.f = f ∧ Onto c a.loc r.1) tri_inLoc_onto fun r => tri_pure fun w hw => ⟨hw.1, ?_⟩
      split
      · exact hw.2.mono fun m hm => ⟨_, List.mem_map_of_mem hm, rfl, rfl⟩
      · exact hw.2
  · obtain ⟨m, hm, h⟩ := hw.2 a ha
    exact h.mono fun n hn => ⟨n, mem_uns.mpr (.inr ⟨m, hm, hn⟩), rfl, rfl⟩
theorem further_hits (own : Own c g ρ) (hb : Tab c g ρ st) (h : Told g ρ st P b) (hF : ∀ l, F l → Hits g b l) (hr : ∀ a ∈ b, Onto c a.loc r) : ∀ l, Further c g P F l → Hits g r l := by
  rintro l (⟨q, h1, h2⟩ | ⟨k, h1, h2⟩)
  · obtain ⟨a, ha, h3, _⟩ := h q h1; exact hits_tbl own hb ha h3 h2 hr
  · exact hits_on hb (hF k h1) h2 hr
theorem tri_aheadBy_led (own : Own c g ρ) (ht : TypCore c g ρ st) (hb : Tab c g ρ st) (hc : Cov g ρ st f) (late : Renewed c g ρ st f) : ∀ {n l} {P : Ref → Prop} {F : Loan → Prop},
    Told g ρ st P l → (∀ k, F k → Hits g l k) → Tri c (fun w => w.f = f) (aheadBy n l) fun r w => w.f = f ∧ Told g ρ st (By st P n) r ∧ ∀ k, Led c g st P F n k → Hits g r k
  | 0, _, _, _, h, hF => tri_pure fun _ hw => ⟨hw, h, hF⟩
  | n + 1, l, P, F, h, hF => by
    unfold aheadBy
    have one := both (tri_ahead ht hb hc late h) (tri_ahead_onto (c := c) (f := f) (l := l))
    have no := fun l => tri_aheadBy_led own ht hb hc late (n := n) (l := l) (P := fun _ => False) (F := fun _ => False) (fun _ h => h.elim) fun _ h => h.elim
    refine ⟨fun w he => one.mono w ((no ((ahead l c) w).1).mono _ he), fun w hw he => ?_⟩
    have h0 := (no ((ahead l c) w).1).mono _ he
    have h1 := one.spec w hw h0
    have h2 := (tri_aheadBy_led own ht hb hc late (n := n) h1.1.2 (further_hits own hb h hF h1.2.2)).spec _ h1.1.1 he
    exact ⟨h2.1, fun o ho => h2.2.1 o (by_flip.mpr ho), fun k hk => h2.2.2 k (led_flip.mpr hk)⟩
theorem tri_aheadAll_onto : ∀ {n l}, Tri c (fun w => w.f = f) (aheadAll n l) fun r w => w.f = f ∧ (∀ a ∈ r, Onto c a.loc r) ∧ ∀ a ∈ l, a ∈ r
  | 0, _ => tri_bind (Q := fun _ _ => False) tri_err fun _ => tri_pure fun _ h => h.elim
  | n + 1, l => by
    unfold aheadAll
    refine tri_bind tri_ahead_onto fun r => tri_ite (fun e => tri_pure fun w hw => ⟨hw.1, fun a ha => (hw.2 a ha).mono fun m hm => ⟨m, sub_mem e m (mem_un.mpr (.inr hm)), rfl, rfl⟩, fun _ h => h⟩) fun _ =>
      ((tri_aheadAll_onto (n := n) (l := un l r)).pre fun _ h => h.1).post fun _ w h => ⟨h.1, h.2.1, fun a ha => h.2.2 a (mem_un.mpr (.inl ha))⟩
theorem tri_aheadAll_led (own : Own c g ρ) (ht : TypCore c g ρ st) (hb : Tab c g ρ st) (hc : Cov g ρ st f) (late : Renewed c g ρ st f) (h : Told g ρ st P l) (hF : ∀ k, F k → Hits g l k) :
    Tri c (fun w => w.f = f) (aheadAll n l) fun r w => w.f = f ∧ Told g ρ st (Any st P) r ∧ ∀ k, LedAny c g st P F k → Hits g r k :=
  (both (tri_aheadAll ht hb hc late h) tri_aheadAll_onto).post fun r w hw => ⟨hw.1.1, hw.1.2, fun k hk => by
    induction hk with
    | here h => exact (hF _ h).mono hw.2.2.2
    | tab h1 h2 => obtain ⟨a, ha, h3, _⟩ := hw.1.2 _ h1; exact hits_tbl own hb ha h3 h2 hw.2.2.1
    | on _ h1 ih => exact hits_on hb ih h1 hw.2.2.1⟩
theorem tri_aheadFrom_led (own : Own c g ρ) (ht : TypCore c g ρ st) (hb : Tab c g ρ st) (hc : Cov g ρ st f) (late : Renewed c g ρ st f) (h : Told g ρ st P l) :
    Tri c (fun w => w.f = f) (aheadFrom n d l) fun r w => w.f = f ∧ Told g ρ st (fun o => if d ≥ 3 then Any st (By st P n) o else By st P n o) r ∧
      ∀ k, (if d ≥ 3 then LedAny c g st (By st P n) (Led c g st P None' n) k else Led c g st P None' n k) → Hits g r k := by
  unfold aheadFrom
  have pl : Tri c (fun w : W => w.f = f) places fun _ w => w.f = f := ⟨fun _ h => h, fun _ h _ => h⟩
  refine tri_bind (Q := fun r w => w.f = f ∧ Told g ρ st (By st P n) r ∧ ∀ k, Led c g st P None' n k → Hits g r k) (tri_aheadBy_led own ht hb hc late h fun _ h => h.elim) fun r => tri_pull' ?_ fun hr => ?_
  · refine tri_ite (fun _ => ?_) fun _ => tri_pure fun _ h => h
    exact tri_bind (Q := fun _ _ => False) ⟨fun _ h => h, fun _ h _ => h⟩ fun n => (tri_aheadAll_onto (c := c) (f := f)).no
  · refine tri_ite (fun e => ?_) fun e => tri_pure fun w hw => ⟨hw, by simpa only [ite_eq_right e] using hr⟩
    refine tri_bind pl fun m => ?_
    simpa only [ite_eq_left e] using tri_aheadAll_led (n := m) own ht hb hc late hr.1 hr.2

/-- Where the callee's place begins here, and by how many references it goes on. -/
theorem places_key {as_ : List (Nat × Judge.Got)} {via : List Loan} {ρ' : Env} {first : Nat → Ref → Prop} (hh : Handed g ρ st as_ via ρ' first) (x d : Nat) :
    ∃ P : Ref → Prop, Told g ρ st P (whence as_ via x d).1 ∧
      (∀ r, outsAt st first x d r → if d ≥ 3 then Any st (By st P (whence as_ via x d).2) r else By st P (whence as_ via x d).2 r) ∧
      ∀ k, nearAt c g st first x d k → if d ≥ 3 then LedAny c g st (By st P (whence as_ via x d).2) (Led c g st P None' (whence as_ via x d).2) k else Led c g st P None' (whence as_ via x d).2 k := by
  unfold whence
  cases hx : as_.lookup x with
  | some v =>
    refine ⟨first x, hh.told x v hx, fun r hr => ?_, fun r hr => ?_⟩
    · match d with
      | 0 => exact hr.elim
      | 1 => exact hr
      | 2 => exact hr
      | 3 => exact hr
      | _ + 4 => exact hr.elim
    · match d with
      | 0 => exact hr.elim
      | 1 => exact hr.elim
      | 2 => exact hr
      | 3 => exact hr
      | _ + 4 => exact hr.elim
  | none =>
    let P : Ref → Prop := fun m => ∃ o, ρ'.lookup x = some o ∧ m = slot o
    have one : ∀ r, first x r → ∃ k, P k ∧ Next st k r := fun r h =>
      have ⟨o, h1, h2⟩ := hh.first x r hx h; ⟨_, ⟨o, h1, rfl⟩, h2⟩
    have up : ∀ n r, By st (first x) n r → By st P (n + 1) r := by
      intro n
      induction n with
      | zero => exact one
      | succ n ih => exact fun r ⟨k, h1, h2⟩ => ⟨k, ih k h1, h2⟩
    have upL : ∀ n l, Led c g st (first x) None' n l → Led c g st P None' (n + 1) l := by
      intro n
      induction n with
      | zero => exact fun _ h => h.elim
      | succ n ih => exact fun l h => h.imp (fun ⟨r, h1, h2⟩ => ⟨r, up n r h1, h2⟩) fun ⟨k, h1, h2⟩ => ⟨k, ih k h1, h2⟩
    refine ⟨P, fun m ⟨o, h1, h2⟩ => hh.outer x o hx h1 m h2, fun r hr => ?_, fun l hl => ?_⟩
    · match d with
      | 0 => exact hr.elim
      | 1 => exact up 0 r hr
      | 2 => exact up 1 r hr
      | 3 => exact Any.mono (fun r h => .here (up 2 r h)) hr
      | _ + 4 => exact hr.elim
    · match d with
      | 0 => exact hl.elim
      | 1 => exact hl.elim
      | 2 => exact upL 1 l hl
      | 3 =>
        show LedAny c g st (By st P 3) (Led c g st P None' 3) l
        induction hl with
        | here h => exact .here (upL 2 _ h)
        | tab h1 h2 => exact .tab (Any.mono (fun r h => .here (up 2 r h)) h1) h2
        | on _ h1 ih => exact .on ih h1
      | _ + 4 => exact hl.elim
/-- **The places of one who is called, as in `tri_seenAs_out`, and among them all that somebody else may have led to.** -/
theorem tri_seenAs_led (own : Own c g ρ) (ht : TypCore c g ρ st) (hb : Tab c g ρ st) (hc : Cov g ρ st f) (late : Renewed c g ρ st f) {as_ : List (Nat × Judge.Got)} {via : List Loan}
    {ρ' : Env} {first : Nat → Ref → Prop} (hh : Handed g ρ st as_ via ρ' first) {a : Loan} (e : a.loc = .out x d) :
    Tri c (fun w => w.f = f) (seenAs as_ via a) fun r w => w.f = f ∧
      ∃ b, r = b.map (fun m => { m.then_ a with w := m.w && a.w }) ∧ Told g ρ st (outsAt st first x d) b ∧ ∀ k, nearAt c g st first x d k → Hits g b k := by
  have key := places_key (c := c) hh x d
  obtain ⟨P, h1, h2, h3⟩ := key
  unfold seenAs
  rw [e]
  exact tri_bind (tri_aheadFrom_led own ht hb hc late h1) fun r => tri_pure fun w hw => ⟨hw.1, r, rfl, fun q hq => hw.2.1 q (h2 q hq), fun k hk => hw.2.2 k (h3 k hk)⟩
/-- It is as `Tab.far` and `Rely.shown` ask for it. -/
theorem firmAt_shown (h : outsAt st first x d k) (ho : Tbl c g k.o l') : nearAt c g st first x (min (d + 1) 3) l' := by
  match d with
  | 0 => exact h.elim
  | 1 => exact .inl ⟨k, h, ho⟩
  | 2 => exact .here (.inl ⟨k, h, ho⟩)
  | 3 => exact .tab h ho
  | _ + 4 => exact h.elim
theorem firmAt_far (h : nearAt c g st first x d k) (ho : InT c k.loc l') : nearAt c g st first x (min (d + 1) 3) l' := by
  match d with
  | 0 => exact h.elim
  | 1 => exact h.elim
  | 2 => exact .here (.inr ⟨k, h, ho⟩)
  | 3 => exact .on h ho
  | _ + 4 => exact h.elim
#print axioms tri_seenAs_led
end Ku.G
