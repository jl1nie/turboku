import Ku.Cover
/-! # Talking about what the judge does

A judge that says nothing against a program has done all its steps without a mistake (`errs = []`). `Tri`: if `P` holds before and
nothing was said until behind it, then `Q` holds behind it; and who said something has not taken it back. -/
namespace Ku.Cover
set_option autoImplicit true
open Ku.Base Ku.Judge
/-- All that one says that it does is said by the other too. -/
structure Up (s s' : Sum) : Prop where
  touch : ∀ l ∈ s.touch, l ∈ s'.touch
  inner : ∀ l ∈ s.inner, l ∈ s'.inner
  writes : ∀ l ∈ s.writes, l ∈ s'.writes
  stores : ∀ l ∈ s.stores, l ∈ s'.stores
  past : ∀ l ∈ s.past, l ∈ s'.past
  needs : ∀ n ∈ s.needs, n ∈ s'.needs
theorem Up.refl : Up s s := ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => by first | exact h | exact mem_un.mpr (.inl h) | cases h⟩
theorem Up.trans (h : Up a b) (k : Up b c) : Up a c := ⟨fun _ x => k.touch _ (h.touch _ x), fun _ x => k.inner _ (h.inner _ x), fun _ x => k.writes _ (h.writes _ x), fun _ x => k.stores _ (h.stores _ x), fun _ x => k.past _ (h.past _ x), fun _ x => k.needs _ (h.needs _ x)⟩
/-- What the table says of this function. -/
def _root_.Ku.Judge.Cx.said (c : Cx) : Sum := c.t.sums.getD c.me {}
/-- So far nothing was said against it, and all that it does is in the table: that was made in rounds until nothing was new. -/
def Ok (c : Cx) (w : W) : Prop := w.errs = [] ∧ Up w.sum c.said ∧ (∀ n v, (n, v) ∈ w.globs → ∀ l ∈ v.loans, l ∈ (c.t.globs.getD n {}).loans) ∧ ∀ l ∈ w.nodes.loans, l ∈ c.t.nodes.loans
structure Tri (c : Cx) (P : W → Prop) (m : J α) (Q : α → W → Prop) : Prop where
  mono : ∀ w, Ok c ((m c) w).2 → Ok c w
  spec : ∀ w, P w → Ok c ((m c) w).2 → Q ((m c) w).1 ((m c) w).2
theorem Tri.weak (h : Tri c P m Q) (h1 : ∀ w, P' w → P w) (h2 : ∀ a w, Q a w → Q' a w) : Tri c P' m Q' :=
  ⟨h.mono, fun w hp he => h2 _ _ (h.spec w (h1 w hp) he)⟩
theorem Tri.post (h : Tri c P m Q) (h2 : ∀ a w, Q a w → Q' a w) : Tri c P m Q' := h.weak (fun _ h => h) h2
theorem Tri.pre (h : Tri c P m Q) (h1 : ∀ w, P' w → P w) : Tri c P' m Q := h.weak h1 (fun _ _ h => h)
theorem tri_pure {a : α} (h : ∀ w, P w → Q a w) : Tri c P (pure a : J α) Q := ⟨fun _ h => h, fun w hp _ => h w hp⟩
theorem tri_bind {m : J α} {f : α → J β} (h1 : Tri c P m Q) (h2 : ∀ a, Tri c (Q a) (f a) Z) : Tri c P (m >>= f) Z := by
  refine ⟨fun w he => h1.mono w ((h2 _).mono _ he), fun w hp he => ?_⟩
  exact (h2 _).spec _ (h1.spec w hp ((h2 _).mono _ he)) he
theorem tri_read : Tri c P (read : J Cx) (fun a w => a = c ∧ P w) := ⟨fun _ h => h, fun _ hp _ => ⟨rfl, hp⟩⟩
theorem tri_get : Tri c P (get : J W) (fun a w => a = w ∧ P w) := ⟨fun _ h => h, fun _ hp _ => ⟨rfl, hp⟩⟩
theorem tri_modify {f : W → W} (h0 : ∀ w, Ok c (f w) → Ok c w) (h : ∀ w, P w → Q () (f w)) : Tri c P (modify f : J Unit) Q :=
  ⟨fun w he => h0 w he, fun w hp _ => h w hp⟩
theorem un_nil [BEq α] {l k : List α} (h : un l k = []) : l = [] := by
  unfold un at h
  induction k generalizing l with
  | nil => exact h
  | cons a k ih =>
    have := ih (l := if l.contains a then l else l ++ [a]) h
    split at this
    · exact this
    · simp at this
theorem tri_err {s : String} : Tri c P (err s) Q := by
  have key : ∀ w : W, (un w.errs [s!"{s} #{w.now}"]) ≠ [] := by
    intro w h
    have h1 := un_nil h
    rw [h1] at h; simp [un] at h
  exact ⟨fun w he => absurd he.1 (key w), fun w _ he => absurd he.1 (key w)⟩
theorem tri_ite {p : Prop} [Decidable p] {m k : J α} (h1 : p → Tri c P m Q) (h2 : ¬p → Tri c P k Q) : Tri c P (if p then m else k) Q := by
  split
  · exact h1 ‹_›
  · exact h2 ‹_›
/-- One after the other; `I` holds before and behind each. -/
theorem tri_for {β : Type} {l : List α} {f : α → β → J (ForInStep β)} {init : β} {I : β → W → Prop}
    (h : ∀ a ∈ l, ∀ b, Tri c (I b) (f a b) fun s w => match s with | .yield b' => I b' w | .done b' => I b' w) : Tri c (I init) (forIn l init f) I := by
  induction l generalizing init with
  | nil => simp only [List.forIn_nil]; exact tri_pure fun _ h => h
  | cons a l ih =>
    simp only [List.forIn_cons]
    refine tri_bind (h a (List.mem_cons_self ..) init) fun s => ?_
    cases s with
    | done b => exact tri_pure fun _ h => h
    | yield b => exact ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
/-- All in turn: what each says stays said. -/
theorem tri_each {l : List α} {f : α → β → J (ForInStep β)} {init : β} {I : W → Prop} {Z : α → Prop}
    (h : ∀ a ∈ l, ∀ b, Tri c I (f a b) fun s w => I w ∧ Z a ∧ ∃ b', s = .yield b') : Tri c I (forIn l init f) fun _ w => I w ∧ ∀ a ∈ l, Z a := by
  induction l generalizing init with
  | nil => simp only [List.forIn_nil]; exact tri_pure fun _ h => ⟨h, by simp⟩
  | cons a l ih =>
    simp only [List.forIn_cons]
    refine tri_bind (h a (List.mem_cons_self ..) init) fun s => ?_
    cases s with
    | done b => exact ⟨fun _ h => h, fun w hp _ => by obtain ⟨_, _, _, e⟩ := hp; cases e⟩
    | yield b =>
      by_cases hr : Z a
      · refine (ih (init := b) fun a ha => h a (List.mem_cons_of_mem _ ha)).weak (fun w hp => hp.1) fun _ w hp => ⟨hp.1, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hr
        · exact hp.2 x hx
      · have := ih (init := b) fun a ha => h a (List.mem_cons_of_mem _ ha)
        exact ⟨this.mono, fun w hp _ => absurd hp.2.1 hr⟩
/-! ## Without a word on what holds in between -/
theorem by_read {k : Cx → J β} (h : Tri c P (k c) Z) : Tri c P (read >>= k) Z := ⟨h.mono, h.spec⟩
theorem by_get {k : W → J β} (h : ∀ a, Tri c (fun w => w = a ∧ P w) (k a) Z) : Tri c P (get >>= k) Z :=
  ⟨fun w he => (h w).mono w he, fun w hp he => (h w).spec w ⟨rfl, hp⟩ he⟩
theorem by_ty {k : Ty → J β} (h : Tri c P (k (c.f.types.getD x .void)) Z) : Tri c P (Judge.ty x >>= k) Z := ⟨h.mono, h.spec⟩
theorem by_vf {k : VF → J β} (h : ∀ v, Tri c (fun w => v = w.f.vs.getD x {} ∧ P w) (k v) Z) : Tri c P (Judge.vf x >>= k) Z :=
  ⟨fun w he => (h (w.f.vs.getD x {})).mono w he, fun w hp he => (h (w.f.vs.getD x {})).spec w ⟨rfl, hp⟩ he⟩
/-- Only that what was said stays said. -/
theorem Tri.no (h : Tri c P m Q) : Tri c (fun _ => False) m Z := ⟨h.mono, fun _ h => h.elim⟩
/-- For each thing that is known before. -/
theorem tri_fix {F : Fact → Prop} (h0 : Tri c P0 m Q0) (h : ∀ f, F f → Tri c (fun w => w.f = f) m Q) : Tri c (fun w => F w.f) m Q :=
  ⟨h0.mono, fun w hp he => (h w.f hp).spec w rfl he⟩
/-- It only looks. -/
theorem by_look {m : J α} {k : α → J β} (hm : ∃ a, ∀ w, (m c) w = (a, w)) (h : ∀ a, Tri c P (k a) Z) : Tri c P (m >>= k) Z := by
  obtain ⟨a, ha⟩ := hm
  have e : ∀ w, ((m >>= k) c) w = (k a c) w := fun w => by show (k ((m c) w).1 c) ((m c) w).2 = _; rw [ha w]
  exact ⟨fun w he => (h a).mono w (by rw [← e]; exact he), fun w hp he => by rw [e] at he ⊢; exact (h a).spec w hp he⟩
/-- What was so before still is. -/
theorem by_seq {m : J α} {k : α → J β} (h1 : Tri c P m fun _ w => P w) (h2 : ∀ a, Tri c P (k a) Z) : Tri c P (m >>= k) Z := tri_bind h1 h2
theorem by_pure {a : α} {k : α → J β} (h : Tri c P (k a) Z) : Tri c P (pure a >>= k) Z := ⟨h.mono, h.spec⟩
/-- A thing that is so whenever we get here. -/
theorem tri_have {p : Prop} {m : J α} (hm : ∀ w, Ok c ((m c) w).2 → Ok c w) (h1 : ∀ w, P w → p) (h2 : p → Tri c P m Q) : Tri c P m Q :=
  ⟨hm, fun w hp he => (h2 (h1 w hp)).spec w hp he⟩
theorem tri_const {p : Prop} {m : J α} (h : p → Tri c P m Q) (hm : ¬p → ∀ w, Ok c ((m c) w).2 → Ok c w) : Tri c (fun w => p ∧ P w) m Q := by
  by_cases hp : p
  · exact (h hp).pre fun _ h => h.2
  · exact ⟨hm hp, fun w hw => absurd hw.1 hp⟩
/-- What is known beforehand helps. `h0`: it does no harm without that. -/
theorem tri_pull {p : Prop} {m : J α} (h0 : Tri c P m Q0) (h : p → Tri c P m Q) : Tri c (fun w => P w ∧ p) m Q :=
  ⟨h0.mono, fun w hp he => (h hp.2).spec w hp.1 he⟩
theorem tri_pull' {p : Prop} {m : J α} (h0 : Tri c (fun _ => False) m fun _ _ => False) (h : p → Tri c P m Q) : Tri c (fun w => P w ∧ p) m Q :=
  ⟨h0.mono, fun w hp he => (h hp.2).spec w hp.1 he⟩
theorem tri_forM {l : List α} {f : α → J Unit} {Z : α → Prop} (h : ∀ a ∈ l, Tri c P (f a) fun _ w => P w ∧ Z a) : Tri c P (l.forM f) fun _ w => P w ∧ ∀ a ∈ l, Z a := by
  induction l with
  | nil => exact tri_pure fun _ h => ⟨h, by simp⟩
  | cons a l ih =>
    show Tri c P (f a >>= fun _ => l.forM f) _
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    refine ⟨fun w he => h1.mono w (h2.mono _ he), fun w hp he => ?_⟩
    have h3 := h1.spec w hp (h2.mono _ he)
    have h4 := h2.spec _ h3.1 he
    refine ⟨h4.1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h3.2
    · exact h4.2 x hx
theorem tri_mapM {l : List α} {f : α → J β} {Z : α → β → Prop} (h : ∀ a ∈ l, Tri c P (f a) fun b w => P w ∧ Z a b) :
    Tri c P (l.mapM f) fun r w => P w ∧ ∀ a ∈ l, ∃ b ∈ r, Z a b := by
  induction l with
  | nil => exact tri_pure fun _ h => ⟨h, by simp⟩
  | cons a l ih =>
    simp only [List.mapM_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    refine ⟨fun w he => h1.mono w (h2.mono _ he), fun w hp he => ?_⟩
    have h3 := h1.spec w hp (h2.mono _ he)
    have h4 := h2.spec _ h3.1 he
    refine ⟨h4.1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, List.mem_cons_self .., h3.2⟩
    · obtain ⟨b, hb, hz⟩ := h4.2 x hx; exact ⟨b, List.mem_cons_of_mem _ hb, hz⟩
/-! ## The small steps -/
theorem tri_upd {g : Fact → Fact} (h : ∀ w, P w → Q () { w with f := g w.f }) : Tri c P (Judge.upd g) Q := tri_modify (fun _ h => h) h
/-- What is told is in the table. -/
theorem tri_tell {g : Sum → Sum} (hg : ∀ s, Up s (g s)) (h : ∀ w, P w → Up (g w.sum) c.said → Q () { w with sum := g w.sum }) : Tri c P (Judge.tell g) Q :=
  ⟨fun _ h => ⟨h.1, (hg _).trans h.2.1, h.2.2⟩, fun w hp he => h w hp he.2.1⟩
/-- Exactly the exception of passed: an entire out y 1 has been
replaced, so the second hop need not be recorded in the incoming
arena-reset summary. -/
def PastExempt (f : Fact) (y d : Nat) : Prop :=
  d = 2 ∧ Loc.out y 1 ∈ f.renew

def PastRecorded (c : Cx) (f : Fact) (l : Loc) : Prop :=
  f.old = true → ∀ y d, l = .out y d → PastExempt f y d ∨ l ∈ c.said.past

theorem needs_add (s : Sum) (g : Nat) : Up s {s with needs := un s.needs [g]} := by
  refine ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, ?_⟩
  intro x hx
  simp only [un,List.foldl_cons,List.foldl_nil]
  split
  · exact hx
  · simp [hx]
theorem past_add (s : Sum) (l : Loc) :
    Up s {s with past := un s.past [l]} := by
  refine ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, ?_, fun _ h => h⟩
  intro x hx
  simp only [un,List.foldl_cons,List.foldl_nil]
  split
  · exact hx
  · simp [hx]

theorem past_added (s : Sum) (l : Loc) : l ∈ un s.past [l] := by
  simp only [un,List.foldl_cons,List.foldl_nil]
  split
  · simpa using ‹s.past.contains l = true›
  · simp

/-- The actual passed action does not change facts. Whenever it is
required to record an incoming loan, a successful judge run proves
membership in the declared fixed-point summary. -/
theorem tri_passed (F : Fact → Prop) :
    Tri c (fun w => F w.f) (passed l) (fun _ w => F w.f ∧ PastRecorded c w.f l) := by
  unfold passed
  refine by_get fun w0 => tri_ite (fun old => ?_) fun no => ?_
  · cases l with
    | out y d =>
      refine tri_ite (fun _ => ?_) fun exempt => ?_
      · exact tri_tell (fun s => past_add s (.out y d)) fun w h hu =>
          ⟨h.2, fun _ x j eq => by cases eq; exact .inr (hu.past _ (past_added _ _))⟩
      · refine tri_pure fun w h => ⟨h.2, fun _ x j eq => ?_⟩
        cases eq
        left
        rw [h.1]
        unfold PastExempt
        simpa using exempt
    | _ =>
      exact tri_pure fun w h => ⟨h.2, by simp [PastRecorded]⟩
  · exact tri_pure fun w h => ⟨h.2, fun old => (no (h.1 ▸ old)).elim⟩

theorem tri_passed_f (F : Fact → Prop) :
    Tri c (fun w => F w.f) (passed l) (fun _ w => F w.f) :=
  (tri_passed F).post fun _ _ h => h.1

/-- passed changes only the summary, so every frame invariant
independent of it is preserved (including held values and time). -/
theorem tri_passed_frame {P : W → Prop}
    (frame : ∀ w s, P w → P {w with sum := s}) :
    Tri c P (passed l) (fun _ w => P w) := by
  unfold passed
  refine by_get fun w0 => tri_ite (fun _ => ?_) fun _ => tri_pure fun _ h => h.2
  cases l with
  | out y d =>
    exact tri_ite (fun _ => tri_tell (fun s => past_add s (.out y d))
      fun w h _ => frame w _ h.2) fun _ => tri_pure fun _ h => h.2
  | _ => exact tri_pure fun _ h => h.2

theorem tri_passed_loans_f (F : Fact → Prop) {ls : List Loan} :
    Tri c (fun w => F w.f) (ls.forM fun m => passed m.loc) (fun _ w => F w.f) :=
  (tri_forM (Z := fun _ => True) fun m _ =>
    (tri_passed_f F (l := m.loc)).post fun _ _ h => ⟨h, trivial⟩).post fun _ _ h => h.1

#print axioms tri_passed_frame
#print axioms tri_passed_loans_f
#print axioms tri_passed
#print axioms tri_passed_f
theorem tri_ty : Tri c P (Judge.ty x) (fun t w => t = c.f.types.getD x .void ∧ P w) := ⟨fun _ h => h, fun _ hp _ => ⟨rfl, hp⟩⟩
theorem tri_vf : Tri c P (Judge.vf x) (fun v w => v = w.f.vs.getD x {} ∧ P w) := ⟨fun _ h => h, fun _ hp _ => ⟨rfl, hp⟩⟩
/-- **R1**: who gets past this has a value. -/
theorem tri_usable : Tri c P (Judge.usable x) (fun _ w => P w ∧ (w.f.vs.getD x {}).has = .full) := by
  unfold Judge.usable
  refine tri_bind tri_vf fun v => ?_
  split
  · rename_i e; exact tri_pure fun w h => ⟨h.2, by rw [← h.1]; exact e⟩
  all_goals exact tri_err

/-- The test after recording passed, separated here only to prove
its exact effects; the actual Judge action is definitionally equal. -/
def stalesCheck (l : Loc) : J Unit := do
  if (← read).among (← get).f.stale l then match l with
    | .glob g => err s!"R5 global {g} is looked at, and may lead to a node that went with a mark"
    | .node => err "R5 what an older node leads to may have gone with a mark"
    | .out y _ => err s!"R5 what {y} leads to may lead to a node that went with a mark"
    | _ => pure ()
  else if (← get).f.old then
    -- What lay there when the function began, and still does.
    let c ← read
    match l with
      | .glob g => if (c.t.globs.getD g {}).loans.any (·.loc == .node) && !(← get).f.fresh.contains g then err s!"R5 global {g} is looked at, and its node may have gone when an arena began again"
      | .out y d => if !(← get).f.renew.contains l && (let _ := d; toNode c.D 20 (c.f.types.getD y .void)) then err s!"R5 what {y} leads to is looked at, and its node may have gone when an arena began again"
      | _ => pure ()

theorem stales_split (l : Loc) :
    stales l = (passed l >>= fun _ => stalesCheck l) := rfl

def StalesStatic (c : Cx) (f : Fact) (l : Loc) : Prop :=
  (∀ x, l ≠ .var x) → l ≠ .text → l ≠ .raw → l ∉ f.stale ∧ (f.old = true → match l with
    | .glob n => (∀ a ∈ (c.t.globs.getD n {}).loans, a.loc ≠ .node) ∨ n ∈ f.fresh
    | .out x _ => l ∈ f.renew ∨ toNode c.D 20 (c.f.types.getD x .void) = false
    | _ => True)
theorem tri_stales_check : Tri c (fun w => w.f = f) (stalesCheck l) (fun _ w => w.f = f ∧ StalesStatic c f l) := by
  unfold stalesCheck
  refine by_read (by_get fun k => tri_ite (fun h => ?_) fun h => by_get fun k' => ?_)
  · cases l <;> first | exact tri_err | exact tri_pure fun w h => ⟨h.2, fun h1 h2 h3 => by simp at h1 h2 h3⟩
  · have base : ∀ w : W, (w = k' ∧ w = k ∧ w.f = f) → l ∉ f.stale := by
      rintro w ⟨rfl, rfl, e⟩ he; apply h; rw [e]; simp [Cx.among, he]
    refine tri_ite (fun ho => by_read ?_) fun ho => tri_pure fun w hw => ⟨hw.2.2, fun _ _ _ => ⟨base w hw, fun e => absurd (by rw [← hw.1, hw.2.2]; exact e) ho⟩⟩
    cases l with
    | glob g =>
      refine by_get fun k2 => tri_ite (fun _ => tri_err) fun h1 => tri_pure fun w hw => ⟨hw.2.2.2, fun _ _ _ => ⟨base w hw.2, fun _ => ?_⟩⟩
      obtain ⟨rfl, rfl, rfl, e⟩ := hw
      rw [e] at h1
      simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq, Bool.not_eq_true', not_and, List.contains_eq_mem, decide_eq_false_iff_not, Classical.not_not] at h1
      by_cases h2 : ∃ a ∈ (c.t.globs.getD g {}).loans, a.loc = .node
      · exact .inr (h1 h2)
      · exact .inl fun a ha e => h2 ⟨a, ha, e⟩
    | out y d =>
      refine by_get fun k2 => tri_ite (fun _ => tri_err) fun h1 => tri_pure fun w hw => ⟨hw.2.2.2, fun _ _ _ => ⟨base w hw.2, fun _ => ?_⟩⟩
      obtain ⟨rfl, rfl, rfl, e⟩ := hw
      rw [e] at h1
      simp only [Bool.and_eq_true, Bool.not_eq_true', not_and, List.contains_eq_mem, decide_eq_false_iff_not, Bool.not_eq_true] at h1
      by_cases h2 : Loc.out y d ∈ f.renew
      · exact .inl h2
      · exact .inr (h1 h2)
    | _ => exact tri_pure fun w hw => ⟨hw.2.2, fun _ _ _ => ⟨base w hw, fun _ => trivial⟩⟩

/-- New Clean condition at an arena reset. Unlike StalesStatic, the
out branch is a summary obligation, not a conclusion about the type.
The explicit renewal exception is exactly that of passed. -/
def PastClean (c : Cx) (f : Fact) (l : Loc) : Prop :=
  (∀ x, l ≠ .var x) → l ≠ .text → l ≠ .raw → l ∉ f.stale ∧ (f.old = true → match l with
    | .glob n => (∀ a ∈ (c.t.globs.getD n {}).loans, a.loc ≠ .node) ∨ n ∈ f.fresh
    | .out x d => l ∈ f.renew ∨ PastExempt f x d ∨ l ∈ c.said.past
    | _ => True)

theorem past_clean_of (h : StalesStatic c f l) (hp : PastRecorded c f l) :
    PastClean c f l := by
  intro hv ht hr
  obtain ⟨hs,ho⟩ := h hv ht hr
  refine ⟨hs, fun old => ?_⟩
  cases e : l with
  | out x d =>
    exact .inr (by simpa only [e] using hp old x d e)
  | _ => simpa only [e] using ho old

theorem tri_stales_past :
    Tri c (fun w => w.f = f) (stales l) (fun _ w => w.f = f ∧ PastClean c f l) := by
  rw [stales_split]
  have hrecord : Tri c (fun w => w.f = f) (passed l) (fun _ w => w.f = f ∧ PastRecorded c f l) :=
    (tri_passed (c := c) (l := l) (· = f)).post fun _ w h => ⟨h.1, by rw [← h.1]; exact h.2⟩
  refine tri_bind hrecord fun _ => ?_
  exact tri_pull (tri_stales_check (c := c) (f := f) (l := l))
    fun h => tri_stales_check.post fun _ _ hw => ⟨hw.1, past_clean_of hw.2 h⟩

theorem tri_looks_past :
    Tri c (fun w => w.f = f) (looks l) (fun _ w => w.f = f ∧ PastClean c f l) := by
  unfold looks
  refine tri_bind tri_stales_past fun _ => ?_
  cases l with
  | glob g =>
    refine by_get fun k => ?_
    exact tri_ite (fun _ => tri_tell (fun s => needs_add s _) fun w h _ => h.2) (fun _ => tri_pure fun w h => h.2)
  | _ => exact tri_pure fun w h => h

#print axioms tri_stales_past
#print axioms tri_looks_past

end Ku.Cover
