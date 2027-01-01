import Ku.GClear
import Ku.GStore
/-! # G 18: what is promised for what is put somewhere (`Rely`) goes on to who is called

`Rely` says of a function that what it puts somewhere, by what it says of itself (`Sum.stores`), is told where it lies. Its `over` cannot be passed on as it
is: it speaks of what this function looks at. `Puts` is what goes on: where two names of the function meet and one of them gets something, there somebody
else may put things, too, and the tables tell all of it. `Puts.rely` gives `Rely` back. For functions that have no variables of others. -/
namespace Ku.G
open Ku.Base Ku.Judge Ku.Cover Ku.Event Ku.Event.Revised
set_option autoImplicit true

theorem insides_join {m : Nat} : ∀ {a b : List S}, m ∈ insides (S.join a b) → m ∈ insides a ∨ m ∈ insides b
  | [], b, h => .inr h
  | a :: l, b, h => by
    unfold S.join at h
    split at h
    · rename_i r e; cases e
      have h : m ∈ insides (.cell :: r) := h
      simp only [insides, List.filterMap_cons, List.mem_cons] at h ⊢
      rcases h with h | h
      · exact .inl (by simp [h])
      · exact .inr h
    · rename_i e _; cases e
      have app : ∀ x : List S, insides (a :: x) = insides [a] ++ insides x := fun x => by rw [insides, insides, insides, ← List.filterMap_append]; rfl
      rw [app] at h
      rcases List.mem_append.mp h with h | h
      · exact .inl (by rw [insides, show a :: l = [a] ++ l from rfl, List.filterMap_append]; exact List.mem_append_left _ h)
      · rcases insides_join h with h | h
        · exact .inl (by rw [insides, show a :: l = [a] ++ l from rfl, List.filterMap_append]; exact List.mem_append_right _ h)
        · exact .inr h
    · rename_i e; cases e

/-! ## Ways that meet -/
theorem meets_und' (hu : Und w k r) (hl : Along D b t l k) (ha : Along D b' t' a w) : meets l a = true := by
  induction w generalizing k t t' l a r with
  | nil =>
    simp only [Along] at ha
    have : a = [] ∨ a = [.run] := by rw [ha]; exact endOf_two
    rcases this with rfl | rfl
    · cases l with | nil => simp [meets] | cons x l => cases x <;> simp [meets]
    · cases l with | nil => simp [meets] | cons x l => cases x <;> cases l <;> simp [meets]
  | cons s w ih =>
    cases hu with
    | cons hp hu =>
      cases a with
      | nil => simp [Along] at ha
      | cons y a =>
        cases l with
        | nil => simp [Along] at hl
        | cons x l =>
          obtain ⟨h1, u, _, h2⟩ := ha
          obtain ⟨g1, u', _, g2⟩ := hl
          exact stp_pos g1 h1 hp.symm (ih hu g2 h2)
theorem meets_over (h : Over w k) (hl : Along D b t l k) (ha : Along D b' t' a w) : meets a l = true := by
  obtain ⟨r, h | h⟩ := h
  · rw [meets_comm]; exact meets_und' h hl ha
  · exact meets_und' h ha hl
theorem over_comm (h : Over w k) : Over k w := have ⟨r, h⟩ := h; ⟨r, h.symm⟩
theorem over_nil : Over [] k := ⟨k, .inl .nil⟩
theorem over_cut : ∀ {p : List Sel}, Over (p ++ r) k → Over p k
  | [], _ => over_nil
  | s :: p, h => by
    cases k with
    | nil => exact over_comm over_nil
    | cons s' k =>
      obtain ⟨r', h | h⟩ := h <;> cases h with
      | cons hp h => first | exact Over.cons hp (over_cut ⟨_, .inl h⟩) | exact Over.cons hp.symm (over_cut ⟨_, .inr h⟩)
theorem over_app : ∀ {p : List Sel}, Over (p ++ w) (p ++ k) → Over w k
  | [], h => h
  | s :: p, h => by
    obtain ⟨r, h | h⟩ := h <;> cases h with
    | cons _ h => first | exact over_app ⟨_, .inl h⟩ | exact over_app ⟨_, .inr h⟩

/-! ## The promise -/
structure Puts (c : Cx) (g : Call) (ρ : Env) : Prop where
  told : ∀ l m, (l, m) ∈ c.said.stores → g.puts l m
  wrote : ∀ (q : Loan) (a : Base.At), Listed c q → (∃ x d, q.loc = .out x d) → a.o < g.start → Way g ρ q false a.o a.way → g.wrote q.loc a.o a.way
  before : ∀ x d m, (.out x d, m) ∈ c.said.stores → ∀ r, Tells g ρ m r → Firm g r ∨ r.o < g.start
  text : ∀ l m, (l, m) ∈ c.said.stores → ∀ (q : Loan) (a : Base.At), q.loc = l → Way g ρ q false a.o a.way → ∀ r, Tells g ρ m r → (g.T a.o).text = false
  apart : ∀ l m, (l, m) ∈ c.said.stores → ∀ (q : Loan) (o : Nat) (way : List Sel), q.loc = l → Listed c q → Reaches g ρ q o way → ∀ y d k, g.hot (.out y d) → g.outs y d k → k.o = o → Over way k.way → l ≠ .out y d →
    ∀ r, Tells g ρ m r → Hard g o
  tabs : ∀ l m, (l, m) ∈ c.said.stores → ∀ (q : Loan) (a : Base.At), q.loc = l → Way g ρ q false a.o a.way → ∀ r, Tells g ρ m r →
    (a.o < g.globs → ∃ l' ∈ (c.t.globs.getD a.o {}).loans, Tells g ρ l' r) ∧ ((g.T a.o).node = true → ∃ l' ∈ c.t.nodes.loans, Tells g ρ l' r)
  one : ∀ y d k, g.outs y d k → 1 ≤ d
/-- **It is what `Rely` asks for.** -/
theorem Puts.rely {c : Cx} {g : Call} {ρ : Env} (P : Puts c g ρ) (own : Own c g ρ) (only : ∀ n l, l ∈ (c.t.globs.getD n {}).loans → Still l.loc) (onlyN : ∀ l, l ∈ c.t.nodes.loans → Still l.loc) : Rely c g ρ := by
  have shown : ∀ y d k, g.outs y d k → k.o < g.globs ∨ (g.T k.o).node = true → 1 ≤ d ∧ ∀ a, (k.o < g.globs ∧ InT c (.glob k.o) a) ∨ ((g.T k.o).node = true ∧ InT c .node a) → g.near y (min (d + 1) 3) a :=
    fun y d k hk _ => ⟨P.one y d k hk, fun a ha => own.shown y d k hk a ha⟩
  refine ⟨P.told, P.wrote, P.before, fun l m hm q a e hq hw y d k hot hk ho hov ne r hr => ?_, P.tabs, shown, own.locals, fun o ho => (own.kinds o ho).1⟩
  have hard := P.apart l m hm q a.o a.way e hq ⟨false, _, [], hw, by simp, fun e => by cases e⟩ y d k hot hk ho hov ne r hr
  have go : ∀ a' : Loan, Tbl c g a.o a' → Tells g ρ a' r → Still a'.loc → Firm g r ∧ 1 ≤ d ∧ ∃ l, ByOther g y (min (d + 1) 3) l r ∧ Spot g l r := fun a' h1 h2 h3 =>
    ⟨firm_of_still h2 h3, P.one y d k hk, a'.loc, byOther_of (own.shown y d k hk a' (by rw [ho]; exact h1)) h2 h3, here_of_still h2 h3⟩
  have tabs := P.tabs l m hm q a e hw r hr
  rcases hard with h | h | h
  · obtain ⟨a', h1, h2⟩ := tabs.1 h; exact go a' (.inl ⟨h, h1⟩) h2 (only _ _ h1)
  · rw [P.text l m hm q a e hw r hr] at h; cases h
  · obtain ⟨a', h1, h2⟩ := tabs.2 h; exact go a' (.inr ⟨h, h1⟩) h2 (onlyN _ h1)

/-! ## From the caller to the callee -/
/-- What each place of the callee stands for, by its way: one look at where it leads (`P`), and its way goes on from there. -/
def Form (B : Loan → List Loan) (P : Nat → Nat → List Loan) : Prop := ∀ (l : Loan) (x d : Nat), l.loc = .out x d → B l = (P x d).map fun a => { a.then_ l with w := a.w && l.w }
theorem form_places {c : Cx} {f : Fact} {as_ : List (Nat × Judge.Got)} {via : List Loan} {fn : FunI} : Form (places_ c f as_ via fn) fun x d => ((aheadFrom (whence as_ via x d).2 d (whence as_ via x d).1) c { f := f }).1 := by
  intro l x d e
  obtain ⟨loc, way, w, _, _⟩ := l
  cases e; rfl
theorem Stands.covers {c : Cx} {g : Call} {ρ : Env} {st : St} {first : Nat → Ref → Prop} {l : Loan} {b : List Loan} (h : Stands c g ρ st first l b) : Covers c g ρ st first l b := by
  unfold Stands at h; unfold Covers
  split at h
  · obtain ⟨m, h1, h2, h3⟩ := h; rename_i e; rw [e]; exact ⟨m, h1, h2.names, h3⟩
  · rename_i e; rw [e]; trivial
  · rename_i h1 h2
    split
    · rename_i e; exact absurd e (h1 _ _)
    · trivial
    · exact h
/-- To be looked up in what the judge says of a program: what is put where others see it does not lead to a variable of this function. -/
def StoresNoVar (c : Cx) : Prop := ∀ l m, (l, m) ∈ c.said.stores → (∃ x, l = .var x) ∨ ∀ x, m.loc ≠ .var x

section
variable {c c' : Cx} {g : Call} {k k' : Nat} {ρ : Env} {st : St} {f : Fact} {d : List Nat} {l : List Nat} {vs : List Val} {used : List (Loc × List Loan)} {B : Loan → List Loan} {P : Nat → Nat → List Loan}
local notation "g'" => entryCall c c' g st l vs
local notation "ρ'" => entryEnv st l vs
theorem Enters.hard_old (h : Enters c c' g k ρ st f d k' l vs used B) {o : Nat} (hh : Hard g' o) : o < st.objs.length := by
  have size := h.live.fine.mem.size
  rcases hh with h1 | h1 | h1
  · have := h.live.globals_le; have := h.live.base_le; have h1 : o < g.globs := h1; omega
  · refine Decidable.byContradiction fun lt => ?_
    rw [show ((g').T o).text = false from (entryT_high (size ▸ lt)).1] at h1; cases h1
  · refine Decidable.byContradiction fun lt => ?_
    rw [show ((g').T o).node = false from (entryT_high (size ▸ lt)).2] at h1; cases h1
/-- **Where a place of the callee begins is told by one of ours.** -/
theorem Enters.begins_at (h : Enters c c' g k ρ st f d k' l vs used B) {q : Loan} {b : List Loan} {k0 : Ref} {u : Ty} (e : q.loc = .out x e') (cov : Covers c g ρ st (firstOf l vs) q b) (hf : From g' ρ' (.out x e') k0)
    (hs : Sees (g').S.D ((g').T k0.o).ty k0 u) : k0.o < st.objs.length ∧ ∃ a, Tells g ρ a k0 ∧ ({ a.then_ q with w := a.w && q.w } : Loan) ∈ b := by
  unfold Covers at cov; rw [e] at cov
  obtain ⟨m, rfl, h1, h2⟩ := cov
  rcases hf with hf | ⟨l0, ⟨n, hn, rfl, near⟩, hd, spot, firm⟩
  · obtain ⟨a, ha, ht⟩ := h1 k0 hf
    exact ⟨h.outs_old hf, a, ht, List.mem_map_of_mem ha⟩
  · have old := h.hard_old firm.1
    have hT : (g').T k0.o = g.T k0.o := h.ty_old old
    have near : Ku.Cover.Near g n k0 := by
      obtain ⟨⟨k1, t, r, i1, i2, i3, i4, i5, i6⟩, i7⟩ := near
      refine ⟨⟨k1, t, r, ?_, i2, i3, i4, by rw [hT] at i5; exact i5, i6⟩, i7⟩
      have hT1 : (g').T k1.o = g.T k1.o := by rw [i2]; exact hT
      cases e : n.loc <;> rw [e] at i1
      · exact i1
      · exact i1
      · exact i1
      · unfold Start at i1 ⊢; rw [← hT1]; exact i1
      · unfold Start at i1 ⊢; rw [← hT1]; exact i1
      · exact i1
    have firm := (h.firm old).mp firm
    have spot : Spot g n.loc k0 := by
      cases e : n.loc <;> rw [e] at spot
      · exact spot
      · exact spot
      · exact spot
      · show (g.T k0.o).node = true; rw [← hT]; exact spot
      · show (g.T k0.o).text = true; rw [← hT]; exact spot
      · exact spot
    obtain ⟨a, ha, h3⟩ := h2 n hn
    refine ⟨old, a, ?_, List.mem_map_of_mem ha⟩
    rcases h3 with ⟨h3, h4⟩ | ⟨y, i, h3, h4, h5⟩
    · exact tells_same (tells_of_near near) h3 h4
    · refine tells_out (u := u) ?_ (by rw [hT] at hs; exact hs) h4 (by rw [h3]; exact fun h => h)
      rw [h3]; exact .inr ⟨n.loc, ⟨n, h5, rfl, near⟩, h.own.deep _ _ _ ⟨n, h5, rfl⟩, spot, firm⟩
/-- A place where nothing of a parameter is: what it stands for is itself. -/
theorem Enters.from_still (h : Enters c c' g k ρ st f d k' l vs used B) {l0 : Loc} {k0 : Ref} (nv : ∀ x, l0 ≠ .var x) (no : ∀ x d, l0 ≠ .out x d) (hf : From g' ρ' l0 k0) : k0.o < st.objs.length ∧ From g ρ l0 k0 := by
  have hh : Hard g' k0.o := by
    rcases from_cases hf with ⟨x, e, _⟩ | ⟨x, d, e, _⟩ | ⟨x, d, _, e, _⟩ | ⟨_, h1, _⟩
    · exact absurd e (nv x)
    · exact absurd e (no x d)
    · exact absurd e (no x d)
    · exact h1
  have old := h.hard_old hh
  have hT : (g').T k0.o = g.T k0.o := h.ty_old old
  refine ⟨old, ?_⟩
  cases l0 with
  | var x => exact absurd rfl (nv x)
  | out x d => exact absurd rfl (no x d)
  | glob n => exact hf
  | text => show (g.T k0.o).text = true ∧ _; rw [← hT]; exact hf
  | node => show (g.T k0.o).node = true ∧ Plain g.S.D (g.T k0.o).ty k0; rw [← hT]; exact hf
  | raw => exact hf
/-- **Where the callee puts something, we know by a loan.** -/
theorem Enters.place (h : Enters c c' g k ρ st f d k' l vs used B) {l0 : Loc} {b : List Loan} (cov : Covers c g ρ st (firstOf l vs) { loc := l0 } b) {q : Loan} (e : q.loc = l0) (nv : ∀ x, l0 ≠ .var x)
    (hw : Way g' ρ' q false o way) : o < st.objs.length ∧ ∃ z ∈ b, ∃ q' : Loan, q'.loc = z.loc ∧ Way g ρ q' false o way := by
  obtain ⟨k0, u, r, h1, h2, h3, h4, h5, h6⟩ := id hw
  rw [e] at h1
  by_cases out : ∃ x e', l0 = .out x e'
  · obtain ⟨x, e', rfl⟩ := out
    obtain ⟨old, a, ha, hm⟩ := h.begins_at (q := { loc := .out x e' }) rfl cov h1 (by rw [h2]; exact h5)
    rw [show (g').T o = g.T o from h.ty_old (h2 ▸ old), ← h2] at h5
    have := way_then ha.1 h5 h6 h4
    rw [← h3, h2] at this
    exact ⟨h2 ▸ old, _, hm, { a with way := S.join a.way q.way }, rfl, this⟩
  · obtain ⟨old, h7⟩ := h.from_still nv (fun x d e => out ⟨x, d, e⟩) h1
    have bl : b = [{ loc := l0 }] := by
      unfold Covers at cov
      cases l0 with
      | var x => exact absurd rfl (nv x)
      | out x d => exact absurd ⟨x, d, rfl⟩ out
      | _ => exact cov
    rw [show (g').T o = g.T o from h.ty_old (h2 ▸ old)] at h5
    exact ⟨h2 ▸ old, _, by rw [bl]; exact List.mem_singleton.mpr rfl, q, e, k0, u, r, by rw [e]; exact h7, h2, h3, h4, h5, h6⟩
/-- **What the callee puts there, we know by a loan, too.** -/
theorem Enters.what (h : Enters c c' g k ρ st f d k' l vs used B) (form : Form B P) (pas : Passed c c'.said B) {m : Loan} {b : List Loan} (sub : ∀ a ∈ B m, a ∈ b) (cov : Covers c g ρ st (firstOf l vs) m b)
    (nv : ∀ x, m.loc ≠ .var x) (ht : Tells g' ρ' m r) : r.o < st.objs.length ∧ ∃ m' ∈ b, Tells g ρ m' r := by
  obtain ⟨⟨k0, u, r0, h1, h2, h3, h4, h5, h6⟩, i1, i2⟩ := id ht
  by_cases out : ∃ x e', m.loc = .out x e'
  · obtain ⟨x, e', e⟩ := out
    rw [e] at h1
    have sees : Sees (g').S.D ((g').T k0.o).ty k0 u := by rw [h2]; exact h5
    -- If it goes into an enum, then that is looked up.
    have key : k0.o < st.objs.length ∧ ∃ a, Tells g ρ a k0 ∧ ({ a.then_ m with w := a.w && m.w } : Loan) ∈ b ∧ ∀ n ∈ insides m.way, ¬ Still a.loc ∧ (mineOf g a.loc = false → (a.loc, n) ∈ g.inner) := by
      cases hi : insides m.way with
      | nil => obtain ⟨old, a, ha, hm⟩ := h.begins_at e cov h1 sees; exact ⟨old, a, ha, hm, fun _ h => by cases h⟩
      | cons n0 ns =>
        have inn : ∀ n ∈ insides m.way, (Loc.out x e', n) ∈ c'.said.inner := fun n hn => by have := i2 (by rw [e]; rfl) n hn; rw [e] at this; exact this
        have hn0 := inn n0 (by rw [hi]; exact List.mem_cons_self ..)
        obtain ⟨old, a, ha, hm⟩ := h.begins_at (q := { loc := .out x e' }) rfl (h.uses.inner _ hn0).1.covers h1 sees
        rw [form { loc := .out x e' } x e' rfl] at hm
        obtain ⟨a', ha', eq⟩ := List.mem_map.mp hm
        obtain ⟨el, ew⟩ : a'.loc = a.loc ∧ S.join a'.way [] = S.join a.way [] := by injection eq with e1 e2; exact ⟨e1, e2⟩
        rw [join_nil, join_nil] at ew
        refine ⟨old, a', tells_same ha el ew, sub _ (by rw [form m x e' e]; exact List.mem_map_of_mem ha'), fun n hn => ?_⟩
        have hz : ({ a'.then_ { loc := .out x e' } with w := a'.w && false } : Loan) ∈ B { loc := .out x e' } := by rw [form { loc := .out x e' } x e' rfl]; exact List.mem_map_of_mem ha'
        have h7 := (h.uses.inner _ (inn n (hi ▸ hn))).2 _ hz
        have h8 := pas _ (inn n (hi ▸ hn)) _ hz
        have h7 : (∀ n, a'.loc ≠ .glob n) ∧ a'.loc ≠ .node ∧ a'.loc ≠ .text := h7
        have h8 : mineB c a'.loc = true ∨ (a'.loc, n) ∈ c.said.inner := h8
        refine ⟨fun hs => ?_, fun mine => ?_⟩
        · cases e : a'.loc <;> rw [e] at hs h7 <;> simp [Still] at hs h7
        · rcases h8 with h8 | h8
          · cases e : a'.loc <;> rw [e] at mine h8 <;> simp only [mineB, mineOf] at mine h8 <;> try cases h8
            rw [h.typ.mine] at mine; rw [mine] at h8; cases h8
          · rw [h.typ.inner]; exact h8
    obtain ⟨old, a, ha, hm, hin⟩ := key
    rw [show (g').T r.o = g.T r.o from h.ty_old (h2 ▸ old), ← h2] at h5
    have w := way_then ha.1 h5 h6 h4
    rw [← h3, h2] at w
    refine ⟨h2 ▸ old, _, hm, w, fun hs => ?_, fun mine n hn => ?_⟩
    · refine List.eq_nil_iff_forall_not_mem.mpr fun n hn => ?_
      rcases insides_join hn with hn | hn
      · rw [ha.2.1 hs] at hn; cases hn
      · exact (hin n hn).1 hs
    · rcases insides_join hn with hn | hn
      · exact ha.2.2 mine n hn
      · exact (hin n hn).2 mine
  · obtain ⟨old, h7⟩ := h.from_still nv (fun x d e => out ⟨x, d, e⟩) h1
    have bl : b = [m] := by
      unfold Covers at cov
      cases e : m.loc with
      | var x => exact absurd e (nv x)
      | out x d => exact absurd ⟨x, d, e⟩ out
      | _ => rw [e] at cov; exact cov
    rw [show (g').T r.o = g.T r.o from h.ty_old (h2 ▸ old)] at h5
    have still : mineOf g m.loc = false → mineOf g' m.loc = false := fun _ => by cases e : m.loc <;> first | rfl | exact absurd e (nv _)
    refine ⟨h2 ▸ old, m, by rw [bl]; exact List.mem_singleton.mpr rfl, ⟨k0, u, r0, h7, h2, h3, h4, h5, h6⟩, i1, fun _ n hn => ?_⟩
    have hs : Still m.loc := by cases e : m.loc <;> rw [e] at h1 <;> first | trivial | exact absurd e (nv _) | exact absurd ⟨_, _, e⟩ out | exact h1.elim
    rw [i1 hs] at hn; cases hn
/-- **Who is called gets the promise that it needs for what it puts somewhere.** -/
theorem Enters.puts (h : Enters c c' g k ρ st f d k' l vs used B) (cl : Clear c g) (pu : Puts c g ρ) (solo : ∀ x o, ρ.lookup x = some o → g.mine x = true) (flat : Flat c') (form : Form B P)
    (pas : Passed c c'.said B) (wro : Wrote c c'.said B) (sto : StoredTold c g ρ st c'.said (firstOf l vs) B) (far : ∀ l x d, l.loc = .out x d → FarL (B l)) (no : StoresNoVar c') : Puts c' g' ρ' := by
  have vars := not_hard h.typ h.live solo
  have size := h.live.fine.mem.size
  have gl : g.globs ≤ st.objs.length := by have := h.live.globals_le; have := h.live.base_le; omega
  have names := entry_names h.gives.nodup h.gives.size (st := st)
  -- Its own variables are new.
  have mine : ∀ {x : Nat} {q : Loan} {b : Bool} {o : Nat} {way : List Sel}, q.loc = .var x → Way g' ρ' q b o way → ¬ o < st.objs.length := by
    intro x q b o way e ⟨k0, _, _, h1, h2, _⟩ lt
    rw [e] at h1
    obtain ⟨j, _, h3⟩ := names.2.2 x _ h1.1
    omega
  -- What is put there and where, here.
  have here : ∀ {l0 : Loc} {m : Loan}, (l0, m) ∈ c'.said.stores → (∀ x, l0 ≠ .var x) → ∀ {r}, Tells g' ρ' m r → r.o < st.objs.length ∧ ∃ m', Tells g ρ m' r ∧
      (∀ {q : Loan} {o : Nat} {way : List Sel}, q.loc = l0 → Way g' ρ' q false o way → o < st.objs.length ∧ ∃ q' : Loan, Way g ρ q' false o way ∧ q'.loc ≠ .text ∧ KeptW c q' m') ∧
      ∀ a ∈ B { loc := l0 }, KeptW c a m' := by
    intro l0 m hm nv r hr
    obtain ⟨bl, bm, s1, s2, s3, s4, s5⟩ := sto _ hm
    obtain ⟨old, m', hm', t⟩ := h.what form pas s2 s4 ((no _ _ hm).resolve_left fun ⟨x, e⟩ => nv x e) hr
    refine ⟨old, m', t, fun {q o way} e hw => ?_, fun a ha => (s5 a (s1 a ha)).2 m' hm'⟩
    obtain ⟨lt, z, hz, q', e', w⟩ := h.place s3 e nv hw
    have := s5 z hz
    exact ⟨lt, q', w, by rw [e']; exact this.1, by have := this.2 m' hm'; unfold KeptW at this ⊢; rw [e']; exact this⟩
  have list : ∀ {q : Loan}, Listed c' q → (∃ x e', q.loc = .out x e') → ∃ es, (q.loc, (if c'.exact q.loc = true then q.way else []), es) ∈ c'.said.writes := by
    rintro q hq ⟨x, e', e⟩
    rcases hq with ⟨es, hq | hq | hq | hq⟩ | hq | hq
    · unfold Hit.of at hq; split at hq <;> cases hq
    · rw [e] at hq; cases hq
    · rw [e, h.clo] at hq; cases hq
    · exact ⟨_, hq⟩
    · rw [e] at hq; cases hq
    · rw [e] at hq; cases hq
  refine ⟨fun _ _ h => h, fun q a hq e _ hw => have ⟨es, h1⟩ := list hq e; ⟨_, h1, rfl, q, ρ', rfl, fun e => by simp [e], hw⟩, fun x e m hm r hr => .inr (here hm (fun _ e => by cases e) hr).1, fun l0 m hm q a e hw r hr => ?_, fun l0 m hm q o way e hq hw y d k0 hot hk ho hov ne r hr => ?_, fun l0 m hm q a e hw r hr => ?_, fun y d k0 hk => ?_⟩
  · by_cases nv : ∀ x, l0 ≠ .var x
    · obtain ⟨_, m', t, pl, _⟩ := here hm nv hr
      obtain ⟨lt, q', w, nt, kept⟩ := pl e hw
      rw [h.ty_old lt]
      obtain ⟨k1, _, _, h1, h2, _⟩ := id w
      unfold KeptW at kept
      cases e1 : q'.loc with
      | var x => rw [e1] at h1; cases ht : (g.T a.o).text with | false => rfl | true => exact absurd (.inr (.inl (h2 ▸ ht))) (vars x _ h1.1)
      | glob n => rw [e1] at h1; rw [← h2]; exact (h.own.kinds _ (h1.1 ▸ h1.2.1)).2
      | node => rw [e1] at h1; cases ht : (g.T a.o).text with | false => rfl | true => have := h.own.text _ ht; rw [← h2, h1.1] at this; cases this
      | text => exact absurd e1 nt
      | raw => rw [e1] at h1; exact h1.elim
      | out x i => rw [e1] at kept; obtain ⟨w', hs⟩ := kept; exact pu.text _ _ hs q' a e1 w r (tells_same t rfl rfl)
    · have ⟨x, e1⟩ : ∃ x, l0 = .var x := Classical.byContradiction fun h => nv fun x e => h ⟨x, e⟩
      have := mine (e.trans e1) hw
      exact (entryT_high (size ▸ this)).1
  · refine Classical.byContradiction fun hh => ?_
    have old := h.outs_old hk
    rw [ho] at old
    have nv : ∀ x, l0 ≠ .var x := fun x e1 => by obtain ⟨_, _, _, hw, _⟩ := hw; obtain ⟨k1, _, _, h1, h2, _⟩ := hw; rw [e, e1] at h1; obtain ⟨j, _, h3⟩ := names.2.2 x _ h1.1; omega
    have out : ∃ x e', l0 = .out x e' := by
      obtain ⟨_, _, _, hw, _⟩ := hw; obtain ⟨k1, _, _, h1, h2, _⟩ := hw
      rw [e] at h1
      rcases from_cases h1 with ⟨x, e1, _⟩ | ⟨x, i, e1, _⟩ | ⟨x, i, _, e1, _⟩ | ⟨_, h1, _⟩
      · exact absurd e1 (nv x)
      · exact ⟨x, i, e1⟩
      · exact ⟨x, i, e1⟩
      · exact absurd (h2 ▸ h1) hh
    obtain ⟨x, e', e1⟩ := out
    obtain ⟨es, hq⟩ := list hq ⟨x, e', e.trans e1⟩
    obtain ⟨_, z, hz, reach⟩ := h.writes flat _ hq q ρ' o way rfl (fun h => by simp [h]) ⟨x, e', e.trans e1⟩ hh hw
    have hgh : ¬ Hard g k0.o := fun h1 => hh ((h.hard old).mpr (ho ▸ h1))
    obtain ⟨y', hu1, hy, ht, hoty⟩ := h.looks hot hk
    have nocl := ((h.uses.apart _ hq).2 _ hu1 z hz y' hy).1 (fun h => ne (e ▸ h.symm))
    have told := wro _ hq z hz
    have nofar : ∀ {z : Loan} {o : Nat} {way : List Sel}, Reaches g ρ z o way → ¬ Hard g o → ¬ Still z.loc := by
      intro z o way ⟨_, _, _, ⟨k1, _, _, h1, h2, _⟩, _⟩ hn hs
      cases e : z.loc <;> rw [e] at hs h1 <;> try exact hs
      · exact hn (.inl (h2 ▸ h1.1 ▸ h1.2.1))
      · exact hn (.inr (.inr (h2 ▸ h1.1)))
      · exact hn (.inr (.inl (h2 ▸ h1.1)))
    have zs := nofar reach (ho ▸ hgh)
    have hov' : Over way k0.way := hov
    by_cases el : z.loc = y'.loc
    · have zf : z.far = false := by
        cases zf : z.far with | false => rfl | true => exact absurd (far { loc := q.loc, way := if c'.exact q.loc = true then q.way else [], w := true } _ _ (e.trans e1) z hz zf) zs
      have yf : y'.far = false := by
        cases e : y'.far with | false => rfl | true => exact absurd (far _ _ _ rfl y' hy e) (el ▸ zs)
      have hm : (!(c.exact z.loc) || meets z.way y'.way) = true := by
        cases ex : c.exact z.loc with
        | false => rfl
        | true =>
          obtain ⟨b, w0, rest, ⟨k1, t, ra, h1, h2, h3, h4, h5, h6⟩, h7, _⟩ := reach
          obtain ⟨⟨k2, t', r2, i1, i2, i3, i4, i5, i6⟩, _, _⟩ := ht
          obtain ⟨_, j2, _⟩ := exact_from cl ex h1 (el ▸ i1) (h2 ▸ ho ▸ hgh) (i2 ▸ hgh)
          refine meets_over (over_app (p := k1.way) ?_) i6 h6
          rw [← h3]; rw [j2, ← i3]; rw [h7] at hov; exact over_cut hov
      have own : (∃ x, z.loc = .var x) ∨ (∃ x d, z.loc = .out x d) ∨ ∃ n, z.loc = .glob n := by
        cases e : z.loc with
        | var x => exact .inl ⟨x, rfl⟩
        | out x d => exact .inr (.inl ⟨x, d, rfl⟩)
        | glob n => exact .inr (.inr ⟨n, rfl⟩)
        | raw => obtain ⟨_, _, _, ⟨_, _, _, h1, _⟩, _⟩ := reach; rw [e] at h1; exact h1.elim
        | _ => rw [e] at zs; exact absurd trivial zs
      have : clash c c'.said es (.out y d) z y' = true := by
        rw [el] at own hm
        unfold clash; dsimp only; rw [zf, yf, el, hm]
        rcases own with ⟨x, e⟩ | ⟨x, d, e⟩ | ⟨n, e⟩ <;> rw [e] <;> simp
      rw [this] at nocl; cases nocl
    · obtain ⟨⟨v', i', g0⟩, v, i, g1⟩ := h.two solo reach ht ho hgh el
      obtain ⟨_, m', t, _, keep⟩ := here hm nv hr
      have kept : ∃ w', (z.loc, { m' with w := w' }) ∈ c.said.stores := by
        -- The same place, looked up without its way.
        rw [form { loc := q.loc, way := if c'.exact q.loc = true then q.way else [], w := true } x e' (e.trans e1)] at hz
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
        have := keep _ (by rw [form { loc := l0 } x e' e1]; exact List.mem_map_of_mem ha)
        unfold KeptW at this
        rw [show ({ a.then_ { loc := l0 } with w := a.w && ({ loc := l0 } : Loan).w } : Loan).loc = a.loc from rfl, show a.loc = .out v' i' from g0] at this
        rw [g0]; exact this
      obtain ⟨w', kept⟩ := kept
      obtain ⟨⟨k2, t2, r2, i1, i2, i3, _⟩, _⟩ := id ht
      have hk2 : g.outs v i k2 := by
        rcases from_cases i1 with ⟨_, e, _⟩ | ⟨_, _, e, i⟩ | ⟨_, _, _, _, _, i⟩ | ⟨_, i, _⟩
        · rw [g1] at e; cases e
        · rw [g1] at e; cases e; exact i
        · exact absurd (i2 ▸ i.1) hgh
        · exact absurd (i2 ▸ i) hgh
      exact hgh (ho ▸ pu.apart _ _ kept z o way rfl (.inl ⟨_, told⟩) reach v i k2 (g1 ▸ hoty) hk2 (i2.trans ho) (over_comm (over_cut (i3 ▸ over_comm hov))) (fun e => el (e.trans g1.symm)) r (tells_same t rfl rfl))
  · by_cases nv : ∀ x, l0 ≠ .var x
    · obtain ⟨old, m', t, pl, _⟩ := here hm nv hr
      obtain ⟨lt, q', w, nt, kept⟩ := pl e hw
      have back : ∀ {L : List Loan}, (∀ n ∈ L, Still n.loc) → (∃ l' ∈ L, Tells g ρ l' r) → ∃ l' ∈ L, Tells g' ρ' l' r := by
        rintro L hL ⟨l', h1, h2⟩; exact ⟨l', h1, h.tells_still h2 (hL l' h1) old⟩
      have all : (a.o < g.globs → ∃ l' ∈ (c.t.globs.getD a.o {}).loans, Tells g ρ l' r) ∧ ((g.T a.o).node = true → ∃ l' ∈ c.t.nodes.loans, Tells g ρ l' r) := by
        obtain ⟨k1, _, _, h1, h2, _⟩ := id w
        unfold KeptW at kept
        cases e1 : q'.loc with
        | var x => rw [e1] at h1; exact ⟨fun hg => absurd (.inl (h2 ▸ hg)) (vars x _ h1.1), fun hn => absurd (.inr (.inr (h2 ▸ hn))) (vars x _ h1.1)⟩
        | glob n =>
          rw [e1] at h1 kept
          rcases kept with ⟨w', hs⟩ | ⟨w', hs⟩
          · exact pu.tabs _ _ hs q' a e1 w r (tells_same t rfl rfl)
          · have en : a.o = n := h2.symm.trans h1.1
            exact ⟨fun _ => ⟨{ m' with w := w' }, by rw [en]; exact hs, tells_same t rfl rfl⟩, fun hn => by rw [(h.own.kinds _ (en ▸ h1.2.1)).1] at hn; cases hn⟩
        | node =>
          rw [e1] at h1 kept
          rcases kept with ⟨w', hs⟩ | ⟨w', hs⟩
          · exact pu.tabs _ _ hs q' a e1 w r (tells_same t rfl rfl)
          · exact ⟨fun hg => (by have := (h.own.kinds _ hg).1; rw [← h2, h1.1] at this; cases this), fun _ => ⟨{ m' with w := w' }, hs, tells_same t rfl rfl⟩⟩
        | text => exact absurd e1 nt
        | raw => rw [e1] at h1; exact h1.elim
        | out x i => rw [e1] at kept; obtain ⟨w', hs⟩ := kept; exact pu.tabs _ _ hs q' a e1 w r (tells_same t rfl rfl)
      rw [h.ty_old lt, h.t]
      exact ⟨fun hg => back (fun n hn => h.tab.only _ n hn) (all.1 hg), fun hn => back (fun n hn => h.tab.onlyN n hn) (all.2 hn)⟩
    · have ⟨x, e1⟩ : ∃ x, l0 = .var x := Classical.byContradiction fun h => nv fun x e => h ⟨x, e⟩
      have new := mine (e.trans e1) hw
      refine ⟨fun hg => absurd (Nat.lt_of_lt_of_le hg gl) new, fun hn => ?_⟩
      rw [show ((g').T a.o).node = false from (entryT_high (size ▸ new)).2] at hn; cases hn
  · match d with
    | 0 => exact hk.elim
    | _ + 1 => omega
#print axioms Puts.rely
#print axioms Enters.puts
end
end Ku.G
