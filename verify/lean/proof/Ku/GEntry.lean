import Ku.GThere
/-! # G 8: where a function begins

What F asks for before the first event of a function that is called directly, or by a function value, and has no variables of others: from what the
judge has looked up at the call (`Uses`) and from what is known of the caller. Two fields are left to others: `marks` (H) and the numbers (`given`). -/
namespace Ku.G
open Ku.Base Ku.Judge Ku.Cover Ku.Event Ku.Event.Revised
set_option autoImplicit true

/-- Where the value leads that a parameter gets. -/
def firstOf (l : List Nat) (vs : List Val) (x : Nat) (r : Ref) : Prop := ∃ (j : Nat) (v : Val), l[j]? = some x ∧ vs[j]? = some v ∧ r ∈ refs v
/-- The names that it has. -/
def entryEnv (st : St) (l : List Nat) (vs : List Val) : Env := (params l vs { st with asked := none } []).2
def entryBase (c c' : Cx) (g : Call) (st : St) (l : List Nat) (vs : List Val) : Call where
  start := st.objs.length
  globs := g.globs
  outs := outsAt st (firstOf l vs)
  near := nearAt c g st (firstOf l vs)
  mine := fun x => c'.f.mine.getD x true
  -- where that leads that it gives back or puts somewhere is good, too
  hot := fun l => Seen c' l ∨ l ∈ c'.said.uses
  asks := fun n => n ∈ c'.said.needs
  inner := c'.said.inner
  S := g.S
  T := entryT g.T l fun x => c'.f.types.getD x .void
/-- Somebody else may have led to it: a global variable, a text, a node. -/
def Hard (g : Call) (o : Nat) : Prop := o < g.globs ∨ (g.T o).text = true ∨ (g.T o).node = true
theorem firm_hard (h : Firm g k) : Hard g k.o := h.1
/-- None of the writes that it tells makes something else of what this reference goes through. -/
def Spared (c' : Cx) (g : Call) (r : Ref) : Prop := ∀ p ∈ c'.said.writes, ∀ (q : Loan) (ρ0 : Env) (o : Nat) (way : List Sel) (tw : Ty), q.loc = p.1 → (c'.exact q.loc = true → q.way = p.2.1) →
  (∃ b w0 rest, Way g ρ0 q b o w0 ∧ way = w0 ++ rest ∧ (b = true → ∃ i r, rest = .idx i :: r)) → r.o = o →
  ∀ e, Ext r e → ∀ k1 rb, Und way (r.way ++ e) rb → r.way ++ e = k1 ++ rb → tyAt g.S.D (g.T r.o).ty k1 = some tw → ∀ m ∈ marksOf g.S.D tw rb, m ∉ p.2.2
/-- **What a call of the function is to begin with.** What the caller is promised is what the summary says: nothing that could not be so is asked for. -/
def entryCall (c c' : Cx) (g : Call) (st : St) (l : List Nat) (vs : List Val) : Call :=
  { entryBase c c' g st l vs with
    began := st.objs
    hit := fun o _ => Hard (entryBase c c' g st l vs) o ∨ ∃ p ∈ c'.said.writes, ∃ x d k, p.1 = .out x d ∧ outsAt st (firstOf l vs) x d k ∧ k.o = o
    wrote := fun l0 o w => ∃ p ∈ c'.said.writes, p.1 = l0 ∧ ∃ (q : Loan) (ρ0 : Env), q.loc = p.1 ∧ (c'.exact q.loc = true → q.way = p.2.1) ∧ ∃ b w0 rest, Way (entryBase c c' g st l vs) ρ0 q b o w0 ∧ w = w0 ++ rest ∧ (b = true → ∃ i r, rest = .idx i :: r)
    puts := fun l m => (l, m) ∈ c'.said.stores
    safe := fun r => r.o < st.objs.length ∧ ¬ Hard g r.o ∧ RefT g.S g.T r ∧ Leads st r ∧ Spared c' (entryBase c c' g st l vs) r }
/-- One who is called, seen from the call. `c'`: the judge at the callee. -/
structure Enters (c c' : Cx) (g : Call) (k : Nat) (ρ : Env) (st : St) (f : Fact) (d : List Nat) (k' : Nat) (l : List Nat) (vs : List Val) (used : List (Loc × List Loan)) (B : Loan → List Loan) : Prop where
  typ : TypCore c g ρ st
  tab : Tab c g ρ st
  cov : Cov g ρ st f
  late : Renewed c g ρ st f
  own : Own c g ρ
  live : Live g.S g k ρ st d
  glob : g.globs = g.S.globs
  D : c'.D = c.D
  t : c'.t = c.t
  params : c'.f.params = l
  caught : c'.f.caught = []
  mine : ∀ x ∈ l, c'.f.mine.getD x true = true
  types : ∀ x, g.S.ty k' x = c'.f.types.getD x .void
  room : ∀ x ∈ l, x < c'.f.types.size
  clo : ∀ x y, cloB c' (.out x y) = false
  gives : Gives g.S g.T l (fun x => c'.f.types.getD x .void) vs
  good : ∀ v ∈ vs, ∀ r ∈ refs v, ∃ a : Loan, Tells g ρ a r ∧ (g.hot a.loc ∨ Firm g r → There st r)
  codes : ∀ (j x : Nat) (v : Val), l[j]? = some x → vs[j]? = some v → ∀ p ∈ codesOf v, p.1 ∈ ((c.t.gets.getD c'.me []).lookup x).getD [] ∧ p.2 = []
  junk : ∀ (j x : Nat) (v : Val), l[j]? = some x → vs[j]? = some v → ((c'.f.types.getD x .void).int = true ∨ c'.f.types.getD x .void = .bool) → v ≠ .junk
  uses : Uses c g ρ st f c'.f c'.said (firstOf l vs) used B

section
variable {c c' : Cx} {g : Call} {k k' : Nat} {ρ : Env} {st : St} {f : Fact} {d : List Nat} {l : List Nat} {vs : List Val} {used : List (Loc × List Loan)} {B : Loan → List Loan}
local notation "g'" => entryCall c c' g st l vs
local notation "ρ'" => entryEnv st l vs
local notation "st'" => entrySt st vs

theorem Enters.old {o : Nat} {b : Obj} (h : Enters c c' g k ρ st f d k' l vs used B) (ho : st.objs[o]? = some b) (hr : r ∈ refs b.val) : r.o < st.objs.length := by
  rw [h.live.fine.mem.size]
  rcases h.typ.typed.fits o b ho with e | e
  · rw [e] at hr; simp [refs] at hr
  · exact fits_refs_bounds e hr
theorem Enters.first_old (h : Enters c c' g k ρ st f d k' l vs used B) (hr : firstOf l vs x r) : r.o < st.objs.length := by
  obtain ⟨j, v, h1, h2, h3⟩ := hr
  rw [h.live.fine.mem.size]; exact fits_refs_bounds (h.gives.fits j x v h1 h2).1 h3
theorem Enters.next_old (h : Enters c c' g k ρ st f d k' l vs used B) (hn : Next st q r) : r.o < st.objs.length := by
  obtain ⟨b, u, ho, _, hu, hr⟩ := hn; exact h.old ho (refs_of hu r hr)
theorem Enters.outs_old (h : Enters c c' g k ρ st f d k' l vs used B) (hr : outsAt st (firstOf l vs) x e r) : r.o < st.objs.length := by
  match e with
  | 0 => exact hr.elim
  | 1 => exact h.first_old hr
  | 2 => obtain ⟨_, _, h1⟩ := hr; exact h.next_old h1
  | 3 => cases hr with
    | here h1 => obtain ⟨_, _, h1⟩ := h1; exact h.next_old h1
    | on _ h1 => exact h.next_old h1
  | _ + 4 => exact hr.elim
theorem outs_next (hr : outsAt st first x e q) (hn : Next st q r) : outsAt st first x (min (e + 1) 3) r := by
  match e with
  | 0 => exact hr.elim
  | 1 => exact ⟨q, hr, hn⟩
  | 2 => exact .here ⟨q, hr, hn⟩
  | 3 => exact .on hr hn
  | _ + 4 => exact hr.elim
/-- It is an object from before, as it was. -/
theorem Enters.ty_old {o : Nat} (h : Enters c c' g k ρ st f d k' l vs used B) (ho : o < st.objs.length) : (g').T o = g.T o := entryT_le.2 o (h.live.fine.mem.size ▸ ho)
theorem Enters.firm (h : Enters c c' g k ρ st f d k' l vs used B) (ho : r.o < st.objs.length) : Firm g' r ↔ Firm g r := by
  unfold Firm; rw [h.ty_old ho]; exact Iff.rfl

/-- What is used is looked up at the call. -/
theorem Enters.hot_uses (h : Enters c c' g k ρ st f d k' l vs used B) {l0 : Loc} (nv : ∀ x, l0 ≠ .var x) (hs : (g').hot l0) : l0 ∈ c'.said.uses := by
  rcases hs with (h1 | h1 | h1) | h1
  · cases l0 <;> first | exact absurd rfl (nv _) | cases h1
  · cases l0 <;> first | (rw [h.clo] at h1; cases h1; done) | cases h1
  · exact List.mem_append_left _ h1
  · exact h1
/-- What this function looks at behind its parameters is there. -/
theorem Enters.touched (h : Enters c c' g k ρ st f d k' l vs used B) (hs : (g').hot (.out x e)) :
    ∃ m : List Loan, Told g ρ st (outsAt st (firstOf l vs) x e) m ∧ (∀ l', nearAt c g st (firstOf l vs) x e l' → Hits g m l') ∧ ∀ a ∈ m, Seen c a.loc ∧ Whole' f a.loc ∧ Ready c f a.loc := by
  obtain ⟨hb, m, e0, h2, h3⟩ := h.uses.touch _ (h.hot_uses (fun _ e => by cases e) hs)
  rw [e0] at hb
  refine ⟨m, h2, h3, fun a ha => ?_⟩
  have := h.uses.seen _ hb _ (List.mem_map_of_mem ha)
  exact ⟨this.1.1, this.1.2, this.2 fun n e => by cases e⟩
theorem Enters.glob_seen (h : Enters c c' g k ρ st f d k' l vs used B) (hs : (g').hot (.glob n)) : Seen c (.glob n) := by
  obtain ⟨hb, e⟩ := h.uses.touch _ (h.hot_uses (fun _ e => by cases e) hs)
  have e : B { loc := .glob n, w := true } = [{ loc := .glob n, w := true }] := e
  exact (h.uses.seen _ hb { loc := .glob n, w := true } (by rw [e]; exact List.mem_singleton.mpr rfl)).1.1
theorem Enters.there (h : Enters c c' g k ρ st f d k' l vs used B) (hs : (g').hot (.out x e)) (hr : outsAt st (firstOf l vs) x e r) : There st r := by
  obtain ⟨m, h1, _, h3⟩ := h.touched hs
  obtain ⟨a, ha, _, h4⟩ := h1 r hr
  exact h4 (.inl (h.typ.hot _ (h3 a ha).1))
/-- And one reference further, if it is a place where nobody puts anything else. -/
theorem Enters.there_next (h : Enters c c' g k ρ st f d k' l vs used B) (hs : (g').hot (.out x e)) (hr : outsAt st (firstOf l vs) x e q) (hn : Next st q r) (hf : Firm g r) : There st r := by
  obtain ⟨m, h1, _, h3⟩ := h.touched hs
  obtain ⟨a, ha, h4, _⟩ := h1 q hr
  obtain ⟨h5, h6, h7⟩ := h3 a ha
  exact next_there h.typ h.tab h.cov h.late h4 (h.there hs hr) hn h5 h6 h7 hf
/-- What lies there when the function begins, and leads somewhere, is what a parameter got, or was there before. -/
theorem Enters.lies {l0 : Loc} {v : Val} {r : Ref} (h : Enters c c' g k ρ st f d k' l vs used B) (hl : Lies g' ρ' st' l0 v) (hr : r ∈ refs v) :
    (∃ x, l0 = .var x ∧ x ∈ l ∧ firstOf l vs x r) ∨ (∃ x e q, l0 = .out x e ∧ outsAt st (firstOf l vs) x e q ∧ Next st q r) ∨
      (∃ n, l0 = .glob n ∧ n < g.globs ∧ Lies g ρ st (.glob n) v) ∨ (l0 = .node ∧ Lies g ρ st .node v) := by
  have size := h.live.fine.mem.size
  cases l0 with
  | var x =>
    obtain ⟨o, b, ho, hb, _, rfl⟩ := hl
    obtain ⟨j, hj, rfl⟩ := (entry_names h.gives.nodup h.gives.size (st := st)).2.2 x o ho
    rcases entry_obj hb with ⟨lt, _⟩ | ⟨j', v, e, hv, rfl⟩
    · omega
    · have : j' = j := by omega
      subst this
      exact .inl ⟨x, rfl, List.mem_of_getElem? hj, j', v, hj, hv, hr⟩
  | out x e =>
    obtain ⟨q, b, ho, hb, hl, hv⟩ := hl
    rw [entry_old (h.outs_old ho)] at hb
    exact .inr (.inl ⟨x, e, q, rfl, ho, b, v, hb, hl, hv, hr⟩)
  | glob n =>
    obtain ⟨o, b, ho, hb, hl, rfl⟩ := hl
    have hn : n < g.globs := ho.2
    have e : o = n := ho.1
    subst e
    have lt : o < st.objs.length := by have := h.live.globals_le; have := h.live.base_le; omega
    rw [entry_old lt] at hb
    exact .inr (.inr (.inl ⟨o, rfl, hn, o, b, ⟨rfl, hn⟩, hb, hl, rfl⟩))
  | node =>
    obtain ⟨o, b, ⟨b', h1, h2⟩, hb, hl, rfl⟩ := hl
    have h3 := entry_arena h1 h2
    have lt := (List.getElem?_eq_some_iff.mp h3).1
    rw [entry_old lt] at hb
    exact .inr (.inr (.inr ⟨rfl, o, b, ⟨b', h3, h2⟩, hb, hl, rfl⟩))
  | text =>
    obtain ⟨o, b, ho, hb, hl, rfl⟩ := hl
    exfalso
    have ho : ((entryT g.T l fun x => c'.f.types.getD x .void) o).text = true := ho
    have typed := entry_typed size h.typ.typed h.gives
    rcases typed.fits o b hb with e | e
    · rw [e] at hr; simp [refs] at hr
    · obtain ⟨_, h9⟩ := typed.text o b hb ho; rw [h9] at e; rw [text_refs e] at hr; simp at hr
  | raw => obtain ⟨_, _, ho, _⟩ := hl; exact ho.elim
theorem Enters.lies_old {l0 : Loc} {v : Val} {r : Ref} (h : Enters c c' g k ρ st f d k' l vs used B) (hl : Lies g' ρ' st' l0 v) (hr : r ∈ refs v) : r.o < st.objs.length := by
  rcases h.lies hl hr with ⟨_, _, _, h1⟩ | ⟨_, _, _, _, _, h1⟩ | ⟨_, _, _, o, b, _, h1, _, rfl⟩ | ⟨_, o, b, _, h1, _, rfl⟩
  · exact h.first_old h1
  · exact h.next_old h1
  · exact h.old h1 hr
  · exact h.old h1 hr
/-- Global variables, nodes and texts are the same for every function. -/
theorem Enters.tells_still {a : Loan} {r : Ref} (h : Enters c c' g k ρ st f d k' l vs used B) (ht : Tells g ρ a r) (hs : Still a.loc) (ho : r.o < st.objs.length) : Tells g' ρ' a r := by
  obtain ⟨⟨q, t, r0, h1, h2, h3, h4, h5, h6⟩, h7, _⟩ := ht
  have hq : (g').T q.o = g.T q.o := h.ty_old (h2 ▸ ho)
  refine ⟨⟨q, t, r0, ?_, h2, h3, h4, ?_, h6⟩, h7, fun _ m hm => by rw [h7 hs] at hm; cases hm⟩
  · cases e : a.loc <;> rw [e] at h1 hs
    · exact hs.elim
    · exact h1
    · exact hs.elim
    · exact ⟨by rw [hq]; exact h1.1, by rw [hq]; exact h1.2⟩
    · exact ⟨by rw [hq]; exact h1.1, h1.2⟩
    · exact hs.elim
  · rw [show (g').T r.o = g.T r.o from h.ty_old ho]; exact h5
theorem Enters.sees {l0 : Loc} {v : Val} {r : Ref} (h : Enters c c' g k ρ st f d k' l vs used B) (hl : Lies g' ρ' st' l0 v) (hr : r ∈ refs v) : ∃ u, Sees (g').S.D ((g').T r.o).ty r u := by
  have typed := entry_typed (ty := fun x => c'.f.types.getD x .void) h.live.fine.mem.size h.typ.typed h.gives
  have : ∃ (o : Nat) (b : Obj), (st').objs[o]? = some b ∧ r ∈ refs b.val := by
    cases l0 with
    | out x e => obtain ⟨q, b, _, hb, _, hv⟩ := hl; exact ⟨_, b, hb, refs_of hv r hr⟩
    | _ => obtain ⟨o, b, _, hb, _, rfl⟩ := hl; exact ⟨o, b, hb, hr⟩
  obtain ⟨o, b, hb, hr⟩ := this
  rcases typed.fits o b hb with e | e
  · rw [e] at hr; simp [refs] at hr
  · exact refs_sees e hr
/-- **What the judge knows where the function begins is so.** `marks`: of marks that parameters hold or lead to (H). `nums`: what the table says of numbers. -/
theorem Enters.cov' (h : Enters c c' g k ρ st f d k' l vs used B)
    (marks : ∀ l0 n v i a s, l0.mark = some n → Lies g' ρ' st' l0 v → .mark i a s ∈ v.owned → ∃ m ∈ (begins c').marks, m.var = n ∧ Mark' g' ρ' st' m a s)
    (nums : ∃ ν, numOf ρ' st' ν ∧ Num.Holds (begins c').nums ν) (last : (begins c').last = []) : Cov g' ρ' st' (begins c') := by
  have b := begins_starts c'
  rw [h.caught, List.append_nil, h.params] at b
  obtain ⟨r1, r2, r3, _, r5, r6, r7, r8⟩ := b.rest
  have names := entry_names h.gives.nodup h.gives.size (st := st)
  have size := h.live.fine.mem.size
  have slot : ∀ {x o}, (ρ').lookup x = some o → ∃ (j : Nat) (v : Val), l[j]? = some x ∧ vs[j]? = some v ∧ o = st.objs.length + j ∧ (st').objs[o]? = some { val := v } := by
    intro x o ho
    obtain ⟨j, hj, rfl⟩ := names.2.2 x o ho
    have lt : j < vs.length := by rw [h.gives.size]; exact (List.getElem?_eq_some_iff.mp hj).1
    exact ⟨j, _, hj, List.getElem?_eq_getElem lt, rfl, entry_new (List.getElem?_eq_getElem lt)⟩
  have node_old : ∀ {l0 v r}, Lies g' ρ' st' l0 v → r ∈ refs v → ¬ st.objs.length ≤ r.o := fun hl hr => Nat.not_le.mpr (h.lies_old hl hr)
  refine ⟨fun x o ho => ?_, fun x hx => ?_, fun x o b' ho hb _ => ?_, fun x e v hot hl r hr => ?_, marks, ⟨_, b.start, rfl, fun l0 v _ _ hl r hr _ hs => absurd hs (node_old hl hr), fun l0 x v _ _ hs => (by cases hs)⟩,
    fun l0 v a _ _ hl r hr ho => absurd ho.1 (node_old hl hr), fun x l0 hx => (by rw [r2] at hx; cases hx), fun l0 v n hl0 hl hot _ r hr _ => ?_, nums, .inl last, by rw [r8]; trivial,
    ⟨fun o b0 e _ e1 => ⟨b0, (entry_old (List.getElem?_eq_some_iff.mp e).1).trans e, e1, rfl, id, fun _ => rfl, fun _ _ => .inl⟩, fun r ⟨e1, e2, _, e4, _⟩ => ⟨e1, trivial, ?_, ?_⟩, Nat.le_refl _⟩⟩
  rotate_right 2
  · rw [h.ty_old e1]; cases e : (g.T r.o).node
    · rfl
    · exact absurd (.inr (.inr e)) e2
  · obtain ⟨v, h1, h2⟩ := e4
    exact ⟨v, by simp only [St.read, St.obj] at h1 ⊢; rw [entry_old e1]; exact h1, h2⟩
  · obtain ⟨j, v, hj, _⟩ := slot ho
    rw [b.size]; exact h.room x (List.mem_of_getElem? hj)
  · rw [b.vs] at hx
    split at hx
    · rename_i hx'
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hx'.1
      obtain ⟨_, v, _, _, _, hb⟩ := slot (names.2.1 j x hj)
      exact ⟨_, _, names.2.1 j x hj, hb, rfl⟩
    · cases hx
  · obtain ⟨j, v, hj, hv, rfl, hb'⟩ := slot ho
    rw [hb] at hb'; cases hb'
    have hx := List.mem_of_getElem? hj
    obtain ⟨hf, hn⟩ := h.gives.fits j x v hj hv
    rw [b.vs, ite_eq_left ⟨hx, h.room x hx⟩]
    have hl : Lies g' ρ' st' (.var x) v := ⟨_, _, ho, hb, rfl, rfl⟩
    have tell : ∀ r ∈ refs v, ∃ a ∈ (startVF c' x).loans, Tells g' ρ' a r ∧ ((g').hot a.loc ∨ Firm g' r → There (st') r) := by
      intro r hr
      have old := h.lies_old hl hr
      have first : firstOf l vs x r := ⟨j, v, hj, hv, hr⟩
      obtain ⟨u, hu⟩ := h.sees hl hr
      have firm : Firm g' r → There st' r := fun hf => by
        obtain ⟨a, _, h2⟩ := h.good v (List.mem_of_getElem? hv) r hr
        exact entry_there (h2 (.inr ((h.firm old).mp hf)))
      obtain ⟨u0, t1, t2⟩ := refs_typed hf hr
      cases hw : views c'.D (c'.f.types.getD x .void) with
      | true =>
        refine ⟨loan (.out x 1) (writes c'.D (c'.f.types.getD x .void)), List.mem_append.mpr (.inl (by rw [hw]; exact List.mem_singleton.mpr rfl)), tells_out (.inl first) hu rfl (fun h => h), fun hh => ?_⟩
        rcases hh with hh | hh
        · exact entry_there (h.there hh first)
        · exact firm hh
      | false =>
        rw [h.D, ← h.typ.D] at hw
        have h1 := t1 _ _ hw
        rcases t2 with ⟨u1, m, rfl | rfl | rfl⟩ | ⟨⟨u1, rfl⟩, h3, h4, h5⟩
        · simp at h1
        · simp at h1
        · simp at h1
        have sh : shares c'.D (c'.f.types.getD x .void) = true := by
          rw [h.D, ← h.typ.D]
          cases hs : shares g.S.D (c'.f.types.getD x .void) with
          | true => rfl
          | false => have := t1 _ _ hs; simp at this
        have hN : ((g').T r.o).node = true := by rw [show (g').T r.o = g.T r.o from h.ty_old old]; exact h5
        have here : From g' ρ' .node r := ⟨hN, plain_nil h3 h4⟩
        obtain ⟨w, w1, w2⟩ := hu
        refine ⟨loan .node true, List.mem_append.mpr (.inr (by rw [sh]; exact List.mem_singleton.mpr rfl)), ⟨⟨r, u, [], here, rfl, by simp, fun h _ => h, ⟨w, w1, w2⟩, ?_⟩, fun _ => rfl, fun _ m hm => by cases hm⟩, fun _ => firm ⟨.inr (.inr hN), plain_nil h3 h4⟩⟩
        rw [h4] at w2 ⊢
        cases u <;> simp [Along, endOf, loan]
    refine ⟨fun e => (by cases e), fun _ => hn, fun _ r hr => ?_, fun p hp => ?_, fun _ => tell⟩
    · obtain ⟨a, h1, h2, _⟩ := tell r hr; exact ⟨a, h1, h2⟩
    · obtain ⟨h1, h2⟩ := h.codes j x v hj hv p hp
      exact ⟨by rw [show (startVF c' x).codes = ((c'.t.gets.getD c'.me []).lookup x).getD [] from rfl, h.t]; exact h1, fun _ q hq => by rw [h2] at hq; cases hq⟩
  · rcases h.lies hl hr with ⟨_, e1, _⟩ | ⟨x', e', q, e1, h1, h2⟩ | ⟨_, e1, _⟩ | ⟨e1, _⟩ <;> cases e1
    have next := outs_next h1 h2
    obtain ⟨u, hu⟩ := h.sees hl hr
    refine ⟨_, .inl rfl, tells_out (l := loan (.out x (min (e + 1) 3)) true) (.inl next) hu rfl (fun h => h), fun _ _ hh => entry_there ?_⟩
    rcases hh with ⟨_, hh⟩ | hh
    · exact h.there hh next
    · exact h.there_next hot h1 h2 ((h.firm (h.lies_old hl hr)).mp hh)
  · rcases h.lies hl hr with ⟨_, e1, _⟩ | ⟨_, _, _, e1, _⟩ | ⟨_, e1, _, h1⟩ | ⟨e1, _⟩ <;> cases e1
    have glob : ∀ l1, (l1 = .glob n ∧ (n ∈ f.fresh ∨ g.asks n) ∨ ∃ x e, l1 = .out x e ∧ g.firm x e (.glob n) ∧ 2 ≤ e) → Ready c f l1 → Seen c l1 → There st r := by
      intro l1 h3 rdy seen
      exact stale_there h.typ h.tab h.cov h.late h1 hr h3 rdy seen
    rcases hl0 with ⟨e1, h2⟩ | ⟨x, e, rfl, h2, h3⟩
    · subst e1
      have need : n ∈ c'.said.needs := by
        rcases h2 with h2 | h2
        · rw [r7] at h2; cases h2
        · exact h2
      have rdy := h.uses.needs n need
      exact entry_there (glob _ (.inl ⟨rfl, (rdy.asks n rfl).imp id (h.typ.asks n)⟩) rdy (h.glob_seen hot))
    · obtain ⟨m, _, h4, h5⟩ := h.touched hot
      obtain ⟨n0, h2, e2⟩ := h2
      obtain ⟨a, ha, h6⟩ := h4 _ h2
      obtain ⟨s1, _, s3⟩ := h5 a ha
      rcases h6 with ⟨h6, _⟩ | ⟨y, e', h6, _, h7⟩
      · rw [h6, e2] at s1 s3
        exact entry_there (glob _ (.inl ⟨rfl, (s3.asks n rfl).imp id (h.typ.asks n)⟩) s3 s1)
      · rw [h6] at s1 s3
        exact entry_there (glob _ (.inr ⟨y, e', rfl, ⟨_, h7, e2⟩, h.own.deep _ _ _ ⟨_, h7, rfl⟩⟩) s3 s1)
/-- **Types, tables and numbers where the function begins.** -/
theorem Enters.core (h : Enters c c' g k ρ st f d k' l vs used B) (past : EntryPast c' g') (cov : Cov g' ρ' st' (begins c')) : AtCore c' g' ρ' st' (begins c') := by
  have names := entry_names h.gives.nodup h.gives.size (st := st)
  have size := h.live.fine.mem.size
  have gl : g.globs ≤ st.objs.length := by have := h.live.globals_le; have := h.live.base_le; omega
  have high : ∀ o, ¬ o < st.objs.length → ((g').T o).text = false ∧ ((g').T o).node = false := fun o ho => entryT_high (size ▸ ho)
  have more := (begins_starts c').rest.2.2.2.1
  refine ⟨cov, ⟨fun _ => rfl, rfl, fun _ h => .inl h, fun _ h => h, h.typ.D.trans h.D.symm, entry_typed size h.typ.typed h.gives, fun x o ho => ?_, fun n hn => ?_, ?_, fun n h0 hn => ?_, h.D ▸ h.typ.rooms, fun o ho => ?_, fun n hn => ?_, past⟩,
    ⟨fun n v hl r hr => ?_, fun v hl r hr => ?_, fun n a => by rw [h.t]; exact h.tab.only n a, fun a => by rw [h.t]; exact h.tab.onlyN a, fun x d k0 l0 h1 h2 => ?_⟩, More.none more⟩
  · obtain ⟨j, hj, rfl⟩ := names.2.2 x o ho
    rw [show (g').T (st.objs.length + j) = _ from size ▸ entryT_new hj]; exact ⟨rfl, rfl⟩
  · obtain ⟨b, h1, h2⟩ := h.typ.full n hn
    exact ⟨b, (entry_old (Nat.lt_of_lt_of_le hn gl)).trans h1, h2⟩
  · obtain ⟨b, h1, h2⟩ := h.typ.first
    exact ⟨b, (entry_old (List.getElem?_eq_some_iff.mp h1).1).trans h1, h2⟩
  · rw [h.ty_old (Nat.lt_of_lt_of_le hn gl), h.D]; exact h.typ.globTy n h0 hn
  · by_cases lt : o < st.objs.length
    · rw [h.ty_old lt] at ho ⊢; exact h.typ.text o ho
    · exact (high o lt).2
  · rw [h.ty_old (Nat.lt_of_lt_of_le hn gl)]; exact h.typ.globs n hn
  · have old := h.lies_old hl hr
    rcases h.lies hl hr with ⟨_, e1, _⟩ | ⟨_, _, _, e1, _⟩ | ⟨_, e1, _, h1⟩ | ⟨e1, _⟩ <;> cases e1
    obtain ⟨a, h2, h3⟩ := h.tab.globs n v h1 r hr
    exact ⟨a, by rw [h.t]; exact h2, h.tells_still h3 (h.tab.only n a h2) old⟩
  · have old := h.lies_old hl hr
    rcases h.lies hl hr with ⟨_, e1, _⟩ | ⟨_, _, _, e1, _⟩ | ⟨_, e1, _, h1⟩ | ⟨_, h1⟩
    iterate 3 cases e1
    obtain ⟨a, h2, h3⟩ := h.tab.nodes v h1 r hr
    exact ⟨a, by rw [h.t]; exact h2, h.tells_still h3 (h.tab.onlyN a h2) old⟩
  · obtain ⟨_, h1, rfl⟩ := h1; refine firmAt_far h1 ?_
    have e : ∀ k0 l0, InT c' k0 l0 → InT c k0 l0 := by intro k0 l0; unfold InT; rw [h.t]; exact id
    exact e _ _ h2
theorem Enters.tbl (h : Enters c c' g k ρ st f d k' l vs used B) (ho : o < st.objs.length) (ht : Tbl c' g' o l0) : Tbl c g o l0 := by
  have e : ∀ k0 l0, InT c' k0 l0 → InT c k0 l0 := by intro k0 l0; unfold InT; rw [h.t]; exact id
  rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨h1, e _ _ h2⟩
  · rw [h.ty_old ho] at h1; exact .inr ⟨h1, e _ _ h2⟩
/-- **What is promised to it for its parameters.** -/
theorem Enters.own' (h : Enters c c' g k ρ st f d k' l vs used B) : Own c' g' ρ' := by
  have names := entry_names h.gives.nodup h.gives.size (st := st)
  have size := h.live.fine.mem.size
  have gl : g.globs ≤ st.objs.length := by have := h.live.globals_le; have := h.live.base_le; omega
  refine ⟨fun y d k0 ho l0 ht => firmAt_shown ho (h.tbl (h.outs_old ho) ht), fun x o ho => ?_, fun o ho => ?_, fun o ho => ?_, fun x d l0 hf => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := names.2.2 x o ho
    rw [show (g').T (st.objs.length + j) = _ from size ▸ entryT_new hj]; exact ⟨Nat.le_trans gl (Nat.le_add_right _ _), rfl⟩
  · rw [h.ty_old (Nat.lt_of_lt_of_le ho gl)]; exact h.own.kinds o ho
  · by_cases lt : o < st.objs.length
    · rw [h.ty_old lt] at ho ⊢; exact h.own.text o ho
    · exact (entryT_high (size ▸ lt)).2
  · match d with
    | 0 => exact hf.elim fun _ h => h.1.elim
    | 1 => exact hf.elim fun _ h => h.1.elim
    | _ + 2 => omega
/-- **Its variables are there, and no two of them are the same.** -/
theorem Enters.live' (h : Enters c c' g k ρ st f d k' l vs used B) (d' : List Nat) : Live g.S g' k' ρ' st' d' := by
  have names := entry_names h.gives.nodup h.gives.size (st := st)
  have size := h.live.fine.mem.size
  have gl : g.globs ≤ st.objs.length := by have := h.live.globals_le; have := h.live.base_le; omega
  have slot : ∀ {x o}, (ρ').lookup x = some o → ∃ (j : Nat) (v : Val), l[j]? = some x ∧ vs[j]? = some v ∧ o = st.objs.length + j ∧ (st').objs[o]? = some { val := v } := by
    intro x o ho
    obtain ⟨j, hj, rfl⟩ := names.2.2 x o ho
    have lt : j < vs.length := by rw [h.gives.size]; exact (List.getElem?_eq_some_iff.mp hj).1
    exact ⟨j, _, hj, List.getElem?_eq_getElem lt, rfl, entry_new (List.getElem?_eq_getElem lt)⟩
  refine ⟨⟨⟨entry_mem h.live.fine.mem h.gives, ?_, h.live.fine.glob.le entryT_le, fun q a h => (by cases h)⟩, ?_, gl, h.live.globals_pos, fun x d r ho => h.outs_old ho, fun x o ho => ?_, fun q a h => (by cases h), h.live.real, fun x o ho ht => ?_, rfl, entry_arenas size h.live.arenas⟩, ?_, ?_⟩
  · intro x o ho
    obtain ⟨j, hj, rfl⟩ := names.2.2 x o ho
    rw [show (g').T (st.objs.length + j) = _ from size ▸ entryT_new hj]
    refine ⟨?_, (h.types x).symm, rfl⟩
    have := (List.getElem?_eq_some_iff.mp hj).1
    show st.objs.length + j < g.T.n + l.length; omega
  · show st.objs.length ≤ g.T.n + l.length; omega
  · obtain ⟨j, hj, rfl⟩ := names.2.2 x o ho
    rw [show (g').mine x = true from h.mine x (List.mem_of_getElem? hj)]; exact Nat.le_add_right _ _
  · obtain ⟨j, v, hj, hv, rfl, hb⟩ := slot ho
    rw [show (g').T (st.objs.length + j) = _ from size ▸ entryT_new hj] at ht
    intro e
    obtain ⟨o', b, h1, h2, _, h3⟩ := Ku.Cover.var_ok _ _ e
    rw [ho] at h1; cases h1; rw [hb] at h2; cases h2
    exact h.junk j x v hj hv ht h3.symm
  · intro x y o hx hy
    obtain ⟨j, hj, rfl⟩ := names.2.2 x o hx
    obtain ⟨i, hi, e⟩ := names.2.2 y _ hy
    have : j = i := by omega
    subst this; rw [hj] at hi; exact Option.some.inj hi
  · intro x o _ _ ho
    obtain ⟨_, _, _, _, _, hb⟩ := slot ho
    exact ⟨_, hb, rfl⟩
#print axioms Enters.cov'
#print axioms Enters.core
#print axioms Enters.own'
#print axioms Enters.live'
end
end Ku.G
