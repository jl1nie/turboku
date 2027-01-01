import Ku.Writes
/-! # What the judge knows is so behind a write

`Wr`: something is put where the judge found a place, and it looked whether anything was in the way. What is said of each place then: the same as before where
that is somewhere else (`val_else`), and else that, and what is said of the new value (`val_here`). -/
namespace Ku.Cover
set_option autoImplicit true
open Ku.Base Ku.Judge
/-! ## What is in a value -/
/-- All of one kind that is in a value: the references, or the functions. -/
structure Coll (R : Val → List α) : Prop where
  tup : ∀ l r, r ∈ R (.tup l) ↔ ∃ u ∈ l, r ∈ R u
  own : ∀ j l r, r ∈ R (.own j l) ↔ ∃ u ∈ l, r ∈ R u
  alt : ∀ t l r, r ∈ R (.alt t l) ↔ ∃ u ∈ l, r ∈ R u
  list : ∀ l n r, r ∈ R (.list l n) ↔ ∃ u ∈ l, r ∈ R u
  spoilt : ∀ v : Val, R v.spoilt = R v
  junk : ∀ z : Shp, R z.junk = []
theorem coll_refs : Coll refs := ⟨fun _ _ => by simp only [refs]; exact refsL_mem, fun _ _ _ => by simp only [refs]; exact refsL_mem, fun _ _ _ => by simp only [refs]; exact refsL_mem,
  fun _ _ _ => by simp only [refs]; exact refsL_mem, refs_spoilt, refs_junk⟩
theorem codesL_mem {l : List Val} : r ∈ codesL l ↔ ∃ v ∈ l, r ∈ codesOf v := by
  induction l with
  | nil => simp [codesL]
  | cons v l ih => simp [codesL, ih]
mutual
theorem codes_spoilt : ∀ v : Val, codesOf v.spoilt = codesOf v := by
  intro v; cases v with
  | tup l => simp only [Val.spoilt, codesOf]; exact codesL_spoilt l
  | int n => rfl
  | _ => rfl
theorem codesL_spoilt : ∀ l : List Val, codesL (spoiltL l) = codesL l := by
  intro l; cases l with
  | nil => rfl
  | cons v l => simp only [spoiltL, codesL, codes_spoilt v, codesL_spoilt l]
end
theorem codes_junk (z : Shp) : codesOf z.junk = [] := by
  induction z with
  | num => rfl
  | nil => rfl
  | cons a r h1 h2 =>
    simp only [Shp.junk]
    cases e : r.junk <;> simp only [codesOf, codesL, h1, List.append_nil, List.nil_append]
    rw [e] at h2; simpa [codesOf] using h2
theorem coll_codes : Coll codesOf := ⟨fun _ _ => by simp only [codesOf]; exact codesL_mem, fun _ _ _ => by simp only [codesOf]; exact codesL_mem, fun _ _ _ => by simp only [codesOf]; exact codesL_mem,
  fun _ _ _ => by simp only [codesOf]; exact codesL_mem, codes_spoilt, codes_junk⟩
variable {α : Type} {R : Val → List α} {v v' x : Val}
/-- The places in it. -/
def Val.kids : Val → List Val | .tup l | .own _ l | .alt _ l | .list l _ => l | _ => []
theorem Coll.kid (h : Coll R) (hu : u ∈ Val.kids v) (hr : r ∈ R u) : r ∈ R v := by
  cases v <;> simp only [Val.kids] at hu <;> try simp at hu
  · exact (h.tup _ _).mpr ⟨u, hu, hr⟩
  · exact (h.list _ _ _).mpr ⟨u, hu, hr⟩
  · exact (h.alt _ _ _).mpr ⟨u, hu, hr⟩
  · exact (h.own _ _ _).mpr ⟨u, hu, hr⟩
/-- A step into it leads to one of its places, or to what nobody asked for. -/
theorem sel_kid (h : v.sel s = .ok y) : (Val.kids v)[pos s]? = some y ∨ ∃ z : Shp, y = z.junk := by
  cases v <;> cases s <;> simp only [Val.sel] at h <;> try simp at h
  all_goals first
    | exact .inl (nth_ok h)
    | (split at h
       · exact .inl (nth_ok h)
       · split at h
         · cases h; exact .inr ⟨_, rfl⟩
         · simp at h)
theorem Coll.sel (h : Coll R) (hs : v.sel s = .ok y) (hr : r ∈ R y) : r ∈ R v := by
  rcases sel_kid hs with h1 | ⟨z, rfl⟩
  · exact h.kid (List.mem_of_getElem? h1) hr
  · rw [h.junk] at hr; simp at hr
theorem Coll.get (h : Coll R) (hs : v.get k = .ok y) (hr : r ∈ R y) : r ∈ R v := by
  induction k generalizing v with
  | nil => cases hs; exact hr
  | cons s k ih => obtain ⟨u, h1, h2⟩ := Got.bind_ok hs; exact h.sel h1 (ih h2)
/-- What a write does to one value: one of its places is another one, or only its numbers. -/
theorem set_kids (hs : v.set (s :: w) x = .ok v') :
    (∃ y y', v.sel s = .ok y ∧ y.set w x = .ok y' ∧ (Val.kids v)[pos s]? = some y ∧ (∀ z, pos z ≠ pos s → v'.sel z = v.sel z) ∧ (∀ z u', pos z = pos s → v'.sel z = .ok u' → u' = y' ∧ v.sel z = .ok y ∨ ∃ j : Shp, u' = j.junk) ∧
      (∀ u ∈ Val.kids v', u ∈ Val.kids v ∨ u = y') ∧ ∀ {β : Type} {Q : Val → List β}, Coll Q → ∀ r, r ∈ Q v' → r ∈ Q v ∨ r ∈ Q y') ∨
    (∃ t l, v = .alt t l ∧ v' = .alt t (spoiltL l)) := by
  have nx : ∀ {l : List Val} {n m : Nat} {y' : Val} {a : Why}, m ≠ n → nth (l.set n y') m a = nth l m a := fun h => by unfold nth; rw [List.getElem?_set_ne (Ne.symm h)]
  have ny : ∀ {l : List Val} {n : Nat} {y y' u' : Val} {a b : Why}, l[n]? = some y → nth (l.set n y') n a = .ok u' → u' = y' ∧ nth l n a = .ok y := fun h h' => by
    have hl := (List.getElem?_eq_some_iff.mp h).1
    unfold nth at h' ⊢; rw [List.getElem?_set_self hl] at h'; cases h'; rw [h]; exact ⟨rfl, rfl⟩
  have kd : ∀ {l : List Val} {n : Nat} {y' u : Val}, u ∈ l.set n y' → u ∈ l ∨ u = y' := fun h => List.mem_or_eq_of_mem_set h
  cases v with
  | alt t l =>
    cases s <;> simp only [Val.set] at hs <;> try simp at hs
    · obtain ⟨u, g1, hs⟩ := Got.bind_ok hs; obtain ⟨u', g2, e⟩ := Got.bind_ok hs; cases e
      refine .inl ⟨u, u', g1, g2, nth_ok g1, fun z hz => ?_, fun z q hz hq => ?_, fun _ h => kd h, fun c r hr => ?_⟩
      · cases z <;> simp only [Val.sel, pos] at hz ⊢ <;> rw [nx hz]
      · cases z <;> simp only [Val.sel, pos] at hz hq ⊢ <;> try simp at hq
        · subst hz; exact .inl (ny (b := .shape) (nth_ok g1) hq)
        · subst hz; split at hq
          · rename_i e; rw [ite_eq_left e]; exact .inl (ny (b := .shape) (nth_ok g1) hq)
          · split at hq
            · cases hq; exact .inr ⟨_, rfl⟩
            · simp at hq
      · obtain ⟨q, h1, h2⟩ := (c.alt _ _ _).mp hr
        rcases kd h1 with h1 | rfl
        · exact .inl ((c.alt _ _ _).mpr ⟨q, h1, h2⟩)
        · exact .inr h2
    · split at hs
      · rename_i e
        obtain ⟨u, g1, hs⟩ := Got.bind_ok hs; obtain ⟨u', g2, e'⟩ := Got.bind_ok hs; cases e'
        have g1' := g1; simp only [Val.sel, e, ite_true] at g1'
        refine .inl ⟨u, u', g1, g2, nth_ok g1', fun z hz => ?_, fun z q hz hq => ?_, fun _ h => kd h, fun c r hr => ?_⟩
        · cases z <;> simp only [Val.sel, pos] at hz ⊢ <;> rw [nx hz]
        · cases z <;> simp only [Val.sel, pos] at hz hq ⊢ <;> try simp at hq
          · subst hz; exact .inl (ny (b := .shape) (nth_ok g1') hq)
          · subst hz; split at hq
            · rename_i e; rw [ite_eq_left e]; exact .inl (ny (b := .shape) (nth_ok g1') hq)
            · split at hq
              · cases hq; exact .inr ⟨_, rfl⟩
              · simp at hq
        · obtain ⟨q, h1, h2⟩ := (c.alt _ _ _).mp hr
          rcases kd h1 with h1 | rfl
          · exact .inl ((c.alt _ _ _).mpr ⟨q, h1, h2⟩)
          · exact .inr h2
      · split at hs
        · cases hs; exact .inr ⟨t, l, rfl, rfl⟩
        · simp at hs
  | tup l =>
    cases s <;> simp only [Val.set] at hs <;> try simp at hs
    all_goals
      obtain ⟨u, g1, hs⟩ := Got.bind_ok hs; obtain ⟨u', g2, e⟩ := Got.bind_ok hs; cases e
      refine .inl ⟨u, u', g1, g2, nth_ok g1, fun z hz => ?_, fun z q hz hq => ?_, fun _ h => kd h, fun c r hr => ?_⟩
      · cases z <;> simp only [Val.sel, pos] at hz ⊢ <;> rw [nx hz]
      · cases z <;> simp only [Val.sel, pos] at hz hq ⊢ <;> try simp at hq
        all_goals (subst hz; exact .inl (ny (b := .shape) (nth_ok g1) hq))
      · obtain ⟨q, h1, h2⟩ := (c.tup _ _).mp hr
        rcases kd h1 with h1 | rfl
        · exact .inl ((c.tup _ _).mpr ⟨q, h1, h2⟩)
        · exact .inr h2
  | list l n =>
    cases s <;> simp only [Val.set] at hs <;> try simp at hs
    obtain ⟨u, g1, hs⟩ := Got.bind_ok hs; obtain ⟨u', g2, e⟩ := Got.bind_ok hs; cases e
    refine .inl ⟨u, u', g1, g2, nth_ok g1, fun z hz => ?_, fun z q hz hq => ?_, fun _ h => kd h, fun c r hr => ?_⟩
    · cases z <;> simp only [Val.sel, pos] at hz ⊢ <;> rw [nx hz]
    · cases z <;> simp only [Val.sel, pos] at hz hq ⊢ <;> try simp at hq
      all_goals (subst hz; exact .inl (ny (b := .shape) (nth_ok g1) hq))
    · obtain ⟨q, h1, h2⟩ := (c.list _ _ _).mp hr
      rcases kd h1 with h1 | rfl
      · exact .inl ((c.list _ _ _).mpr ⟨q, h1, h2⟩)
      · exact .inr h2
  | own j l =>
    cases s <;> simp only [Val.set] at hs <;> try simp at hs
    obtain ⟨u, g1, hs⟩ := Got.bind_ok hs; obtain ⟨u', g2, e⟩ := Got.bind_ok hs; cases e
    refine .inl ⟨u, u', g1, g2, nth_ok g1, fun z hz => ?_, fun z q hz hq => ?_, fun _ h => kd h, fun c r hr => ?_⟩
    · cases z <;> simp only [Val.sel, pos] at hz ⊢ <;> rw [nx hz]
    · cases z <;> simp only [Val.sel, pos] at hz hq ⊢ <;> try simp at hq
      all_goals (subst hz; exact .inl (ny (b := .shape) (nth_ok g1) hq))
    · obtain ⟨q, h1, h2⟩ := (c.own _ _ _).mp hr
      rcases kd h1 with h1 | rfl
      · exact .inl ((c.own _ _ _).mpr ⟨q, h1, h2⟩)
      · exact .inr h2
  | _ => cases s <;> simp [Val.set] at hs
/-- What is in it behind a write was in it, or came with the new value. -/
theorem Coll.set (h : Coll R) (hs : v.set w x = .ok v') (hr : r ∈ R v') : r ∈ R v ∨ r ∈ R x := by
  induction w generalizing v v' with
  | nil => cases hs; exact .inr hr
  | cons s w ih =>
    rcases set_kids hs with ⟨y, y', _, h2, h3, _, _, _, h4⟩ | ⟨t, l, rfl, rfl⟩
    · rcases h4 h r hr with h5 | h5
      · exact .inl h5
      · exact (ih h2 h5).imp (h.kid (List.mem_of_getElem? h3)) id
    · obtain ⟨u, hu, h1⟩ := (h.alt _ _ _).mp hr
      obtain ⟨n, hn⟩ := List.getElem?_of_mem hu
      obtain ⟨q, h3, rfl⟩ := spoiltL_get hn
      rw [h.spoilt] at h1; exact .inl ((h.alt _ _ _).mpr ⟨q, List.mem_of_getElem? h3, h1⟩)
theorem Coll.spoilt_get (h : Coll R) (hs : v.spoilt.get k = .ok y) : ∃ u, v.get k = .ok u ∧ ∀ r ∈ R y, r ∈ R u := by
  induction k generalizing v y with
  | nil => cases hs; exact ⟨v, rfl, fun r hr => by rw [h.spoilt] at hr; exact hr⟩
  | cons s k ih =>
    obtain ⟨u, h1, h2⟩ := Got.bind_ok hs
    cases v with
    | tup l =>
      have : ∃ u0 : Val, Val.sel (.tup l) s = .ok u0 ∧ u = u0.spoilt := by
        cases s <;> simp only [Val.spoilt, Val.sel] at h1 ⊢ <;> try simp at h1
        all_goals (obtain ⟨q, h3, h4⟩ := spoiltL_get (nth_ok h1); exact ⟨q, by unfold nth; rw [h3], h4⟩)
      obtain ⟨u0, h3, rfl⟩ := this
      obtain ⟨w, h4, h5⟩ := ih h2
      exact ⟨w, by simp only [Val.get, h3]; exact h4, h5⟩
    | int n => simp [Val.spoilt, Val.sel] at h1
    | _ => exact ⟨y, hs, fun _ hr => hr⟩
/-- One of these is on the way to the other. -/
def Over (w k : List Sel) : Prop := ∃ r, Und w k r ∨ Und k w r
theorem Over.cons (h : pos s = pos s') (ho : Over w k) : Over (s :: w) (s' :: k) := by
  obtain ⟨r, h1 | h1⟩ := ho
  · exact ⟨r, .inl (.cons h h1)⟩
  · exact ⟨r, .inr (.cons h.symm h1)⟩
/-- **What is in one part of it behind a write**: what was in that part, and, if the new value is on the way there or further in, what came with that. -/
theorem Coll.get_set (h : Coll R) (hs : v.set w x = .ok v') (hg : v'.get k = .ok u') (hr : r ∈ R u') : (∃ u, v.get k = .ok u ∧ r ∈ R u) ∨ Over w k ∧ r ∈ R x := by
  induction w generalizing v v' k with
  | nil => cases hs; exact .inr ⟨⟨k, .inl .nil⟩, h.get hg hr⟩
  | cons s w ih =>
    cases k with
    | nil =>
      cases hg
      exact (h.set hs hr).imp (fun h1 => ⟨v, rfl, h1⟩) fun h1 => ⟨⟨_, .inr .nil⟩, h1⟩
    | cons z k =>
      obtain ⟨q, h1, h2⟩ := Got.bind_ok hg
      rcases set_kids hs with ⟨y, y', g1, g2, g3, g4, g5, _, _⟩ | ⟨t, l, rfl, rfl⟩
      · by_cases hz : pos z = pos s
        · rcases g5 z q hz h1 with ⟨rfl, g6⟩ | ⟨j, rfl⟩
          · rcases ih g2 h2 with ⟨u, g7, g8⟩ | ⟨g7, g8⟩
            · exact .inl ⟨u, by simp only [Val.get, g6]; exact g7, g8⟩
            · exact .inr ⟨g7.cons hz.symm, g8⟩
          · have := h.get h2 hr; rw [h.junk] at this; simp at this
        · rw [g4 z hz] at h1
          exact .inl ⟨u', by simp only [Val.get, h1]; exact h2, hr⟩
      · -- Only numbers are others.
        have : (∃ q0 : Val, Val.sel (.alt t l) z = .ok q0 ∧ q = q0.spoilt) ∨ ∃ j : Shp, q = j.junk := by
          cases z <;> simp only [Val.sel] at h1 ⊢ <;> try simp at h1
          · obtain ⟨q0, h3, h4⟩ := spoiltL_get (nth_ok h1); exact .inl ⟨q0, by unfold nth; rw [h3], h4⟩
          · split at h1
            · rename_i e; obtain ⟨q0, h3, h4⟩ := spoiltL_get (nth_ok h1); exact .inl ⟨q0, by rw [ite_eq_left e]; unfold nth; rw [h3], h4⟩
            · split at h1
              · cases h1; exact .inr ⟨_, rfl⟩
              · simp at h1
        rcases this with ⟨q0, h3, rfl⟩ | ⟨j, rfl⟩
        · obtain ⟨u, h4, h5⟩ := h.spoilt_get h2
          exact .inl ⟨u, by simp only [Val.get, h3]; exact h4, h5 r hr⟩
        · have := h.get h2 hr; rw [h.junk] at this; simp at this
/-! ## Something is written -/
theorem reft_of {S : World} {T : Objs} (h : ∃ u, Sees S.D (T k.o).ty k u) : RefT S T k := by
  obtain ⟨u, v, h1, h2⟩ := h
  rintro e (rfl | ⟨i, n, j, h3, _, rfl⟩)
  · exact ⟨v, by simpa using h1⟩
  · rw [h3] at h2; obtain ⟨x, h4, _⟩ := h2
    have : tySel S.D v (.idx (i + j)) = some x := by cases v <;> simp [tySel] at h4 ⊢ <;> exact h4
    exact ⟨x, by rw [tyAt_app', h1]; simp [tyAt, this]⟩
/-- `x` is put at `a`, where the judge has found it (`q`); `tw`: what is there. -/
structure Wr (c : Cx) (g : Call) (ρ : Env) (st : St) (a : Base.At) (x : Val) (st' : St) (q : Loan) (tw : Ty) : Prop where
  mem : Mem g.S g.T st
  ok : st.write a x = .ok st'
  /-- it is no arena that is written as a whole -/
  lasts : Lasts st st'
  ty : tyAt g.S.D (g.T a.o).ty a.way = some tw
  new : Fits g.S false g.T x tw
  way : Way g ρ q false a.o a.way
  tab : Tab c g ρ st
  apart : Apart c g ρ q (turns g.S.D tw)
  /-- what goes into a node leads to where nothing turns into something else -/
  node : (g.T a.o).node = true → ∀ l ∈ refs x, There st l ∧ Firm g l
variable {c : Cx} {g : Call} {ρ : Env} {st st' : St} {a : Base.At} {x : Val} {q : Loan} {tw : Ty}
theorem Wr.back (W : Wr c g ρ st a x st' q tw) (h : st'.objs[o]? = some b') : ∃ b, st.objs[o]? = some b ∧ b'.arena = b.arena ∧ b'.live = b.live ∧
    (o ≠ a.o ∧ b'.val = b.val ∨ o = a.o ∧ b.live = true ∧ b.val.set a.way x = .ok b'.val) := by
  obtain ⟨h1, h2⟩ := write_objs W.ok
  have : o < st.objs.length := by rw [← h1]; exact (List.getElem?_eq_some_iff.mp h).1
  obtain ⟨b0, h3, h4, h5⟩ := h2 o _ (List.getElem?_eq_getElem this)
  rw [h] at h3; cases h3
  exact ⟨_, List.getElem?_eq_getElem this, h4, W.lasts _ _ _ (List.getElem?_eq_getElem this) h, h5⟩
theorem Wr.is (W : Wr c g ρ st a x st' q tw) : Is g ρ st' l o ↔ Is g ρ st l o := by
  cases l <;> try exact Iff.rfl
  constructor
  · rintro ⟨b', h1, h2⟩; obtain ⟨b, h3, h4, _⟩ := W.back h1; exact ⟨b, h3, by rw [← h4]; exact h2⟩
  · rintro ⟨b, h1, h2⟩; obtain ⟨b', h3, h4, _⟩ := (write_objs W.ok).2 _ _ h1; exact ⟨b', h3, by rw [h4]; exact h2⟩
theorem Wr.ofNode (W : Wr c g ρ st a x st' q tw) : OfNode st' r ↔ OfNode st r := W.is (l := .node) (o := r.o)
theorem mem_reft {S : World} {T : Objs} {st : St} {b : Obj} {o : Nat} {r : Ref} (h : Mem S T st) (hb : st.objs[o]? = some b) (hr : r ∈ refs b.val) : RefT S T r := reft_of (refs_sees (h.fits _ _ hb) hr)
theorem reach_on {st : St} {b : Obj} (h1 : st.objs[k.o]? = some b) (h2 : b.arena.isSome = true) (h3 : l ∈ refs b.val) (h : Reach st l r) : Reach st k r := by
  induction h with
  | here => exact .on .here h1 h2 h3
  | on _ e1 e2 e3 ih => exact .on ih e1 e2 e3
/-- **What is there, and safe, is there behind the write.** -/
theorem Wr.there (W : Wr c g ρ st a x st' q tw) (hr : There st r) (ht : RefT g.S g.T r) (hs : Safe g.S g.T tw a r) : There st' r := by
  have key : ∀ k, Reach st' r k → There st k ∧ RefT g.S g.T k ∧ Safe g.S g.T tw a k := by
    intro k hk
    induction hk with
    | here => exact ⟨hr, ht, hs⟩
    | @on k b' l h1 h2 h3 h4 ih =>
      obtain ⟨b, g1, g2, glive, g3⟩ := W.back h2
      rw [g2] at h3
      have hn := (W.mem.node _ _ g1).mpr h3
      have old : l ∈ refs b.val → There st l ∧ RefT g.S g.T l ∧ Safe g.S g.T tw a l := by
        intro h
        obtain ⟨u, h5, _⟩ := (ih.1 _ .here)
        obtain ⟨b1, h6, h7, _⟩ := read_get h5
        dsimp only at h6; rw [g1] at h6; cases h6
        obtain ⟨z, h8, h9⟩ := W.tab.nodes b.val ⟨_, b, ⟨b, g1, h3⟩, g1, h7, rfl⟩ l h
        refine ⟨fun k' hk' => ih.1 k' ?_, mem_reft W.mem g1 h, safe_plain (firm_of_still h9 (W.tab.onlyN z h8)).2⟩
        exact reach_on g1 h3 h hk'
      rcases g3 with ⟨_, g3⟩ | ⟨eo, _, g3⟩
      · exact old (by rw [← g3]; exact h4)
      · rcases refs_set g3 h4 with h | h
        · exact old h
        · have := W.node (by rw [← eo]; exact hn) l h; exact ⟨this.1, reft_of (refs_sees W.new h), safe_plain this.2.2⟩
  intro k hk
  obtain ⟨h1, h2, h3⟩ := key k hk
  exact leads_write W.mem W.ok W.lasts W.ty W.new (h1 k .here) h2 h3
/-- None of these leads into what may be something else there. -/
def Free (c : Cx) (q : Loan) (es : List Nat) (L : List Loan) : Prop := ∀ l ∈ L, l.loc = q.loc → ¬ Still l.loc → l.loc ≠ .raw → NoHit c l q es
/-- None of these leads into it so, or there was nothing. -/
def Fre (c : Cx) (st : St) (a : Base.At) (q : Loan) (es : List Nat) (L : List Loan) : Prop := (∀ b, st.objs[a.o]? = some b → b.val = .none) ∨ Free c q es L
/-- What is said of where one reference leads: a loan tells it, and if anybody asks for it here then there is something. -/
def Good (g : Call) (ρ : Env) (st : St) (r : Ref) (l : Loan) : Prop := Tells g ρ l r ∧ (g.hot l.loc ∨ Firm g r → There st r)
theorem Wr.good (W : Wr c g ρ st a x st' q tw) (h : Good g ρ st r l) (ht : RefT g.S g.T r) (hf : (∀ b, st.objs[a.o]? = some b → b.val = .none) ∨ (l.loc = q.loc → ¬ Still l.loc → l.loc ≠ .raw → NoHit c l q (turns g.S.D tw))) : Good g ρ st' r l := by
  refine ⟨h.1, fun e => W.there (h.2 e) ht ?_⟩
  rcases hf with hf | hf
  · intro eo
    -- Nothing leads to where nothing is.
    obtain ⟨b, h1, _, ⟨y, h2, h3⟩, _⟩ := leads_iff.mp (h.2 e r .here)
    rw [eo] at h1; rw [hf b h1] at h2
    cases hw : r.way with
    | nil => rw [hw] at h2; cases h2; exact absurd rfl h3
    | cons s w => rw [hw] at h2; cases s <;> simp [Val.get, Val.sel, Got.bind] at h2
  · exact tells_safe W.apart h.1 W.way e hf
/-- **What is in another object is as it was**, and what the judge says of it is still so. -/
theorem Wr.val_else (W : Wr c g ρ st a x st' q tw) (h : Val' g ρ st v A) (ht : ∀ r ∈ refs v, RefT g.S g.T r) (hf : A.has = .full ∨ A.has = .maybe → Fre c st a q (turns g.S.D tw) A.loans) : Val' g ρ st' v A :=
  ⟨h.empty, h.full, h.loans, fun k hk => ⟨(h.codes k hk).1, fun n p hp => by obtain ⟨l, h1, h2⟩ := (h.codes k hk).2 n p hp; exact ⟨l, h1, W.is.mpr h2⟩⟩,
    fun e r hr => by obtain ⟨l, h1, h2⟩ := h.good e r hr; exact ⟨l, h1, W.good h2 (ht r hr) ((hf e).imp id fun h => h l h1)⟩⟩
theorem set_some {v x v' : Val} (h : v.set w x = .ok v') (hx : x ≠ .none) : v' ≠ .none := by
  cases w with
  | nil => cases h; exact hx
  | cons s w => rintro rfl; cases v <;> cases s <;> simp only [Val.set] at h <;> try simp at h
                all_goals first
                  | (split at h
                     · obtain ⟨_, _, h⟩ := Got.bind_ok h; obtain ⟨_, _, h⟩ := Got.bind_ok h; cases h
                     · split at h
                       · cases h
                       · simp at h)
                  | (obtain ⟨_, _, h⟩ := Got.bind_ok h; obtain ⟨_, _, h⟩ := Got.bind_ok h; cases h)
/-- **What is in it now** is what was in it, and the new value: `hr`, `hk`: what is said of that. -/
theorem Wr.val_here (W : Wr c g ρ st a x st' q tw) (h : Val' g ρ st v A) (ht : ∀ r ∈ refs v, RefT g.S g.T r) (hs : v.set a.way x = .ok v') (hn : A.has ≠ .none)
    (hf : A.has = .full ∨ A.has = .maybe → Fre c st a q (turns g.S.D tw) A.loans) (hr : ∀ r ∈ refs x, ∃ l ∈ A.loans, Good g ρ st' r l)
    (hk : ∀ k ∈ codesOf x, k.1 ∈ A.codes ∧ ∀ p ∈ k.2, ∃ l ∈ A.loans, Is g ρ st l.loc p.2) : Val' g ρ st' v' A := by
  have h' := W.val_else h ht hf
  refine ⟨fun e => absurd e hn, fun _ => set_some hs W.new.some, fun nb r h1 => ?_, fun k h1 => ?_, fun e r h1 => ?_⟩
  · rcases coll_refs.set hs h1 with h1 | h1
    · exact h.loans nb r h1
    · obtain ⟨l, h2, h3⟩ := hr r h1; exact ⟨l, h2, h3.1⟩
  · rcases coll_codes.set hs h1 with h1 | h1
    · exact h'.codes k h1
    · exact ⟨(hk k h1).1, fun _ p hp => by obtain ⟨l, h2, h3⟩ := (hk k h1).2 p hp; exact ⟨l, h2, W.is.mpr h3⟩⟩
  · rcases coll_refs.set hs h1 with h1 | h1
    · exact h'.good e r h1
    · exact hr r h1
/-! ## The judge has looked -/
theorem free_nil {c : Cx} {L : List Loan} : Free c q [] L := fun _ _ _ _ _ m hm => by simp at hm
theorem free_left {c : Cx} {v : VF} {es : List Nat} (h : (c.left now q (.of es) by_ y v).has = .full ∨ (c.left now q (.of es) by_ y v).has = .maybe) : Free c q es v.loans := by
  cases es with
  | nil => exact free_nil
  | cons e es =>
    intro l hl h1 h2 h3
    have : ∃ quiet, c.hits q (.of (e :: es)) quiet l = none := by
      have hof : Hit.of (e :: es) = .turn (e :: es) := rfl
      rw [hof] at h ⊢
      unfold Cx.left at h; dsimp only at h
      split at h
      · rename_i e
        simp at e
        rcases h with h | h <;> simp [VF.has_, h] at e
      · unfold VF.spoilt at h
        split at h
        · rcases h with h | h <;> simp at h
        · rename_i e; exact ⟨_, List.findSome?_eq_none_iff.mp e l hl⟩
    obtain ⟨quiet, h4⟩ := this
    exact fun m hm => no_hit h4 h1 (fun e => h2 (by rw [e]; trivial)) h3 hm
theorem free_hits {c : Cx} {L : List Loan} {es : List Nat} (h : ∀ l ∈ L, l.loc ≠ .node → c.hits q (.of es) false l = none) : Free c q es L := fun l hl h1 h2 h3 _ hm =>
  no_hit (h l hl fun e => h2 (by rw [e]; trivial)) h1 (fun e => h2 (by rw [e]; trivial)) h3 hm
theorem free_leftOut {c : Cx} {v : VF} {es : List Nat} (h : ∀ w, (c.leftOut now q (.of es) v).has ≠ .bad w) : Free c q es v.loans := by
  unfold Cx.leftOut at h
  split at h
  · rename_i w e; exact absurd e (h w)
  · unfold VF.spoilt at h
    split at h
    · exact absurd rfl (h _)
    · rename_i e
      refine free_hits fun l hl hn => ?_
      have := List.findSome?_eq_none_iff.mp e l hl
      rwa [ite_eq_right (by simpa using hn)] at this
/-! ## What the caller is promised -/
theorem refs_kid {v u : Val} (h : u ∈ parts v) (hr : r ∈ refs u) : r ∈ refs v := by
  cases v <;> simp only [parts] at h <;> first | (simp only [refs]; exact refsL_mem.mpr ⟨u, h, hr⟩) | cases h
theorem refs_down {v u : Val} (h : down v p = some u) (hr : r ∈ refs u) : r ∈ refs v := by
  induction p generalizing v with
  | nil => cases h; exact hr
  | cons n p ih =>
    obtain ⟨c, n⟩ := n
    by_cases e0 : c = tagOf v
    · simp only [down, ite_eq_left e0] at h
      split at h
      · rename_i w e; exact refs_kid (List.mem_of_getElem? e) (ih h)
      · cases h
    · simp [down, e0] at h
mutual
theorem down_spoilt : ∀ (v : Val) {p u}, down v.spoilt p = some u → ∃ y, down v p = some y ∧ refs u = refs y ∧ (parts u = [] → parts y = [])
  | .tup l, p, u, h => by
    cases p with
    | nil => cases h; exact ⟨_, rfl, refs_spoilt (.tup l), by simp only [Val.spoilt, parts]; cases l <;> simp [spoiltL]⟩
    | cons n p =>
      obtain ⟨c, n⟩ := n
      by_cases e0 : c = 0
      · subst e0; simp only [down, Val.spoilt, parts, tagOf, ite_true] at h ⊢
        cases e : (spoiltL l)[n]? with
        | none => rw [e] at h; cases h
        | some w =>
          rw [e] at h
          obtain ⟨z, h1, rfl⟩ := spoiltL_get e
          rw [h1]; exact downL_spoilt l z (List.mem_of_getElem? h1) h
      · simp [down, Val.spoilt, tagOf, e0] at h
  | .int _, p, u, h => by
    cases p with
    | nil => cases h; exact ⟨_, rfl, rfl, fun _ => rfl⟩
    | cons n p => simp [down, Val.spoilt, parts] at h
  | .none, _, u, h | .junk, _, u, h | .ref .., _, u, h | .code .., _, u, h | .mark .., _, u, h | .alt .., _, u, h | .own .., _, u, h | .list .., _, u, h => ⟨u, h, rfl, id⟩
termination_by structural v => v
theorem downL_spoilt : ∀ l : List Val, ∀ v ∈ l, ∀ {p u}, down v.spoilt p = some u → ∃ y, down v p = some y ∧ refs u = refs y ∧ (parts u = [] → parts y = [])
  | [], v, h => by cases h
  | x :: l, v, h => by
    intro h'
    by_cases e : v = x
    · rw [e] at h' ⊢; exact down_spoilt x h'
    · exact downL_spoilt l v ((List.mem_cons.mp h).resolve_left e) h'
termination_by structural l => l
end
/-- A step of a write changes one part, or it is to another variant. -/
theorem set_parts {v x v' : Val} {s : Sel} (h : v.set (s :: w) x = .ok v') : tagOf v' = tagOf v ∧ ((∃ n u y, (parts v)[n]? = some u ∧ u.set w x = .ok y ∧ parts v' = (parts v).set n y ∧ sits s (tagOf v, n)) ∨
    parts v' = spoiltL (parts v) ∧ refs v' = refsL (parts v') ∧ ∀ n, ¬ sits s (tagOf v, n)) := by
  have one : ∀ {l : List Val} {n : Nat} {z : Base.Why} {f : List Val → Val}, (nth l n z).bind (fun u => (u.set w x).bind fun y => .ok (f (l.set n y))) = .ok v' → ∃ u y, l[n]? = some u ∧ u.set w x = .ok y ∧ v' = f (l.set n y) := by
    intro l n z f h
    obtain ⟨u, h1, h⟩ := Got.bind_ok h; obtain ⟨y, h2, h⟩ := Got.bind_ok h
    unfold nth at h1; split at h1
    · rename_i e; cases h1; cases h; exact ⟨u, y, e, h2, rfl⟩
    · cases h1
  cases v <;> cases s <;> simp only [Val.set, Val.sel, bind] at h <;> try (first | (cases h; done) | (simp at h; done))
  case alt.in_ t l i n raw =>
    by_cases e : t = i
    · simp only [e, ite_true] at h
      obtain ⟨u, y, h1, h2, rfl⟩ := one (f := fun l => .alt i l) h; exact ⟨by simp [tagOf, e], .inl ⟨n, u, y, h1, h2, rfl, by simp [sits, tagOf, e]⟩⟩
    · simp only [e, ite_false] at h
      split at h
      · cases h; exact ⟨rfl, .inr ⟨rfl, rfl, fun n => by simp [sits, tagOf, e]⟩⟩
      · cases h
  case tup.part l n => obtain ⟨u, y, h1, h2, rfl⟩ := one (f := .tup) h; exact ⟨rfl, .inl ⟨_, u, y, h1, h2, rfl, rfl⟩⟩
  case tup.idx l n => obtain ⟨u, y, h1, h2, rfl⟩ := one (f := .tup) h; exact ⟨rfl, .inl ⟨_, u, y, h1, h2, rfl, rfl⟩⟩
  case list.idx l m n => obtain ⟨u, y, h1, h2, rfl⟩ := one (f := fun l => .list l m) h; exact ⟨rfl, .inl ⟨_, u, y, h1, h2, rfl, rfl⟩⟩
  case alt.part t l n => obtain ⟨u, y, h1, h2, rfl⟩ := one (f := fun l => .alt t l) h; exact ⟨rfl, .inl ⟨_, u, y, h1, h2, rfl, rfl⟩⟩
  case own.part t l n => obtain ⟨u, y, h1, h2, rfl⟩ := one (f := fun l => .own t l) h; exact ⟨rfl, .inl ⟨_, u, y, h1, h2, rfl, rfl⟩⟩
/-- What lies somewhere in a value behind a write lay there before, or is in the new one. -/
theorem refAt_set {v x v' : Val} (h : v.set w x = .ok v') (hr : RefAt v' p r) : (RefAt v p r ∧ ¬ Covers w p) ∨ (Covers w p ∧ r ∈ refs x) := by
  induction w generalizing v v' p with
  | nil => cases h; exact .inr ⟨by cases p <;> trivial, have ⟨u, h1, _, h2⟩ := hr; refs_down h1 h2⟩
  | cons s w ih =>
    obtain ⟨u, h1, h2, h3⟩ := hr
    obtain ⟨ht, hk⟩ := set_parts h
    cases p with
    | nil =>
      cases h1
      rcases hk with ⟨n, u, y, h4, h5, h6, _⟩ | ⟨_, h7, _⟩
      · rw [h2] at h6
        have l1 := (List.getElem?_eq_some_iff.mp h4).1
        have l2 := congrArg List.length h6
        simp at l2; omega
      · rw [h7, h2] at h3; cases h3
    | cons q p =>
      obtain ⟨c, n⟩ := q
      by_cases hc : c = tagOf v'
      rotate_left
      · simp [down, hc] at h1
      simp only [down, ite_eq_left hc] at h1
      rcases hk with ⟨n', z, y, h4, h5, h6, h7⟩ | ⟨h6, _, h7⟩
      · rw [h6] at h1
        by_cases e : n' = n
        · subst e
          rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp h4).1] at h1
          rcases ih h5 ⟨u, h1, h2, h3⟩ with ⟨⟨u', g1, g2⟩, h8⟩ | h8
          · exact .inl ⟨⟨u', by simp only [down]; rw [ite_eq_left (hc.trans ht), h4]; exact g1, g2⟩, fun h => h8 h.2⟩
          · exact .inr ⟨⟨by rw [hc, ht]; exact h7, h8.1⟩, h8.2⟩
        · rw [List.getElem?_set_ne e] at h1
          refine .inl ⟨⟨u, by simp only [down]; rw [ite_eq_left (hc.trans ht)]; exact h1, h2, h3⟩, fun h => e ?_⟩
          have := h.1
          cases s <;> simp only [sits, Prod.mk.injEq] at h7 this
          · exact h7.trans this.symm
          · exact h7.trans this.symm
          · exact h7.2.trans this.2.symm
      · rw [h6] at h1
        cases e : (spoiltL (parts v))[n]? with
        | none => rw [e] at h1; cases h1
        | some y =>
          rw [e] at h1
          obtain ⟨z, g1, rfl⟩ := spoiltL_get e
          obtain ⟨y, g2, g3, g4⟩ := down_spoilt z h1
          exact .inl ⟨⟨y, by simp only [down]; rw [ite_eq_left (hc.trans ht), g1]; exact g2, g4 h2, by rw [← g3]; exact h3⟩, fun h => h7 n (by rw [← ht, ← hc]; exact h.1)⟩
theorem Wr.lookup (W : Wr c g ρ st a x st' q tw) (h : st.objs[o]? = some b) : ∃ b' : Obj, st'.objs[o]? = some b' ∧ b'.arena = b.arena ∧ b'.live = b.live ∧
    (o ≠ a.o ∧ b'.val = b.val ∨ o = a.o ∧ b.live = true ∧ b.val.set a.way x = .ok b'.val) := by
  obtain ⟨b', h1, h2, h3⟩ := (write_objs W.ok).2 _ _ h
  exact ⟨b', h1, h2, W.lasts _ _ _ h h1, h3⟩
/-- Nothing leads to where nothing is. -/
theorem safe_none {S : World} {T : Objs} (h : Leads st r) (hf : ∀ b, st.objs[a.o]? = some b → b.val = .none) : Safe S T tw a r := by
  intro eo
  obtain ⟨b, h1, _, ⟨y, h2, h3⟩, _⟩ := leads_iff.mp h
  rw [eo] at h1; rw [hf b h1] at h2
  cases hw : r.way with
  | nil => rw [hw] at h2; cases h2; exact absurd rfl h3
  | cons s w => rw [hw] at h2; cases s <;> simp [Val.get, Val.sel, Got.bind] at h2
/-- **A write keeps what the caller is promised**, if what it puts there is told. -/
theorem Wr.since (W : Wr c g ρ st a x st' q tw) (hc : Since g ρ st O)
    (ho : ∀ l u, (l, u) ∈ O → (∃ u', (l, u') ∈ O' ∧ (∀ m ∈ u.loans, m ∈ u'.loans) ∧ ((∀ w, u'.has ≠ .bad w) → (∀ w, u.has ≠ .bad w) ∧ Fre c st a q (turns g.S.D tw) u.loans)) ∨
      ∀ o p, PutAt g l o p → o = a.o ∧ Covers a.way p)
    (hn : a.o < g.start → g.kept a.o → (g.T a.o).node = false → ∀ r ∈ refs x, ∀ p, Covers a.way p → PutIn g ρ st' O' a.o p r) : Since g ρ st' O' := by
  have lead : ∀ {r}, Leads st r → RefT g.S g.T r → Safe g.S g.T tw a r → Leads st' r := fun h1 h2 h3 => leads_write W.mem W.ok W.lasts W.ty W.new h1 h2 h3
  refine ⟨fun o b0 h0 h1 h2 => ?_, fun r hr => ?_, hc.size⟩
  rotate_left
  · obtain ⟨h1, h2, h3, h4⟩ := hc.safe r hr
    obtain ⟨h5, h6⟩ := W.apart.safe a tw W.way rfl r hr
    exact ⟨h1, h2, h3, lead h4 h5 h6⟩
  obtain ⟨b, h3, h4, h5, h6, h7, h8⟩ := hc.old o b0 h0 h1 h2
  have lt : o < g.start := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp h0).1 hc.size
  obtain ⟨b', k1, k2, k3, k4⟩ := W.lookup h3
  have nn : (g.T o).node = false := by
    cases e : (g.T o).node
    · rfl
    · have := (W.mem.node _ _ h3).mp e; rw [h4] at this; cases this
  have old : ∀ p r, RefAt b.val p r → (o = a.o → ¬ Covers a.way p) → RefAt b0.val p r ∨ PutIn g ρ st' O' o p r := by
    intro p r hr hp
    have hrt : RefT g.S g.T r := mem_reft W.mem h3 (have ⟨u, e1, _, e2⟩ := hr; refs_down e1 e2)
    have fast : Fast g st r → Fast g st' r := fun h => h.imp id fun ⟨h1, h2⟩ => ⟨h1, lead h2 hrt (safe_plain h1.2)⟩
    refine (h8 p r hr).imp id (.imp (.imp id fast) fun ⟨l, m, e1, e2, e3, ⟨u, e5, e6⟩, e7⟩ => ?_)
    rcases ho l u e5 with ⟨u', g1, g2, g3⟩ | h
    · refine ⟨l, m, e1, e2, e3, ⟨u', g1, g2 m e6⟩, e7.imp fast fun ⟨e4, e7⟩ => ⟨e4, fun fine hot => ?_⟩⟩
      have g4 := g3 fun w => fine u' w g1
      have base := e7 (fun v w hv hw => ?_) hot
      · refine lead base hrt ?_
        rcases g4.2 with g4 | g4
        · exact safe_none base g4
        · exact tells_safe W.apart e3 W.way (.inl hot) (g4 m e6)
      · rcases ho l v hv with ⟨v', i1, _, i3⟩ | h
        · exact (i3 fun w => fine v' w i1).1 w hw
        · have := h o p e2; exact hp this.1 this.2
    · have := h o p e2; exact absurd this.2 (hp this.1)
  refine ⟨b', k1, k2.trans h4, k3.trans h5, fun e => ?_, fun nh => ?_, fun p r hr => ?_⟩
  · rcases k4 with ⟨_, k4⟩ | ⟨_, _, k4⟩
    · rw [k4]; exact h6 e
    · exact set_some k4 W.new.some
  · rcases k4 with ⟨_, k4⟩ | ⟨rfl, _, _⟩
    · rw [k4]; exact h7 nh
    · exact absurd (W.apart.hits a W.way lt h1).1 (nh _)
  · rcases k4 with ⟨k5, k4⟩ | ⟨rfl, _, k4⟩
    · exact old p r (k4 ▸ hr) fun e => absurd e k5
    · rcases refAt_set k4 hr with ⟨h9, h10⟩ | ⟨h9, h10⟩
      · exact old p r h9 fun _ => h10
      · exact .inr (hn lt h1 nn r h10 p h9)
/-! ## All of it -/
/-- What is known of marks and arenas, which has a proof of its own. -/
structure MarksOk (g : Call) (ρ : Env) (st : St) (f : Fact) : Prop where
  marks : ∀ l n v k a s, l.mark = some n → Lies g ρ st l v → .mark k a s ∈ v.owned → ∃ m ∈ f.marks, m.var = n ∧ Mark' g ρ st m a s
  made : ∃ m ∈ f.marks, m.var = START ∧ (∀ l v, l ≠ .raw → l ≠ .text → Lies g ρ st l v → ∀ r ∈ refs v, OfNode st r → g.start ≤ r.o → l ∈ m.young) ∧
    ∀ l x v, nameOf l = some x → Lies g ρ st l v → x ∈ m.sure → ∀ r ∈ refs v, OfNode st r → g.start ≤ r.o
  classes : ∀ l v a, l ≠ .raw → l ≠ .text → Lies g ρ st l v → ∀ r ∈ refs v, Of st a g.start r → ∃ m ∈ f.marks, isClass m.var = true ∧ l ∈ m.young ∧ (m.arenas = [] ∨ ∃ l t o, (l, t) ∈ m.arenas ∧ Is g ρ st l o ∧ a = arena o t)
  last : f.last = [] ∨ ∃ l t o, (l, t) ∈ f.last ∧ Is g ρ st l o ∧ st.last = arena o t
/-- `f` was known, and now `f'`: that says no more of all that is somewhere else, and what is said of the place where `x` goes is so of `x`. -/
structure Puts (c : Cx) (g : Call) (ρ : Env) (st st' : St) (a : Base.At) (x : Val) (q : Loan) (es : List Nat) (f f' : Fact) : Prop where
  size : ∀ y o, ρ.lookup y = some o → y < f'.vs.size
  there : ∀ y, (f'.vs.getD y {}).has = .full → ∃ o b, ρ.lookup y = some o ∧ st.objs[o]? = some b ∧ b.live = true
  else_ : ∀ y o, ρ.lookup y = some o → o ≠ a.o → (∀ v, Val' g ρ st v (f.vs.getD y {}) → Val' g ρ st v (f'.vs.getD y {})) ∧ ((f'.vs.getD y {}).has = .full ∨ (f'.vs.getD y {}).has = .maybe → Fre c st a q es (f'.vs.getD y {}).loans)
  here : ∀ y b', ρ.lookup y = some a.o → st'.objs[a.o]? = some b' → Val' g ρ st' b'.val (f'.vs.getD y {})
  /-- behind the references of the caller either only the new value lies now, or what is known there is only more -/
  outs : ∀ y d, (g.hot (.out y d) → ∀ v', Lies g ρ st' (.out y d) v' → ∀ r ∈ refs v', ∃ l, (l = loan (.out y (min (d + 1) 3)) true ∨ ∃ u, (Loc.out y d, u) ∈ f'.outs ∧ l ∈ u.loans) ∧ Good g ρ st' r l) ∨
    (∀ u, (.out y d, u) ∈ f.outs → ∃ u', (.out y d, u') ∈ f'.outs ∧ (∀ a ∈ u.loans, a ∈ u'.loans) ∧ ((∀ w, u'.has ≠ .bad w) → (∀ w, u.has ≠ .bad w) ∧ Fre c st a q es u.loans)) ∧
      (.out y d ∈ f.stale → .out y d ∈ f'.stale) ∧ (.out y d ∈ f'.renew → .out y d ∈ f.renew)
  far : ∀ y d, 2 ≤ d → (.out y d ∈ f.stale → .out y d ∈ f'.stale) ∧ (.out y d ∈ f'.renew → .out y d ∈ f.renew)
  glob : ∀ n, n = a.o ∧ a.way = [] ∨ (.glob n ∈ f.stale → .glob n ∈ f'.stale) ∧ (.glob n ∈ f'.renew → .glob n ∈ f.renew) ∧ (n ∈ f'.fresh → n ∈ f.fresh)
  newOuts : ∀ y d k, g.hot (.out y d) → g.outs y d k → k.o = a.o → Over a.way k.way → ∀ r ∈ refs x, ∃ l, (l = loan (.out y (min (d + 1) 3)) true ∨ ∃ u, (Loc.out y d, u) ∈ f'.outs ∧ l ∈ u.loans) ∧ Good g ρ st' r l
  globs : a.o < g.globs → ∀ r ∈ refs x, There st' r
  old : f'.old = f.old
  flags : ∀ p ∈ f'.flags, p ∈ f.flags ∧ ∀ o, ρ.lookup p.1 = some o → o ≠ a.o
  asked : f'.asked = none ∨ f'.asked = f.asked ∧ (f.asked ≠ none → ∀ p b, st.asked = some (p, b) → b.o ≠ a.o)
  nums : ∃ ν, numOf ρ st' ν ∧ Num.Holds f'.nums ν
  marks : MarksOk g ρ st' f'
  since : Since g ρ st' f'.outs
theorem Wr.var_else (W : Wr c g ρ st a x st' q tw) (ho : ∀ o, ρ.lookup y = some o → o ≠ a.o) : st'.var ρ y = .ok v → st.var ρ y = .ok v := by
  intro h
  obtain ⟨o, b', h1, h2, h3, rfl⟩ := var_ok _ _ h
  obtain ⟨b, g1, _, g2, g3⟩ := W.back h2
  rcases g3 with ⟨_, g3⟩ | ⟨g3, _⟩
  · simp [St.var, Env.obj, h1, St.read, St.obj, g1, ← g2, h3, bind, Got.bind, Val.get, g3]
  · exact absurd g3 (ho o h1)
/-- **What the judge knows is so behind a write.** -/
theorem Wr.cov (W : Wr c g ρ st a x st' q tw) (hc : Cov g ρ st f) (P : Puts c g ρ st st' a x q (turns g.S.D tw) f f') : Cov g ρ st' f' := by
  have r2 := P.old
  refine ⟨P.size, fun y h => ?_, fun y o b' hy hb' hli => ?_, fun y d v' hot hl r hr => ?_, P.marks.marks, P.marks.made, P.marks.classes, fun y l h => ?_, fun l v' n h1 hl h3 h4 r hr h5 => ?_, P.nums, P.marks.last, ?_, P.since⟩
  · obtain ⟨o, b, h1, h2, h3⟩ := P.there y h
    obtain ⟨b', h4, _, h5, _⟩ := W.lookup h2
    exact ⟨o, b', h1, h4, by rw [h5]; exact h3⟩
  · obtain ⟨b, g1, _, g2, g3⟩ := W.back hb'
    rcases g3 with ⟨g3, g4⟩ | ⟨rfl, _⟩
    · rw [g4]
      have := P.else_ y o hy g3
      exact W.val_else (this.1 _ (hc.vars y o b hy g1 (by rw [← g2]; exact hli))) (fun r hr => mem_reft W.mem g1 hr) this.2
    · exact P.here y b' hy hb'
  · rcases P.outs y d with hw | ⟨po, ps, pr⟩
    · obtain ⟨l, e1, e2, e3⟩ := hw hot v' hl r hr
      exact ⟨l, e1, e2, fun _ _ h => e3 (h.imp And.right id)⟩
    obtain ⟨k, b', h1, h2, h3, h4⟩ := hl
    obtain ⟨b, g1, _, g2, g3⟩ := W.back h2
    have old : ∀ v, b.val.get k.way = .ok v → r ∈ refs v → ∃ a, (a = loan (.out y (min (d + 1) 3)) true ∨ ∃ u, (Loc.out y d, u) ∈ f'.outs ∧ a ∈ u.loans) ∧ Tells g ρ a r ∧
        (.out y d ∉ f'.stale → (f'.old = true → OfNode st' r → .out y d ∈ f'.renew) → (∀ u w, (Loc.out y d, u) ∈ f'.outs → u.has ≠ .bad w) ∧ g.hot a.loc ∨ Firm g r → There st' r) := by
      intro v hv hr
      obtain ⟨l, e1, e2, e3⟩ := hc.outs y d v hot ⟨k, b, h1, g1, by rw [← g2]; exact h3, hv⟩ r hr
      have hrt := mem_reft W.mem g1 (coll_refs.get hv hr)
      have w1 : l = loan (.out y (min (d + 1) 3)) true ∨ ∃ u, (Loc.out y d, u) ∈ f'.outs ∧ l ∈ u.loans := by
        rcases e1 with e1 | ⟨u, hu, hl⟩
        · exact .inl e1
        · obtain ⟨u', hu', h5, _⟩ := po _ hu; exact .inr ⟨u', hu', h5 _ hl⟩
      refine ⟨l, w1, e2, fun q2 q3 q4 => ?_⟩
      have base := e3 (fun e => q2 (ps e)) (fun e o => pr (q3 (by rw [r2]; exact e) (W.ofNode.mpr o)))
      rcases q4 with ⟨q4, q5⟩ | q5
      · have hG : Good g ρ st r l := ⟨e2, fun h => base (h.imp (fun h => ⟨fun u w hu => by
          obtain ⟨u', hu', _, h5⟩ := po _ hu; exact (h5 fun w => q4 u' w hu').1 w, h⟩) id)⟩
        refine (W.good hG hrt ?_).2 (.inl q5)
        rcases e1 with rfl | ⟨u, hu, hl⟩
        · exact .inr fun _ _ _ => nohit_nil rfl
        · obtain ⟨u', hu', _, h5⟩ := po _ hu; exact (h5 fun w => q4 u' w hu').2.imp id fun h => h l hl
      · exact W.there (base (.inr q5)) hrt (safe_plain q5.2)
    rcases g3 with ⟨_, g4⟩ | ⟨g3, _, g4⟩
    · exact old v' (by rw [← g4]; exact h4) hr
    · rcases coll_refs.get_set g4 h4 hr with ⟨v, h5, h6⟩ | ⟨h5, h6⟩
      · exact old v h5 h6
      · obtain ⟨l, e1, e2, e3⟩ := P.newOuts y d k hot h1 g3 h5 r h6
        exact ⟨l, e1, e2, fun _ _ h => e3 (h.imp And.right id)⟩
  · obtain ⟨h1, h2⟩ := P.flags _ h
    have h3 := hc.flags y l h1
    cases l with
    | none => exact fun v hv => h3 v (W.var_else h2 hv)
    | some l =>
      intro n hn hn0 z hz
      obtain ⟨v, h4, h5⟩ := h3 n (W.var_else h2 hn) hn0 z hz
      obtain ⟨o, b, e1, e2, e3, rfl⟩ := var_ok _ _ h4
      obtain ⟨b', e4, _, e5, e6⟩ := W.lookup e2
      refine ⟨b'.val, by simp [St.var, Env.obj, e1, St.read, St.obj, e4, e5, e3, bind, Got.bind, Val.get], ?_⟩
      rcases e6 with ⟨_, e6⟩ | ⟨_, _, e6⟩
      · rw [e6]; exact h5
      · exact set_some e6 W.new.some
  · obtain ⟨o, b', h6, h7, h8, rfl⟩ := hl
    obtain ⟨b, g1, _, g2, g3⟩ := W.back h7
    have hl : Lies g ρ st (.glob n) b.val := ⟨o, b, h6, g1, by rw [← g2]; exact h8, rfl⟩
    have old : ¬(n = a.o ∧ a.way = [] ∧ l = .glob n) → r ∈ refs b.val → There st' r := by
      intro hne hr
      obtain ⟨z, e1, e2⟩ := W.tab.globs n _ hl r hr
      have kp : (l ∈ f.stale → l ∈ f'.stale) ∧ (l ∈ f'.renew → l ∈ f.renew) ∧ (l = .glob n → n ∈ f'.fresh → n ∈ f.fresh) := by
        rcases h1 with ⟨rfl, _⟩ | ⟨y, d, rfl, _, hd⟩
        · rcases P.glob n with ⟨e, e'⟩ | h
          · exact absurd ⟨e, e', rfl⟩ hne
          · exact ⟨h.1, h.2.1, fun _ => h.2.2⟩
        · exact ⟨(P.far y d hd).1, (P.far y d hd).2, fun e => by cases e⟩
      refine W.there (hc.stale l _ n (h1.imp (fun h => ⟨h.1, h.2.imp (kp.2.2 h.1) id⟩) id) hl h3 (fun e => h4 (kp.1 e)) r hr fun e o => ?_) (mem_reft W.mem g1 hr) (safe_plain (firm_of_still e2 (W.tab.only n z e1)).2)
      exact (h5 (by rw [r2]; exact e) (W.ofNode.mpr o)).imp (fun h => ⟨h.1, kp.2.2 h.1 h.2⟩) kp.2.1
    rcases g3 with ⟨g3, g4⟩ | ⟨g3, _, g4⟩
    · exact old (fun h => g3 (h6.1.trans h.1)) (by rw [← g4]; exact hr)
    · by_cases he : n = a.o ∧ a.way = [] ∧ l = .glob n
      · rw [he.2.1] at g4; cases g4; exact P.globs (by rw [← he.1]; exact h6.2) r hr
      rcases refs_set g4 hr with h | h
      · exact old he h
      · exact P.globs (by rw [← g3, h6.1]; exact h6.2) r h
  · rcases P.asked with e | ⟨e, h⟩
    · rw [e]; trivial
    · rw [e]
      have := hc.asked
      cases e' : f.asked with
      | none => trivial
      | some z =>
        obtain ⟨p, t, l⟩ := z
        rw [e'] at this
        obtain ⟨b, h1, h1', h2⟩ := this
        refine ⟨b, ?_, h1', fun ht => ?_⟩
        · have : st'.asked = st.asked := by have := W.ok; simp only [St.write, bind] at this; obtain ⟨_, _, h⟩ := Got.bind_ok this; obtain ⟨_, _, h⟩ := Got.bind_ok h; cases h; rfl
          rw [this]; exact h1
        · obtain ⟨t', l', h3, h4⟩ := h2 ht
          refine ⟨t', l', ?_, h4⟩
          obtain ⟨b1, g1, g2, g3⟩ := read_get h3
          obtain ⟨b', e4, _, e5, e6⟩ := W.lookup g1
          rcases e6 with ⟨_, e6⟩ | ⟨e6, _⟩
          · simp [St.read, St.obj, e4, e5, g2, bind, Got.bind, e6, g3]
          · exact absurd e6 (h (by rw [e']; simp) p b h1)
end Ku.Cover
