import Ku.GBack
/-! # G 21: what the callee puts somewhere, at any time of its call

`U`: the world at that time, with what was made since. The promise holds for each of them, by any names of variables, since nothing that is told
of a write or of a store names a variable (`StoresNoVar`). -/
namespace Ku.G
open Ku.Base Ku.Judge Ku.Cover Ku.Event Ku.Event.Revised
set_option autoImplicit true

section
variable {g : Call} {ρ : Env} {U : Objs}
theorem back_from {l0 : Loc} {k : Ref} (key : g.T k.o = U k.o) (hf : From { g with T := U } ρ l0 k) : From g ρ l0 k := by
  have up : ∀ {x d l}, ByOther { g with T := U } x d l k → ByOther g x d l k := fun h =>
    have := grown_byOther (g := { g with T := U }) (U := g.T) key h; this
  have sp : ∀ {l}, Spot { g with T := U } l k → Spot g l k := fun h => grown_spot (g := { g with T := U }) (U := g.T) key h
  cases l0 <;> simp only [From, Firm, ← key] at hf ⊢ <;> first | exact hf | exact hf.imp id fun ⟨l, a, b, s, d⟩ => ⟨l, up a, b, sp s, d⟩
theorem back_way {q : Loan} {b : Bool} {o : Nat} {way : List Sel} (le : Objs.le g.T U) (bound : o < g.T.n) (h : Way { g with T := U } ρ q b o way) : Way g ρ q b o way := by
  obtain ⟨k, t, r, h1, h2, h3, h4, h5, h6⟩ := h
  have key : g.T o = U o := (le.2 _ bound).symm
  exact ⟨k, t, r, back_from (by rw [h2]; exact key) h1, h2, h3, h4, by rw [key]; exact h5, h6⟩
theorem back_reaches {q : Loan} {o : Nat} {way : List Sel} (le : Objs.le g.T U) (bound : o < g.T.n) (h : Reaches { g with T := U } ρ q o way) : Reaches g ρ q o way :=
  have ⟨b, w0, rest, h1, h2⟩ := h; ⟨b, w0, rest, back_way le bound h1, h2⟩
theorem back_hard {o : Nat} (le : Objs.le g.T U) (bound : o < g.T.n) : Hard { g with T := U } o ↔ Hard g o := by
  unfold Hard; rw [show ({ g with T := U } : Call).T o = g.T o from le.2 _ bound]
end

section
variable {c c' : Cx} {g : Call} {k k' : Nat} {ρ ρ1 : Env} {st : St} {f : Fact} {d : List Nat} {l : List Nat} {vs : List Val} {used : List (Loc × List Loan)} {B : Loan → List Loan} {P : Nat → Nat → List Loan} {U : Objs}
local notation "g'" => entryCall c c' g st l vs
set_option quotPrecheck false in
local notation "gU" => ({ g with T := U } : Call)
set_option quotPrecheck false in
local notation "gK" => ({ entryCall c c' g st l vs with T := U } : Call)

/-- **Where the callee puts something, we know by a loan.** -/
theorem Enters.place_back (h : Enters c c' g k ρ st f d k' l vs used B) (le : Objs.le (g').T U) {l0 : Loc} {b : List Loan} (cov : Covers c g ρ st (firstOf l vs) { loc := l0 } b) {q : Loan} (e : q.loc = l0) (nv : ∀ x, l0 ≠ .var x)
    (hw : Way gK ρ1 q false o way) : ∃ z ∈ b, ∃ q' : Loan, q'.loc = z.loc ∧ Way gU ρ q' false o way := by
  obtain ⟨k0, u, r, h1, h2, h3, h4, h5, h6⟩ := id hw
  rw [e] at h1
  by_cases out : ∃ x e', l0 = .out x e'
  · obtain ⟨x, e', rfl⟩ := out
    have h5 : Sees g.S.D (U o).ty k0 u := h5
    obtain ⟨a, ha, hm⟩ := h.begins_back le (q := { loc := .out x e' }) rfl cov h1 (by rw [h2]; exact h5)
    rw [← h2] at h5
    have := way_then (g := gU) ha.1 h5 h6 h4
    rw [← h3, h2] at this
    exact ⟨_, hm, { a with way := S.join a.way q.way }, rfl, this⟩
  · have h7 := from_back (ρ := ρ) nv (fun x d e => out ⟨x, d, e⟩) h1
    have bl : b = [{ loc := l0 }] := by
      unfold Covers at cov
      cases l0 with
      | var x => exact absurd rfl (nv x)
      | out x d => exact absurd ⟨x, d, rfl⟩ out
      | _ => exact cov
    exact ⟨_, by rw [bl]; exact List.mem_singleton.mpr rfl, q, e, k0, u, r, by rw [e]; exact h7, h2, h3, h4, h5, h6⟩
/-- What is told of a reference leads to what was there before, or to where nothing turns into something else. -/
theorem Enters.old_or_firm (h : Enters c c' g k ρ st f d k' l vs used B) (cl : Clear c g) {m : Loan} (ht : Tells gU ρ m r) : r.o < st.objs.length ∨ Firm gU r := by
  obtain ⟨⟨k0, t, r0, h1, h2, h3, h4, h5, h6⟩, h7, h8⟩ := ht
  rcases from_cases h1 with ⟨x, _, g1, _⟩ | ⟨x, e, _, g1⟩ | ⟨x, e, l', e1, g1, g2⟩ | ⟨g1, g3, g2⟩
  · exact .inl (h2 ▸ h.live.var_bound g1)
  · exact .inl (h2 ▸ h.live.out_bound g1)
  · have nil : insides m.way = [] := List.eq_nil_iff_forall_not_mem.mpr fun n hn => cl.noin x e l' n g1 (by have := h8 (by rw [e1]; rfl) n hn; rw [e1] at this; exact this)
    exact .inr ⟨h2 ▸ g2.1, plain_from h3 h4 h5 h6 nil (by rw [← h2]; exact g2.2)⟩
  · exact .inr ⟨h2 ▸ g3, plain_from h3 h4 h5 h6 (h7 g1) (by rw [← h2]; exact g2)⟩
theorem still_back {m : Loan} (hs : Still m.loc) (ht : Tells gU ρ m r) : Tells gK ρ1 m r := by
  obtain ⟨⟨k0, t, r0, h1, h2⟩, h7, h8⟩ := ht
  refine ⟨⟨k0, t, r0, ?_, h2⟩, h7, fun _ n hn => by rw [h7 hs] at hn; cases hn⟩
  cases e : m.loc <;> rw [e] at hs h1 <;> first | exact h1 | exact hs.elim
/-- The names that are told of a write or of a place of the caller. -/
theorem listed_out {q : Loan} (clo : ∀ x y, cloB c' (.out x y) = false) (hq : Listed c' q) (ho : ∃ x e', q.loc = .out x e') : ∃ es, (q.loc, (if c'.exact q.loc = true then q.way else []), es) ∈ c'.said.writes := by
  obtain ⟨x, e', e⟩ := ho
  rcases hq with ⟨es, hq | hq | hq | hq⟩ | hq | hq
  · unfold Hit.of at hq; split at hq <;> cases hq
  · rw [e] at hq; cases hq
  · rw [e, clo] at hq; cases hq
  · exact ⟨_, hq⟩
  · rw [e] at hq; cases hq
  · rw [e] at hq; cases hq

/-- **Who is called gets the promise that it needs for what it puts somewhere.** -/
theorem Enters.puts_at (h : Enters c c' g k ρ st f d k' l vs used B) (cl : Clear c g) (pu : ∀ U, Objs.le g.T U → Puts c { g with T := U } ρ) (solo : ∀ x o, ρ.lookup x = some o → g.mine x = true) (flat : Flat c') (form : Form B P)
    (pas : Passed c c'.said B) (wro : Wrote c c'.said B) (sto : StoredTold c g ρ st c'.said (firstOf l vs) B) (far : ∀ l x d, l.loc = .out x d → FarL (B l)) (no : StoresNoVar c') (le : Objs.le (g').T U) : Puts c' gK ρ1 := by
  have vars := not_hard h.typ h.live solo
  have size := h.live.fine.mem.size
  have leU := h.up le
  have pu := pu U leU
  have hT : ∀ {o : Nat}, o < st.objs.length → U o = g.T o := fun lt => h.old_ty le lt
  have hard' : ∀ {o}, o < st.objs.length → (Hard gU o ↔ Hard g o) := fun lt => back_hard leU (size ▸ lt)
  have varT : ∀ {x : Nat} {o : Nat}, ρ.lookup x = some o → U o = g.T o := fun h1 => hT (h.live.var_bound h1)
  -- What is put there and where, here.
  have here : ∀ {l0 : Loc} {m : Loan}, (l0, m) ∈ c'.said.stores → ∀ {r}, Tells gK ρ1 m r → ∃ m', Tells gU ρ m' r ∧
      (∀ {q : Loan} {o : Nat} {way : List Sel}, q.loc = l0 → Way gK ρ1 q false o way → ∃ q' : Loan, Way gU ρ q' false o way ∧ q'.loc ≠ .text ∧ KeptW c q' m') ∧
      ∀ a ∈ B { loc := l0 }, KeptW c a m' := by
    intro l0 m hm r hr
    obtain ⟨bl, bm, s1, s2, s3, s4, s5⟩ := sto _ hm
    obtain ⟨m', hm', t⟩ := h.names_back le form pas s2 s4 (no _ _ hm).2 hr
    refine ⟨m', t, fun {q o way} e hw => ?_, fun a ha => (s5 a (s1 a ha)).2 m' hm'⟩
    obtain ⟨z, hz, q', e', w⟩ := h.place_back le s3 e (no _ _ hm).1 hw
    have := s5 z hz
    exact ⟨q', w, by rw [e']; exact this.1, by have := this.2 m' hm'; unfold KeptW at this ⊢; rw [e']; exact this⟩
  refine ⟨fun _ _ h => h, fun q o way hq e lt hw => have ⟨es, h1⟩ := listed_out h.clo hq e; ⟨_, h1, rfl, q, ρ1, rfl, fun e => by simp [e], back_reaches (g := g') le (Nat.lt_of_lt_of_le (size ▸ lt) entryT_le.1) hw⟩,
    fun x e m hm r hr => ?_, fun l0 m hm q a e hw r hr => ?_, fun l0 m hm q o way e hq hw y d k0 hot hk ho hov ne r hr => ?_, fun l0 m hm q a e hw r hr => ?_, fun y d k0 hk => ?_⟩
  · obtain ⟨m', t, _⟩ := here hm hr
    exact (h.old_or_firm cl t).symm
  · obtain ⟨m', t, pl, _⟩ := here hm hr
    obtain ⟨q', w, nt, kept⟩ := pl e hw
    show (U a.o).text = false ∨ (U a.o).node = true
    obtain ⟨k1, _, _, h1, h2, _⟩ := id w
    unfold KeptW at kept
    cases e1 : q'.loc with
    | var x =>
      rw [e1] at h1
      left; rw [← h2, varT h1.1]
      cases ht : (g.T k1.o).text with | false => rfl | true => exact absurd (.inr (.inl ht)) (vars x _ h1.1)
    | glob n =>
      rw [e1] at h1
      have lt : n < g.globs := h1.2.1
      have := h.live.globals_le; have := h.live.base_le
      left; rw [← h2, h1.1, hT (by omega)]; exact (h.own.kinds _ lt).2
    | node => rw [e1] at h1; right; rw [← h2]; exact h1.1
    | text => exact absurd e1 nt
    | raw => rw [e1] at h1; exact h1.elim
    | out x i => rw [e1] at kept; obtain ⟨w', hs⟩ := kept; exact pu.text _ _ hs q' a e1 w r (tells_same t rfl rfl)
  · refine Classical.byContradiction fun hh => ?_
    have old := h.outs_old hk
    rw [ho] at old
    have hh : ¬ Hard g' o := fun h1 => hh ((back_hard (g := g') le (Nat.lt_of_lt_of_le (size ▸ old) entryT_le.1)).mpr h1)
    have hw := back_reaches (g := g') le (Nat.lt_of_lt_of_le (size ▸ old) entryT_le.1) hw
    have out : ∃ x e', l0 = .out x e' := by
      obtain ⟨_, _, _, hw, _⟩ := hw; obtain ⟨k1, _, _, h1, h2, _⟩ := hw
      rw [e] at h1
      rcases from_cases h1 with ⟨x, e1, _⟩ | ⟨x, i, e1, _⟩ | ⟨x, i, _, e1, _⟩ | ⟨_, h1, _⟩
      · exact absurd e1 ((no _ _ hm).1 x)
      · exact ⟨x, i, e1⟩
      · exact ⟨x, i, e1⟩
      · exact absurd (h2 ▸ h1) hh
    obtain ⟨x, e', e1⟩ := out
    obtain ⟨es, hq⟩ := listed_out h.clo hq ⟨x, e', e.trans e1⟩
    obtain ⟨_, z, hz, reach⟩ := h.writes flat _ hq q ρ1 o way rfl (fun h => by simp [h]) ⟨x, e', e.trans e1⟩ hh hw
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
      obtain ⟨m', t, _, keep⟩ := here hm hr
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
      have reach' : Reaches gU ρ z o way := have ⟨b, w0, rest, h1, h2⟩ := reach; ⟨b, w0, rest, grown_way leU (size ▸ old) h1, h2⟩
      have := pu.apart _ _ kept z o way rfl (.inl ⟨_, told⟩) reach' v i k2 (g1 ▸ hoty) hk2 (i2.trans ho) (over_comm (over_cut (i3 ▸ over_comm hov))) (fun e => el (e.trans g1.symm)) r (tells_same t rfl rfl)
      exact hgh (ho ▸ (hard' old).mp this)
  · obtain ⟨m', t, pl, _⟩ := here hm hr
    obtain ⟨q', w, nt, kept⟩ := pl e hw
    have back : ∀ {L : List Loan}, (∀ n ∈ L, Still n.loc) → (∃ l' ∈ L, Tells gU ρ l' r) → ∃ l' ∈ L, Tells gK ρ1 l' r := by
      rintro L hL ⟨l', h1, h2⟩; exact ⟨l', h1, still_back (hL l' h1) h2⟩
    have kinds : a.o < g.globs → (U a.o).node = false := fun hg => by
      have := h.live.globals_le; have := h.live.base_le
      rw [hT (by omega)]; exact (h.own.kinds _ hg).1
    have all : (a.o < g.globs → ∃ l' ∈ (c.t.globs.getD a.o {}).loans, Tells gU ρ l' r) ∧ ((U a.o).node = true → ∃ l' ∈ c.t.nodes.loans, Tells gU ρ l' r) := by
      obtain ⟨k1, _, _, h1, h2, _⟩ := id w
      unfold KeptW at kept
      cases e1 : q'.loc with
      | var x =>
        rw [e1] at h1
        refine ⟨fun hg => absurd (.inl (h2 ▸ hg)) (vars x _ h1.1), fun hn => ?_⟩
        rw [← h2, varT h1.1] at hn
        exact absurd (.inr (.inr hn)) (vars x _ h1.1)
      | glob n =>
        rw [e1] at h1 kept
        rcases kept with ⟨w', hs⟩ | ⟨w', hs⟩
        · exact pu.tabs _ _ hs q' a e1 w r (tells_same t rfl rfl)
        · have en : a.o = n := h2.symm.trans h1.1
          exact ⟨fun _ => ⟨{ m' with w := w' }, by rw [en]; exact hs, tells_same t rfl rfl⟩, fun hn => by rw [kinds (en ▸ h1.2.1)] at hn; cases hn⟩
      | node =>
        rw [e1] at h1 kept
        rcases kept with ⟨w', hs⟩ | ⟨w', hs⟩
        · exact pu.tabs _ _ hs q' a e1 w r (tells_same t rfl rfl)
        · have h1 : (U k1.o).node = true ∧ _ := h1
          exact ⟨fun hg => (by have := kinds hg; rw [← h2, h1.1] at this; cases this), fun _ => ⟨{ m' with w := w' }, hs, tells_same t rfl rfl⟩⟩
      | text => exact absurd e1 nt
      | raw => rw [e1] at h1; exact h1.elim
      | out x i => rw [e1] at kept; obtain ⟨w', hs⟩ := kept; exact pu.tabs _ _ hs q' a e1 w r (tells_same t rfl rfl)
    rw [h.t]
    exact ⟨fun hg => back (fun n hn => h.tab.only _ n hn) (all.1 hg), fun hn => back (fun n hn => h.tab.onlyN n hn) (all.2 hn)⟩
  · match d with
    | 0 => exact hk.elim
    | _ + 1 => omega
#print axioms Enters.puts_at
end
end Ku.G
