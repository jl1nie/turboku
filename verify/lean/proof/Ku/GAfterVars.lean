import Ku.GAfterOld
/-! # G 26: what the variables of the caller have, and what lies behind its parameters, when a call is over -/
namespace Ku.G
open Ku.Base Ku.Judge Ku.Cover Ku.Event Ku.Event.Revised
set_option autoImplicit true

section
variable {c c' : Cx} {g : Call} {k k' : Nat} {ρ ρ1 : Env} {st s : St} {f F : Fact} {d : List Nat} {l : List Nat} {vs : List Val} {used : List (Loc × List Loan)} {B : Loan → List Loan} {P : Nat → Nat → List Loan} {U : Objs} {t : Ty} {v : Val}
set_option quotPrecheck false in
local notation "gU" => ({ g with T := U } : Call)
set_option quotPrecheck false in
local notation "gK" => ({ entryCall c c' g st l vs with T := U } : Call)
theorem free_one {L : List Loan} (h : FreeOf c c' B L) {a : Loan} (ha : a ∈ L) : FreeOf c c' B [a] := fun p hp z hz l hl => by
  cases List.mem_singleton.mp hl; exact h p hp z hz _ ha
theorem covers_over : ∀ {a b : List Sel} {p : List (Nat × Nat)}, Ku.Cover.Covers a p → Ku.Cover.Covers b p → Over a b
  | [], _, _, _, _ => over_nil
  | _ :: _, [], _, _, _ => over_comm over_nil
  | _ :: _, _ :: _, [], h, _ => h.elim
  | x :: a, y :: b, q :: p, h, h' => by
    have e : pos x = pos y := by
      have h1 := h.1; have h2 := h'.1
      cases x <;> cases y <;> simp only [sits] at h1 h2 <;> simp only [pos] <;> simp_all
    obtain ⟨r, h1 | h1⟩ := covers_over h.2 h'.2
    · exact ⟨r, .inl (.cons e h1)⟩
    · exact ⟨r, .inr (.cons e.symm h1)⟩
theorem free_start {l0 : Loc} {w : Bool} : FreeOf c c' B [loan l0 w] := fun p hp z hz l hl _ _ _ => by
  cases List.mem_singleton.mp hl; exact nohit_nil rfl

variable (A : After c c' g k ρ st f d k' l vs used B P U t v s)
include A
theorem After.is_var {x o : Nat} {l0 : Loc} {k0 : Ref} (hx : ρ.lookup x = some o) (h : From g ρ l0 k0) (e : k0.o = o) : l0 = .var x :=
  mine_from_unique A.enters.typ A.enters.live (A.solo x o hx) (x := x) (a := ⟨o, [], false, none, 0, false⟩) ⟨hx, rfl, rfl⟩ h e
theorem After.before {o : Nat} {b' : Obj} (lt : o < st.objs.length) (h : s.objs[o]? = some b') : ∃ b, st.objs[o]? = some b ∧ b'.live = b.live ∧ (b.val ≠ .none → b'.val ≠ .none) ∧
    ((∀ z, ¬ WroteObj c' g ρ st B o z) → ¬ Hard g o → b'.val = b.val) ∧
    ∀ p r, RefAt b'.val p r → RefAt b.val p r ∨ Leads s r ∧ (o < g.globs ∨ (¬ Hard g o ∧ PutHere c' g ρ U B o p r)) := by
  obtain ⟨b2, h1, h2⟩ := A.obj (List.getElem?_eq_getElem lt)
  rw [h] at h1; cases h1; exact ⟨_, List.getElem?_eq_getElem lt, h2⟩
/-- A variable that the callee writes had a value. -/
theorem After.same_var {x o : Nat} {b : Obj} (hx : ρ.lookup x = some o) (hb : st.objs[o]? = some b) (hv : b.val = .none) : ∀ z, ¬ WroteObj c' g ρ st B o z := by
  rintro z ⟨p, hp, hz, a, k0, _, ⟨⟨k1, _, _, h1, h2, _⟩, _⟩, eo, h3⟩
  have e := A.is_var hx h1 (h2.trans eo)
  have hot : g.hot a.loc := by rw [e]; exact A.enters.typ.hot _ (.inl (show c.f.mine.getD x true = true by rw [← A.enters.typ.mine x]; exact A.solo x o hx))
  obtain ⟨b1, h4, _, ⟨y, h5, h6⟩, _⟩ := leads_iff.mp (h3 (.inl hot))
  rw [eo, hb] at h4; cases h4
  rw [hv] at h5
  cases hw : k0.way with
  | nil => rw [hw] at h5; cases h5; exact h6 rfl
  | cons s w => rw [hw] at h5; cases s <;> simp [Val.get, Val.sel, Got.bind] at h5
theorem After.var (al : Alters c c' B f F) {x o : Nat} {b' : Obj} (hx : ρ.lookup x = some o) (hb : s.objs[o]? = some b') (live : b'.live = true) : Val' gU ρ s b'.val (F.vs.getD x {}) := by
  have lt := A.enters.live.var_bound hx
  have nh := A.vars x o hx
  obtain ⟨b, h1, h2, h3, h4, h5⟩ := A.before lt hb
  have hv := A.enters.cov.vars x o b hx h1 (h2.symm.trans live)
  obtain ⟨e1, e2, e3⟩ := al.vs x
  have nb : (∀ w, (F.vs.getD x {}).has ≠ .bad w) → (F.vs.getD x {}).has = (f.vs.getD x {}).has := fun n => e2.resolve_right fun ⟨w, h⟩ => n w h
  have bound : ∀ {p r}, RefAt b.val p r → r.o < st.objs.length := fun hr => A.enters.old h1 hr.refs
  have new : ∀ {p r}, PutHere c' g ρ U B o p r → ∃ l ∈ (F.vs.getD x {}).loans, Tells gU ρ l r := by
    rintro p r ⟨q, hq, z, hz, w, ⟨_, _, _, ⟨k1, _, _, i1, i2, _⟩, _⟩, _, m, hm, m', hm', ht⟩
    have := al.stored q hq z hz m hm m' hm'
    rw [A.is_var hx i1 i2] at this
    obtain ⟨m2, j1, j2, j3⟩ := this
    exact ⟨m2, j1, tells_same ht j2 j3⟩
  refine ⟨fun e => ?_, fun e => h3 (hv.full ((nb (fun w h => by rw [e] at h; cases h)).symm.trans e)), fun n r hr => ?_, fun q hq => ?_, fun e r hr => ?_⟩
  · have hn := hv.empty ((nb (fun w h => by rw [e] at h; cases h)).symm.trans e)
    rw [h4 (A.same_var hx h1 hn) nh]; exact hn
  · obtain ⟨p, hp⟩ := refAt_of _ hr
    rcases h5 p r hp with h | ⟨_, h | ⟨_, h⟩⟩
    · obtain ⟨a, i1, i2⟩ := hv.loans (fun w => by rw [← nb n]; exact n w) r h.refs
      exact ⟨a, e1 a i1, grown_tells A.up (A.enters.live.fine.mem.size ▸ bound h) i2⟩
    · exact absurd (.inl h) nh
    · exact new h
  · rcases A.gave.typ.typed.fits o b' hb with h | h
    · rw [h] at hq; simp [codesOf] at hq
    · exact absurd hq ((bare_fits (S := g.S) A.bare h).2 q)
  · have n : ∀ w, (F.vs.getD x {}).has ≠ .bad w := fun w h => by rw [h] at e; simp at e
    obtain ⟨p, hp⟩ := refAt_of _ hr
    rcases h5 p r hp with h | ⟨hl, h | ⟨_, h⟩⟩
    · obtain ⟨a, i1, i2, i3⟩ := hv.good (by rw [← nb n]; exact e) r h.refs
      refine ⟨a, e1 a i1, grown_tells A.up (A.enters.live.fine.mem.size ▸ bound h) i2, fun hot => A.there ?_⟩
      have hot := hot.imp id (A.firm_back (bound h)).mp
      exact A.leads i2 hot (free_one (e3 n) i1) (i3 hot r .here) (mem_reft A.enters.live.fine.mem h1 h.refs)
    · exact absurd (.inl h) nh
    · obtain ⟨a, i1, i2⟩ := new h; exact ⟨a, i1, i2, fun _ => A.there hl⟩
/-- What lies in a global variable leads to where the tables say. -/
theorem After.in_glob {x e n : Nat} {b' : Obj} {r : Ref} {k0 : Ref} (hk : g.outs x e k0) (eo : k0.o = n) (hn : n < g.globs) (hb : s.objs[n]? = some b') (live : b'.live = true) (hr : r ∈ refs b'.val) :
    Tells gU ρ (loan (.out x (min (e + 1) 3)) true) r := by
  obtain ⟨a, h1, h2⟩ := A.gave.tab.globs n b'.val ⟨n, b', ⟨rfl, hn⟩, hb, live, rfl⟩ r hr
  have hs := A.gave.tab.only n a h1
  have h2 : Tells gU ρ a r := by
    obtain ⟨⟨k1, t, r0, i1, i2⟩, i3, i4⟩ := h2
    refine ⟨⟨k1, t, r0, ?_, i2⟩, i3, fun _ m hm => by rw [i3 hs] at hm; cases hm⟩
    cases e : a.loc <;> rw [e] at hs i1 <;> first | exact i1 | exact hs.elim
  have near : g.near x (min (e + 1) 3) a := A.enters.own.shown x e k0 hk a (.inl ⟨by rw [eo]; exact hn, by show a ∈ (c.t.globs.getD k0.o {}).loans; rw [eo, ← A.enters.t]; exact h1⟩)
  have one := (A.puts g.T Objs.le_refl).one x e k0 hk
  obtain ⟨u, hu⟩ := refs_sees (A.gave.mem.fits n b' hb) hr
  have hu : Sees g.S.D (U r.o).ty r u := hu
  exact tells_out (g := gU) (l := loan (.out x (min (e + 1) 3)) true) (.inr ⟨a.loc, byOther_of (g := gU) near h2 hs, by omega, here_of_still h2 hs, firm_of_still h2 hs⟩) hu rfl fun h => h
theorem After.outs (al : Alters c c' B f F) {x e : Nat} {u : Val} (hot : g.hot (.out x e)) (hl : Lies gU ρ s (.out x e) u) : ∀ r ∈ refs u, ∃ a, (a = loan (.out x (min (e + 1) 3)) true ∨ ∃ u, (Loc.out x e, u) ∈ F.outs ∧ a ∈ u.loans) ∧ Tells gU ρ a r ∧
    (.out x e ∉ F.stale → (F.old = true → OfNode s r → .out x e ∈ F.renew) → (∀ u w, (Loc.out x e, u) ∈ F.outs → u.has ≠ .bad w) ∧ g.hot a.loc ∨ Firm gU r → There s r) := by
  intro r hr
  obtain ⟨k0, b', hk, hb, live, hg⟩ := hl
  have hk : g.outs x e k0 := hk
  have lt := A.enters.live.out_bound hk
  obtain ⟨b, h1, h2, h3, h4, h5⟩ := A.before lt hb
  obtain ⟨p, hp, hc⟩ := get_refAt hg hr
  rcases h5 p r hp with h | ⟨hl, h⟩
  · have bound : r.o < st.objs.length := A.enters.old h1 h.refs
    obtain ⟨ty, hty⟩ := A.typed x e k0 hk [] (.inl rfl)
    rw [List.append_nil] at hty
    obtain ⟨u0, i1, i2⟩ := refAt_get (A.enters.live.fine.mem.fits _ _ h1) hty h hc
    obtain ⟨a, j1, j2, j3⟩ := A.enters.cov.outs x e u0 hot ⟨k0, b, hk, h1, h2.symm.trans live, i1⟩ r i2
    refine ⟨a, j1.imp id fun ⟨u, hu, ha⟩ => have ⟨u', i1, i2, _⟩ := al.outs _ u hu; ⟨u', i1, i2 a ha⟩, grown_tells A.up (A.enters.live.fine.mem.size ▸ bound) j2, fun ns no hg => A.there ?_⟩
    have free : ((∀ u w, (Loc.out x e, u) ∈ F.outs → u.has ≠ .bad w) → FreeOf c c' B [a]) ∧ ((∀ u w, (Loc.out x e, u) ∈ F.outs → u.has ≠ .bad w) → ∀ u w, (Loc.out x e, u) ∈ f.outs → u.has ≠ .bad w) := by
      refine ⟨fun n => ?_, fun n u w hu => ?_⟩
      · rcases j1 with rfl | ⟨u, hu, ha⟩
        · exact free_start
        · obtain ⟨u', i1, _, i3⟩ := al.outs _ u hu
          exact free_one (i3 fun w => n u' w i1).2 ha
      · obtain ⟨u', i1, _, i3⟩ := al.outs _ u hu
        exact (i3 fun w => n u' w i1).1 w
    have firm := A.firm_back bound
    have l0 : Leads st r := j3 (fun h => ns (al.rest.2.1 _ h)) (fun _ h => absurd h A.was_node) (hg.imp (fun h => ⟨free.2 h.1, h.2⟩) firm.mp) r .here
    have rt := mem_reft A.enters.live.fine.mem h1 h.refs
    rcases hg with hg | hg
    · exact A.leads j2 (.inl hg.2) (free.1 hg.1) l0 rt
    · -- Where nothing turns into something else no write is asked for.
      obtain ⟨b1, q1, q2, q3, _⟩ := leads_iff.mp l0
      obtain ⟨b2, q4, q5, q6, _⟩ := A.obj q1
      have some : b1.val ≠ .none := by
        obtain ⟨y, h4, h5⟩ := q3
        intro e; rw [e] at h4
        cases hw : r.way with
        | nil => rw [hw] at h4; cases h4; exact h5 rfl
        | cons s w => rw [hw] at h4; cases s <;> simp [Val.get, Val.sel, Got.bind] at h4
      refine leads_still (U := U) A.enters.live.fine.mem l0 rt (firm.mp hg).2 q4 (q5.trans q2) ?_
      have := (A.gave.typ.typed.fits r.o b2 q4).resolve_left (q6 some)
      rw [show ({ entryCall c c' g st l vs with T := U } : Call).T r.o = g.T r.o from A.oldT bound] at this
      exact this
  · rcases h with h | ⟨hh, q, hq, z, hz, w, reach, cov, m, hm, m', hm', ht⟩
    · exact ⟨_, .inl rfl, A.in_glob hk rfl h hb live hp.refs, fun _ _ _ => A.there hl⟩
    · have stored := al.stored q hq z hz m hm m' hm'
      have out : ∃ y i, z.loc = .out y i := by
        obtain ⟨_, _, _, ⟨k1, _, _, i1, i2, _⟩, _⟩ := id reach
        rcases from_cases i1 with ⟨y, _, g1, _⟩ | ⟨y, i, e1, _⟩ | ⟨y, i, _, e1, _⟩ | ⟨_, g1, _⟩
        · have := A.enters.live.locals y _ g1
          rw [A.solo y _ g1, if_pos rfl] at this
          have := A.enters.live.outs_before _ _ _ hk
          omega
        · exact ⟨y, i, e1⟩
        · exact ⟨y, i, e1⟩
        · exact absurd (i2 ▸ g1) hh
      obtain ⟨y, i, e1⟩ := out
      rw [e1] at stored
      obtain ⟨m2, j1, j2, j3, ⟨u', j4, j5⟩⟩ := stored
      by_cases same : Loc.out y i = .out x e
      · rw [same] at j4
        exact ⟨m2, .inr ⟨u', j4, j5⟩, tells_same ht j2 j3, fun _ _ _ => A.there hl⟩
      · exfalso
        have reach' : Reaches gU ρ z k0.o w := have ⟨b, w0, rest, h1, h2⟩ := reach; ⟨b, w0, rest, grown_way A.up (A.enters.live.fine.mem.size ▸ lt) h1, h2⟩
        have ov : Over w k0.way := covers_over cov hc
        have := (A.puts U A.up).apart _ _ j1 z k0.o w e1 (.inl ⟨_, A.wro q hq z hz⟩) reach' x e k0 hot hk rfl ov (fun h => same h) r (tells_same ht j2 j3)
        exact hh ((A.hardU lt).mp this)
end
#print axioms After.var
#print axioms After.outs
end Ku.G
