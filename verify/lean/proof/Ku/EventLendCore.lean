import Ku.EventFindBeforeReset
import Ku.EventThereReady
import Ku.Lend
namespace Ku.Cover
open Ku.Base Ku.Judge
set_option autoImplicit true
set_option maxHeartbeats 2000000

variable {c : Cx} {g : Call} {ρ : Env} {st st' : St} {f f1 f2 : Fact} {a : Base.At} {r : Found} {t : Ty}

theorem tri_lend_core {p : Place} {w : Bool} {as : View} {b : Bool} (hb : Tab c g ρ st) (ht : TypCore c g ρ st) (hc : Cov g ρ st f) (hr : Rooted g ρ p.root) (hs : wayTy g.S.D (rootTy c p.root, false) p.way = some (t, b))
    (ready : Ku.Event.Revised.FindReady c g ρ st f p) (hi : ∀ i, .elem i ∈ p.way → okIdx c i) (hu : ∀ x, p.root = .var x → (f.vs.getD x {}).has = .full) :
    Tri c (fun w => w.f = f) (lend p w false as) fun G w' => Lent f w'.f ∧ ∃ r, Finds g ρ st p r t b ∧ (∀ l ∈ (viewed c.D as r).at_, Firmly c l) ∧ G.v.has = .full ∧ G.marks = [] ∧
      ∀ l ∈ (viewed c.D as r).at_, ∃ l' ∈ G.v.loans, l'.loc = l.loc ∧ l'.way = l.way := by
  unfold lend
  have find : Tri c (fun w => w.f = f) (Judge.find p) fun r w => w.f = f ∧ Finds g ρ st p r t b :=
    ready.elim (fun noTo => tri_find_no_to hb ht hc hr hs noTo hi hu) (fun late => tri_find_renewed hb ht hc hr hs late hi hu)
  refine tri_bind find fun r => by_read ?_
  have hw : ∀ r : Found, (if (w && as != .other && !false) = true then Hit.value else Hit.read) = if (w && as != .other) then .value else .read := fun _ => by simp
  refine tri_bind (Q := fun _ w' => (Lent f w'.f ∧ ∀ l ∈ (viewed c.D as r).at_, (Still l.loc → insides l.way = [])) ∧ Finds g ρ st p r t b) ?_ fun _ => ?_
  · have T : Tri c (fun w' => Lent f w'.f) ((viewed c.D as r).at_.forM (lendAt (if (w && as != .other && !false) = true then .value else .read) (viewed c.D as r).by_)) fun _ w' => Lent f w'.f ∧ ∀ l ∈ (viewed c.D as r).at_, (Still l.loc → insides l.way = []) := by
      rw [hw r]; exact tri_forM fun l _ => tri_lendAt
    exact (tri_pull (P := fun w' => Lent f w'.f) T fun h => T.post fun _ _ h' => ⟨h', h⟩).pre fun w h => ⟨by rw [h.1]; exact .refl, h.2⟩
  · let p0 : Prop := (∀ l ∈ (viewed c.D as r).at_, (Still l.loc → insides l.way = [])) ∧ Finds g ρ st p r t b
    have T : Tri c (fun w' => Lent f w'.f) ((viewed c.D as r).at_.forM insider) fun _ w' => Lent f w'.f ∧ ∀ l ∈ (viewed c.D as r).at_, (mineB c l.loc = false → ∀ m ∈ insides l.way, (l.loc, m) ∈ c.said.inner) := tri_forM fun l _ => tri_insider
    refine tri_bind ((tri_pull (p := p0) (P := fun w' => Lent f w'.f) T fun h => T.post (Q' := fun _ w' => (Lent f w'.f ∧ ∀ l ∈ (viewed c.D as r).at_, (mineB c l.loc = false → ∀ m ∈ insides l.way, (l.loc, m) ∈ c.said.inner)) ∧ p0) fun _ _ h' => ⟨h', h⟩).pre fun w h => ⟨h.1.1, h.1.2, h.2⟩) fun _ => ?_
    refine by_get fun w0 => ?_
    unfold ages
    refine tri_bind (Q := fun _ w' => w' = w0 ∧ (Lent f w'.f ∧ ∀ l ∈ (viewed c.D as r).at_, (mineB c l.loc = false → ∀ m ∈ insides l.way, (l.loc, m) ∈ c.said.inner)) ∧ p0) (by_read (by_get fun w1 => tri_pure fun w' h => h.2)) fun _ => tri_pure fun w' h => ?_
    obtain ⟨_, ⟨h1, h2⟩, h3, h4⟩ := h
    exact ⟨h1, r, h4, fun l hl => ⟨h3 l hl, h2 l hl⟩, rfl, rfl, fun l hl => ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, rfl, rfl⟩⟩

/-- `Finds`, where another place may have been found before (`St.find`). -/
def FindsFrom (g : Call) (ρ : Env) (st : St) (K : Option (Place × Base.At)) (p : Place) (r : Found) (t : Ty) (b : Bool) : Prop :=
  st.find ρ K p = .stop ∨ ∃ a st', Same st st' ∧ st.find ρ K p = .ok (a, st') ∧ FoundZ g ρ st' a r t b

theorem lend_val_from {K : Option (Place × Base.At)} {p : Place} {w : Bool} {as : View} {b : Bool} {G : Got} (ht : TypCore c g ρ st) (F : FindsFrom g ρ st K p r t b) (hv : Seeable as b t) (hl : ∀ l ∈ (viewed c.D as r).at_, Firmly c l) (hh : G.v.has = .full)
    (hG : ∀ l ∈ (viewed c.D as r).at_, ∃ l' ∈ G.v.loans, l'.loc = l.loc ∧ l'.way = l.way) (ok : (Part.lend p w as).make st ρ K = .ok (v, st')) : Same st st' ∧ v ≠ .none ∧ Val' g ρ st v G.v := by
  simp only [Part.make, bind] at ok
  obtain ⟨⟨a, s1⟩, h1, ok⟩ := Got.bind_ok ok; obtain ⟨x, h2, ok⟩ := Got.bind_ok ok
  rcases F with F | ⟨a', s1', hs, h3, F⟩
  · rw [F] at h1; cases h1
  rw [h1] at h3; cases h3
  dsimp only at ok
  have h2' := h2; rw [hs.read] at h2'
  -- Nothing but numbers that nobody knows is asked for.
  have key : ∃ s born, Same st st' ∧ v = .ref a.o a.way w s born false ∧ (Shows st a as b s ∨ Zero a ∧ s = some (0, 0)) := by
    have whole : ∀ s0, a.s = some s0 → b = true := fun s0 e => by
      rcases F with F | F
      · obtain ⟨_, _, _, h⟩ := F.here; cases b
        · rw [e] at h; exact h.elim
        · rfl
      · exact F.1
    have alone : a.s = none → b = false := fun e => by
      rcases F with F | F
      · obtain ⟨_, _, _, h⟩ := F.here; cases b
        · rfl
        · rw [e] at h; exact h.elim
      · rw [F.2.2.2] at e; cases e
    have zero : ∀ i n, a.s = some (i, n) → (∀ i' n', i ≤ i' → i' + n' ≤ i + n → (as = .one ∨ as = .all ∨ as = .cut) → Shows st a as b (some (i', n'))) := fun i n e i' n' h4 h5 h6 => by
      cases whole _ e; exact .sub h6 e h4 h5
    rcases hv with rfl | ⟨rfl | rfl, _⟩ <;> dsimp only at ok
    · simp only [Got.ok.injEq, Prod.mk.injEq] at ok; obtain ⟨rfl, rfl⟩ := ok
      refine ⟨_, _, hs, rfl, .inl ?_⟩
      cases e : a.s with
      | none => cases alone e; exact .one
      | some q => exact zero q.1 q.2 e q.1 q.2 (Nat.le_refl _) (Nat.le_refl _) (.inl rfl)
    · obtain ⟨⟨i, n⟩, h6, ok⟩ := Got.bind_ok ok
      simp only [Got.ok.injEq, Prod.mk.injEq] at ok; obtain ⟨rfl, rfl⟩ := ok
      refine ⟨_, _, hs, rfl, .inl ?_⟩
      cases e : a.s with
      | none =>
        rw [e] at h6; obtain ⟨m, h7, h8⟩ := Got.bind_ok h6; cases h8
        cases alone e; exact .all (.inl rfl) h2' h7 (by omega)
      | some q => rw [e] at h6; cases h6; exact zero i n e i n (Nat.le_refl _) (Nat.le_refl _) (.inr (.inl rfl))
    · obtain ⟨⟨i, n⟩, h6, ok⟩ := Got.bind_ok ok
      simp only [Got.ok.injEq, Prod.mk.injEq] at ok; obtain ⟨rfl, rfl⟩ := ok
      refine ⟨_, _, (hs.trans same_coin).trans same_coin, rfl, .inl ?_⟩
      have n1 : ∀ x y : Nat, x % (n + 1) + y % (n - x % (n + 1) + 1) ≤ n := fun x y => by
        have := Nat.mod_lt x (show 0 < n + 1 by omega); have := Nat.mod_lt y (show 0 < n - x % (n + 1) + 1 by omega); omega
      cases e : a.s with
      | none =>
        rw [e] at h6; obtain ⟨m, h7, h8⟩ := Got.bind_ok h6; cases h8
        cases alone e; exact .all (.inr rfl) h2' h7 (by have := n1 (s1.coin.1) (s1.coin.2.coin.1); omega)
      | some q => rw [e] at h6; cases h6; exact zero i n e _ _ (by omega) (by have := n1 (s1.coin.1) (s1.coin.2.coin.1); omega) (.inr (.inr rfl))
  obtain ⟨s, born, k1, rfl, k2⟩ := key
  refine ⟨k1, by simp, ⟨(fun e => by rw [hh] at e; cases e), (fun _ => by simp), fun _ r0 hr => ?_, by simp [codesOf], fun _ r0 hr => ?_⟩⟩
  all_goals
    have hr' := refs_one hr
    have hx : as = .one ∨ ∃ n u, t = .arr n u ∨ t = .list n u ∨ b = true := hv.imp id And.right
    have hi : ∀ l ∈ (viewed c.D as r).at_, (Still l.loc → insides l.way = []) ∧ (mineOf g l.loc = false → ∀ m ∈ insides l.way, (l.loc, m) ∈ g.inner) := fun l h => by
      obtain ⟨h4, h5⟩ := hl l h
      refine ⟨h4, fun e => by rw [ht.inner]; exact h5 (by rw [← e]; cases l.loc <;> simp only [mineB, mineOf, ht.mine])⟩
    rcases F with F | ⟨rfl, F⟩
    · rcases k2 with k2 | ⟨⟨z1, z2, z3⟩, rfl⟩
      · have F' : Found' g ρ st a r t b := ⟨by obtain ⟨v, g1, g2⟩ := F.here; exact ⟨v, by rw [← hs.read]; exact g1, g2⟩, F.ty, F.bare_, F.loan, fun b hb hn k hk => hs.there.mp (F.good b (by rw [hs.objs]; exact hb) hn k hk)⟩
        obtain ⟨l, g1, g2⟩ := shows_tells (w := w) (born := born) ht.D F' k2 hx hi
        obtain ⟨l', g3, g4, g5⟩ := hG l g1
        have g6 : Tells g ρ l' r0 := by rw [hr']; unfold Tells Way at g2 ⊢; rw [g4, g5]; exact g2
        first
          | exact ⟨l', g3, g6⟩
          | exact ⟨l', g3, g6, fun _ => by rw [hr']; exact shows_there F' k2 hx⟩
      · rw [z1, z2] at hr; simp [refs] at hr
    · obtain ⟨z1, z2, z3⟩ := F
      have : s = some (0, 0) := by
        rcases k2 with k2 | ⟨_, k2⟩
        · cases k2 with
          | sub _ e1 e2 e3 =>
            rw [z3] at e1; cases e1
            congr 2 <;> omega
        · exact k2
      rw [z1, z2, this] at hr; simp [refs] at hr

theorem lend_val_core {p : Place} {w : Bool} {as : View} {b : Bool} {G : Got} (ht : TypCore c g ρ st) (F : Finds g ρ st p r t b) (hv : Seeable as b t) (hl : ∀ l ∈ (viewed c.D as r).at_, Firmly c l) (hh : G.v.has = .full)
    (hG : ∀ l ∈ (viewed c.D as r).at_, ∃ l' ∈ G.v.loans, l'.loc = l.loc ∧ l'.way = l.way) (ok : (Part.lend p w as).make st ρ .none = .ok (v, st')) : Same st st' ∧ v ≠ .none ∧ Val' g ρ st v G.v :=
  lend_val_from (K := .none) ht F hv hl hh hG ok

end Ku.Cover
