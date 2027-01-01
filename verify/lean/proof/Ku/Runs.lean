import Ku.Shape
/-! # Running a program that fits its types leaves memory as it is typed

Part C: every event whose types fit (`Shape.ev`) keeps `Mem`; so do calls and what is cleaned up. -/
namespace Ku.Cover
set_option autoImplicit true
open Ku.Base Ku.Judge
variable {S : World} {T U : Objs} {st st' : St} {ρ : Env}
/-! ## Nothing but the oracle changes -/
theorem Same.mem (h : Same st st') (hm : Mem S T st) : Mem S T st' := ⟨by rw [h.objs]; exact hm.size, hm.first, hm.plain, by rw [h.objs]; exact hm.fits, by rw [h.objs]; exact hm.node, by rw [h.objs]; exact hm.text, hm.bare⟩
theorem ok_inj {a b : α} (h : Got.ok a = .ok b) : a = b := by injection h
theorem num_same (h : st.num v = .ok (n, st')) : Same st st' := by
  unfold St.num at h; split at h <;> try simp at h
  · rw [← h.2]; exact Same.rfl_
  · rw [← (Prod.mk.inj h).2] ; exact same_any
theorem at_same (h : st.at_ ρ more a l = .ok (a', st')) : Same st st' := by
  induction l generalizing st a with
  | nil => simp only [St.at_, Got.ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact Same.rfl_
  | cons s l ih =>
    have fin : ∀ {m : Nat} {b : Nat → Base.At}, (if m = 0 then .stop else st.coin.2.at_ ρ more (b st.coin.1) l) = .ok (a', st') → Same st st' := by
      intro m b h; split at h
      · simp at h
      · exact same_coin.trans (ih h)
    have ask : ∀ {st1 : St} {c : Prop} [Decidable c] {s : Bool} {b : Base.At}, Same st st1 → (if c then st1.at_ ρ more b l else if s = true then .bad .outside else .stop) = .ok (a', st') → Same st st' := by
      intro st1 c _ s b h1 h; split at h
      · exact h1.trans (ih h)
      · split at h <;> simp at h
    cases s with
    | part n => exact ih h
    | in_ => exact ih h
    | to =>
      simp only [St.at_, bind] at h
      obtain ⟨v, _, h⟩ := Got.bind_ok h
      split at h
      · exact ih h
      · simp at h
      · simp at h
    | elem i =>
      cases i with
      | near =>
        simp only [St.at_, bind] at h
        split at h
        · obtain ⟨v, _, h⟩ := Got.bind_ok h
          obtain ⟨n, _, h⟩ := Got.bind_ok h
          exact fin (b := fun k => { a with way := a.way.dropLast ++ [.idx (k % n)], s := .none }) h
        · exact ih h
      | any =>
        simp only [St.at_, bind] at h
        obtain ⟨v, _, h⟩ := Got.bind_ok h
        cases hs : a.s <;> simp only [hs] at h
        · obtain ⟨_, _, h⟩ := Got.bind_ok h
          obtain ⟨⟨f, n⟩, _, h⟩ := Got.bind_ok h
          exact fin (b := fun k => { a with way := a.way ++ [.idx (f + k % _)], s := .none }) h
        · obtain ⟨⟨f, n⟩, _, h⟩ := Got.bind_ok h
          exact fin (b := fun k => { a with way := a.way ++ [.idx (f + k % _)], s := .none }) h
      | last =>
        simp only [St.at_, bind] at h
        obtain ⟨v, _, h⟩ := Got.bind_ok h
        cases hs : a.s <;> simp only [hs] at h
        · obtain ⟨_, _, h⟩ := Got.bind_ok h
          obtain ⟨⟨f, n⟩, _, h⟩ := Got.bind_ok h
          dsimp only at h
          split at h
          · split at h
            · exact ih h
            · simp at h
          · simp at h
        · obtain ⟨⟨f, n⟩, _, h⟩ := Got.bind_ok h
          dsimp only at h
          split at h
          · split at h
            · exact ih h
            · simp at h
          · simp at h
      | lit k s =>
        simp only [St.at_, bind] at h
        obtain ⟨v, _, h⟩ := Got.bind_ok h
        cases hs : a.s <;> simp only [hs] at h
        · obtain ⟨_, _, h⟩ := Got.bind_ok h
          obtain ⟨⟨f, n⟩, _, h⟩ := Got.bind_ok h
          exact ask Same.rfl_ h
        · obtain ⟨⟨f, n⟩, _, h⟩ := Got.bind_ok h
          exact ask Same.rfl_ h
      | var x s =>
        simp only [St.at_, bind] at h
        obtain ⟨v, _, h⟩ := Got.bind_ok h
        cases hs : a.s <;> simp only [hs] at h
        · obtain ⟨_, _, h⟩ := Got.bind_ok h
          obtain ⟨⟨f, n⟩, _, h⟩ := Got.bind_ok h
          obtain ⟨w, _, h⟩ := Got.bind_ok h
          obtain ⟨⟨k, st1⟩, h1, h⟩ := Got.bind_ok h
          exact ask (num_same h1) h
        · obtain ⟨⟨f, n⟩, _, h⟩ := Got.bind_ok h
          obtain ⟨w, _, h⟩ := Got.bind_ok h
          obtain ⟨⟨k, st1⟩, h1, h⟩ := Got.bind_ok h
          exact ask (num_same h1) h
theorem place_ok (h : st.place ρ p more = .ok x) : ∃ o, (p.root = .glob o ∨ ∃ x, p.root = .var x ∧ ρ.lookup x = some o) ∧ st.at_ ρ more { o := o } p.way = .ok x := by
  simp only [St.place, bind] at h
  split at h
  · rename_i x e; obtain ⟨o, h1, h⟩ := Got.bind_ok h
    unfold Env.obj at h1; split at h1
    · rename_i e2; cases h1; exact ⟨_, .inr ⟨x, e, e2⟩, h⟩
    · simp at h1
  · rename_i g e; obtain ⟨o, h1, h⟩ := Got.bind_ok h; cases h1; exact ⟨g, .inl e, h⟩
theorem place_same (h : st.place ρ p more = .ok (a, st')) : Same st st' := by
  obtain ⟨o, _, h⟩ := place_ok h; exact at_same h
theorem ops_same (h : ops st op x y = (n, st')) : Same st st' := by
  have : Same st (ops st op x y).2 := by
    unfold ops; dsimp only; repeat' split
    all_goals first | exact Same.rfl_ | exact same_any | exact same_coin
  rw [h] at this; exact this
theorem eval_same {e : NumE} (h : e.eval st ρ = .ok (n, st')) : Same st st' := by
  induction e generalizing st n st' with
  | any => simp only [NumE.eval, Got.ok.injEq] at h; rw [← (Prod.mk.inj h).2]; exact same_any
  | lit => simp only [NumE.eval, Got.ok.injEq] at h; rw [← (Prod.mk.inj h).2]; exact Same.rfl_
  | at_ p =>
    simp only [NumE.eval, bind] at h
    obtain ⟨⟨a, s1⟩, h1, h⟩ := Got.bind_ok h; obtain ⟨v, _, h⟩ := Got.bind_ok h; obtain ⟨⟨m, s2⟩, h2, h⟩ := Got.bind_ok h
    simp only [Got.ok.injEq] at h; rw [← (Prod.mk.inj h).2]; exact ((place_same h1).trans (num_same h2)).trans same_saw
  | len p =>
    simp only [NumE.eval, bind] at h
    obtain ⟨⟨a, s1⟩, h1, h⟩ := Got.bind_ok h; obtain ⟨v, _, h⟩ := Got.bind_ok h
    split at h
    · simp only [Got.ok.injEq] at h; rw [← (Prod.mk.inj h).2]; exact place_same h1
    · obtain ⟨m, _, h⟩ := Got.bind_ok h; simp only [Got.ok.injEq] at h; rw [← (Prod.mk.inj h).2]; exact place_same h1
  | cut lo hi a ih =>
    simp only [NumE.eval, bind] at h
    obtain ⟨⟨m, s1⟩, h1, h⟩ := Got.bind_ok h; simp only [Got.ok.injEq] at h; rw [← (Prod.mk.inj h).2]; exact ih h1
  | bin op a b iha ihb =>
    unfold NumE.eval at h; simp only [bind] at h
    split at h <;> rename_i e <;> try (injection e; done)
    all_goals first | (cases e; done) | (injection e with e1 e2 e3; subst e1 e2 e3)
    all_goals (obtain ⟨⟨x, s1⟩, h1, h⟩ := Got.bind_ok h; have s1 := iha h1; dsimp only at h)
    all_goals first
      | (split at h
         · first | (simp at h; done) | (simp only [Got.ok.injEq] at h; rw [← (Prod.mk.inj h).2]; exact s1)
         · first
           | exact s1.trans (ihb h)
           | (obtain ⟨⟨y, s2⟩, h2, h⟩ := Got.bind_ok h; simp only [Got.ok.injEq] at h; rw [← (Prod.mk.inj h).2]; exact s1.trans (ihb h2)))
      | (obtain ⟨⟨y, s2⟩, h2, h⟩ := Got.bind_ok h; simp only [Got.ok.injEq] at h; exact (s1.trans (ihb h2)).trans (ops_same h))
theorem same_loses : Same st (st.loses v) := by unfold St.loses; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem same_sees : Same st (st.sees a v) := by unfold St.sees; split; exact same_saw.trans same_saw; exact same_saw
/-! ## Variables and global variables -/
/-- Each variable is an object of its type. -/
def EnvT (S : World) (T : Objs) (k : Nat) (ρ : Env) : Prop := ∀ x o, ρ.lookup x = some o → o < T.n ∧ (T o).ty = S.ty k x ∧ (T o).text = false
def GlobT (S : World) (T : Objs) : Prop := ∀ n, n < S.globs → n < T.n ∧ (T n).ty = S.glob n ∧ (T n).text = false
theorem EnvT.le (hl : Objs.le T U) (h : EnvT S T k ρ) : EnvT S U k ρ := fun x o e => have ⟨h1, h2, h3⟩ := h x o e; ⟨Nat.lt_of_lt_of_le h1 hl.1, by rw [hl.2 _ h1]; exact h2, by rw [hl.2 _ h1]; exact h3⟩
theorem GlobT.le (hl : Objs.le T U) (h : GlobT S T) : GlobT S U := fun n e => have ⟨h1, h2, h3⟩ := h n e; ⟨Nat.lt_of_lt_of_le h1 hl.1, by rw [hl.2 _ h1]; exact h2, by rw [hl.2 _ h1]; exact h3⟩
/-- The address of a place, of this type, and whether one may write there. -/
def AdrM (S : World) (T : Objs) (a : Base.At) (q : Ty × Bool × Bool) : Prop := Adr S T a q.1 q.2.1 ∧ Tx T a.o q.1 q.2.1 q.2.2
theorem AdrM.le (hl : Objs.le T U) (h : AdrM S T a q) : AdrM S U a q := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨⟨Nat.lt_of_lt_of_le h1 hl.1, ?_⟩, ?_⟩
  · rw [hl.2 _ h1]; exact h2
  · unfold Tx; rw [hl.2 _ h1]; exact h3
theorem way_wayM (h : Shape.way S k q l = some r) : wayM S.D q l = some r := by
  induction l generalizing q with
  | nil => exact h
  | cons s l ih =>
    obtain ⟨t, b, m⟩ := q
    simp only [Shape.way, Option.bind_eq_some_iff] at h
    obtain ⟨q1, h1, h2⟩ := h
    have : ∃ u c, stepTy S.D (t, b) s = some (u, c) ∧ q1 = (u, c, mutOn t m s) := by
      simp only [Shape.step] at h1; split at h1
      · simp only [Option.map_eq_some_iff] at h1; obtain ⟨⟨u, c⟩, h3, h4⟩ := h1; exact ⟨u, c, h3, h4.symm⟩
      · simp at h1
    obtain ⟨u, c, h3, rfl⟩ := this
    simp only [wayM, h3, Option.bind]; exact ih h2
theorem at_adr (hm : Mem S T st) (h : AdrM S T a q) (hw : Shape.way S k q l = some r) (ok : st.at_ ρ more a l = .ok (a', st')) : AdrM S T a' r := by
  obtain ⟨t, b, m⟩ := q; obtain ⟨u, c, n⟩ := r
  exact (at_typed hm h.1 h.2 (way_wayM hw) ok).2
theorem place_adr (hm : Mem S T st) (he : EnvT S T k ρ) (hg : GlobT S T) (h : Shape.place S k p = some q) (ok : st.place ρ p more = .ok (a, st')) : AdrM S T a q := by
  obtain ⟨o, h1, ok⟩ := place_ok ok
  simp only [Shape.place, Option.bind_eq_some_iff] at h; obtain ⟨t, h2, h3⟩ := h
  refine at_adr hm ?_ h3 ok
  have : o < T.n ∧ (T o).ty = t ∧ (T o).text = false := by
    rcases h1 with e | ⟨x, e, h1⟩ <;> rw [e] at h2
    · simp only [Shape.root] at h2; split at h2
      · rename_i e; cases h2; exact hg _ e
      · simp at h2
    · simp only [Shape.root, Option.some.injEq] at h2; subst h2; exact he x _ h1
  exact ⟨⟨this.1, by simp only [tyAt, this.2.1]⟩, .of this.2.2⟩
theorem way_app : Shape.way S k q (l ++ r) = (Shape.way S k q l).bind (Shape.way S k · r) := by
  induction l generalizing q with
  | nil => rfl
  | cons s l ih => simp only [List.cons_append, Shape.way, Option.bind_assoc]; congr; funext x; exact ih
/-- A place that was found before is still that place. -/
def AskT (S : World) (T : Objs) (k : Nat) (known : Option (Place × Base.At)) : Prop := ∀ p a, known = some (p, a) → ∀ q, Shape.place S k p = some q → AdrM S T a q
theorem AskT.le (hl : Objs.le T U) (h : AskT S T k n) : AskT S U k n := fun p a e q hq => (h p a e q hq).le hl
theorem AskT.none : AskT S T k none := fun _ _ e => by cases e
theorem find_same (h : st.find ρ known p = .ok (a, st')) : Same st st' := by
  unfold St.find at h; split at h
  · split at h
    · exact at_same h
    · exact place_same h
  · exact place_same h
theorem find_adr (hm : Mem S T st) (he : EnvT S T k ρ) (hg : GlobT S T) (hk : AskT S T k known) (h : Shape.place S k p = some q) (ok : st.find ρ known p = .ok (a, st')) : AdrM S T a q := by
  unfold St.find at ok; split at ok
  · rename_i p1 a1
    split at ok
    · rename_i hc
      obtain ⟨r, hr⟩ := List.isPrefixOf_iff_prefix.mp hc.2
      rw [← hr, List.drop_left] at ok
      simp only [Shape.place, ← hr, Option.bind_eq_some_iff, way_app] at h
      obtain ⟨t, h1, q1, h2, h3⟩ := h
      exact at_adr hm (hk p1 a1 rfl q1 (by simp only [Shape.place, hc.1, h1, Option.bind]; exact h2)) h3 ok
    · exact place_adr hm he hg h ok
  · exact place_adr hm he hg h ok
end Ku.Cover
