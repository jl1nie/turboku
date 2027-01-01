import Ku.EventPastAssignSetup
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1500000

/-- The address partition, the mine-name injectivity already in Live,
and the variable type table exclude all other abstract locations from
a mine object's root. This includes the firm fallback of an out. -/
theorem mine_from_unique {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St} {d : List Nat}
    {x : Nat} {a b : Ref} {l : Loc}
    (ht : TypCore c g ρ st) (live : Live S g k ρ st d)
    (mine : g.mine x = true) (hfrom : From g ρ (.var x) a)
    (other : From g ρ l b) (same : b.o = a.o) : l = .var x := by
  have lookup : ρ.lookup x = some a.o := hfrom.1
  have local_ : g.start ≤ a.o := live.mine_after lookup mine
  have globBound := live.globals_le
  have node : (g.T a.o).node = false := (ht.vars x a.o lookup).2
  have text : (g.T a.o).text = false := (live.fine.env x a.o lookup).2.2
  cases l with
  | var y =>
    have hy : ρ.lookup y = some a.o := by rw [← same]; exact other.1
    by_cases my : g.mine y = true
    · exact congrArg Loc.var (live.inj y x a.o my mine hy lookup)
    · have before := live.locals y a.o hy
      simp only [Bool.not_eq_true] at my
      simp only [my,Bool.false_eq_true,ite_false] at before
      omega
  | glob n =>
    obtain ⟨eq,bound,_,_⟩ := other
    omega
  | text =>
    have ht' := other.1
    rw [same,text] at ht'
    cases ht'
  | node =>
    have hn := other.1
    rw [same,node] at hn
    cases hn
  | out y e =>
    rcases other with direct | ⟨_,_,_,_,firm⟩
    · have before := live.outs_before y e b direct
      omega
    · rcases firm.1 with global | isText | isNode
      · omega
      · rw [same,text] at isText; cases isText
      · rw [same,node] at isNode; cases isNode
  | raw => exact other.elim

/-- The two remaining caller-entry properties are independent of the
written variable or event. They belong to G, not a per-write Apart
assumption. -/
structure ApartEntry (c : Cx) (g : Call) : Prop where
  safe : ∀ r, g.safe r → RefT g.S g.T r ∧ r.o < g.start ∧ r.o < g.T.n
  one : ∀ x d k k', c.exact (.out x d) = true → g.outs x d k → g.outs x d k' → k = k' ∧ d < 2
  noin : ∀ x d l m, g.firm x d l → (.out x d, m) ∉ g.inner

theorem ApartEntry.grow {c : Cx} {g : Call} {U : Objs} (h : ApartEntry c g) (le : Objs.le g.T U) : ApartEntry c {g with T := U} :=
  ⟨fun r hr => by
    obtain ⟨h1,h2,h3⟩ := h.safe r hr
    refine ⟨?_,h2,Nat.lt_of_lt_of_le h3 le.1⟩
    unfold RefT at h1 ⊢
    show ∀ e, Ext r e → ∃ t, tyAt g.S.D (U r.o).ty (r.way ++ e) = some t
    rw [le.2 _ h3]; exact h1,h.one,h.noin⟩

theorem apart_mine {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St} {d : List Nat}
    {x : Nat} {es : List Nat} (ht : TypCore c g ρ st) (live : Live S g k ρ st d)
    (mine : g.mine x = true) (entry : ApartEntry c g) : Apart c g ρ {loc := .var x} es := by
  have high : ∀ a : Base.At, Way g ρ {loc := .var x} false a.o a.way → ¬ a.o < g.start := by
    rintro a ⟨k, _, _, h, e, _⟩ lt
    have := live.locals x k.o h.1
    rw [mine, ite_eq_left rfl, e] at this; omega
  refine ⟨fun a h lt => absurd lt (high a h),fun a _ h _ r hr => ⟨(entry.safe r hr).1, fun e => absurd (e ▸ (entry.safe r hr).2.1) (high a h)⟩,?_,?_,?_,entry.one,entry.noin,?_,?_⟩
  · intro y a my ha l b hb eq
    exact mine_from_unique ht live my ha hb eq
  · intro y a ha b hb eq
    have h := mine_from_unique ht live mine hb ha eq.symm
    exact h.symm
  · intro y a eq ha l b _ hb same
    cases eq
    exact mine_from_unique ht live mine ha hb same
  · intro h
    simp [mineOf,mine] at h
  · intro h
    simp [mineOf,mine] at h

structure AssignEntrySetup (c : Cx) (g : Call) (k : Nat) (ρ : Env) (st : St)
    (w : W) (x : Nat) (v : Val) (G : Judge.Got) (d : List Nat) : Prop where
  mine : g.mine x = true
  bound : x < w.f.vs.size
  notDead : ∀ o, ρ.lookup x = some o → x ∉ d
  arena : ∀ o, ρ.lookup x = some o → NoLiveArenaAt st o
  entry : ApartEntry c g
  oldAside : ρ.lookup x = none → Aside (newVarG g k x) ρ st w.f
  newAside : ρ.lookup x = none → Aside (newVarG g k x) (newEnv ρ st x) (newSt st v) (gets x G c w).2.f
  existingAside : ∀ s, Base.set st ρ x v = .ok (s,ρ) → Aside g ρ s (gets x G c w).2.f

theorem assign_entry_setup_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {x : Nat} {v : Val} {G : Judge.Got} {d : List Nat}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (fit : Fits g.S false g.T v (g.S.ty k x)) (ready : ScalarReady (g.S.ty k x) v)
    (world : g.S.ty k x = handTy c x)
    (said : Said g ρ st v (handTy c x) G.v) (full : G.v.has = .full)
    (rule : AssignEntrySetup c g k ρ st w x v G d) (ok : Ok c (gets x G c w).2) :
    Safe (Base.set st ρ x v) fun (s,r) =>
      ∃ g', Grown g g' ∧ s.var r x = .ok v ∧ AtCore c g' r s (gets x G c w).2.f ∧ Live S g' k r s d := by
  have setup : AssignSetup c g k ρ st w x v G d :=
    ⟨rule.mine,rule.bound,rule.notDead,rule.arena,apart_mine h.typ live rule.mine rule.entry,
      rule.oldAside,rule.newAside,rule.existingAside⟩
  exact assign_setup_core h live fit ready world said full setup ok

end Ku.Event.Revised
