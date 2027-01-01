import Ku.EventPastAround
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1500000

/-- The no-index rest branch simply returns the source window. Its
existing bare-slice proof supplies the already-valid bounds; only the
correspondence with the actual rest loan path is required. -/
theorem rest_fallback_said {c : Cx} {g : Call} {ρ : Env} {st : St} {a : Base.At}
    {r source : Found} {u : Ty} {i n born : Nat} {wr : Bool} {G : Judge.Got}
    (ht : TypCore c g ρ st) (mem : Mem g.S g.T st)
    (found : Found' g ρ st a r u true) (window : a.s = some (i,n))
    (text : (g.T a.o).text = true → wr = false)
    (paths : r.at_ = (viewed c.D .rest source).at_)
    (firm : ∀ l ∈ (viewed c.D .rest source).at_, Firmly c l)
    (full : G.v.has = .full)
    (loans : ∀ l ∈ (viewed c.D .rest source).at_, ∃ l' ∈ G.v.loans, l'.loc = l.loc ∧ l'.way = l.way) :
    Fits g.S false g.T (.ref a.o a.way wr (some (i,n)) born false) (.slice u wr) ∧
    Said g ρ st (.ref a.o a.way wr (some (i,n)) born false) (.slice u wr) G.v := by
  have shows : Shows st a .one true (some (i,n)) := .sub (.inl rfl) window (Nat.le_refl _) (Nat.le_refl _)
  have info : ∀ l ∈ (viewed c.D .one r).at_, (Still l.loc → insides l.way = []) ∧
      (mineOf g l.loc = false → ∀ m ∈ insides l.way, (l.loc,m) ∈ g.inner) := by
    intro l hl
    change l ∈ r.at_ at hl
    rw [paths] at hl
    obtain ⟨f1,f2⟩ := firm l hl
    refine ⟨f1,fun h => ?_⟩
    rw [ht.inner]; apply f2
    rw [← h]
    cases l.loc <;> simp [mineOf,mineB,ht.mine]
  obtain ⟨q,hq,htell⟩ := shows_tells (w := wr) (born := born) ht.D found shows (.inl rfl) info
  change q ∈ r.at_ at hq
  rw [paths] at hq
  obtain ⟨q',hq',loc,way⟩ := loans q hq
  have tell : Tells g ρ q' ⟨a.o,a.way,wr,some (i,n),born,false⟩ := by
    unfold Tells Way at htell ⊢; rw [loc,way]; exact htell
  have there := shows_there (w := wr) (born := born) found shows (.inl rfl)
  obtain ⟨v,read,_,_⟩ := found.here
  obtain ⟨obj,hb,_,_⟩ := read_get read
  have inBounds : a.o < g.T.n := by rw [← mem.size]; exact (List.getElem?_eq_some_iff.mp hb).1
  obtain ⟨ty,room,hty,hkind⟩ := here_bare found.here
  have apt : tyAt g.S.D (g.T a.o).ty a.way = some (.arr room u) ∨ tyAt g.S.D (g.T a.o).ty a.way = some (.list room u) := by
    rw [hty]; exact hkind.elim (fun e => .inl (congrArg some e)) (fun e => .inr (congrArg some e))
  refine ⟨.slice inBounds apt (fun h => h) text,?_⟩
  refine ⟨⟨?_,by simp,?_,by simp [codesOf],?_⟩,?_⟩
  · intro h; rw [full] at h; cases h
  · intro _ ref hr; rw [refs_one hr]; exact ⟨q',hq',tell⟩
  · intro _ ref hr; rw [refs_one hr]; exact ⟨q',hq',tell,fun _ => there⟩
  · intro _ hv; have z := (some_false hv).1; cases z

/-- The actual no-index source is a valid bare window. This is an
E/I source-shape condition, not a claim about the returned value. -/
def RestFallbackReady (c : Cx) (g : Call) (ρ : Env) (st : St) (p : Place) (r : Found) (u : Ty) (wr : Bool) : Prop :=
  ∀ a s v, st.place ρ p = .ok (a,s) → s.read a = .ok v →
    ∃ i n, actualAround s a = .ok none ∧ a.s = some (i,n) ∧
      Found' g ρ s a r u true ∧ ((g.T a.o).text = true → wr = false) ∧
      r.at_ = (viewed c.D .rest r).at_

end Ku.Event.Revised
