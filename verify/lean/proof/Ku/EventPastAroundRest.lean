import Ku.EventPastAround
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1500000

/-- The actual two random draws for rest always select a subinterval
of the parent's logical count, including the length-zero case. -/
theorem rest_interval_bound (x y n : Nat) : x % (n+1) + y % (n - x % (n+1) + 1) ≤ n := by
  have a := Nat.mod_lt x (show 0 < n+1 by omega)
  have b := Nat.mod_lt y (show 0 < n - x % (n+1) + 1 by omega)
  omega

/-- When the actual parent is known as an array/list, the subinterval
chosen by .rest is typed, live, and told by a loan of the actual
Judge's transformed result. The parent/loan-path correspondence is
an explicit local obligation, not an assumption on the entire event. -/
theorem rest_parent_said {c : Cx} {g : Call} {ρ : Env} {st : St} {a : Base.At}
    {r source : Found} {t u : Ty} {v : Val} {n i k born : Nat} {wr : Bool} {G : Judge.Got}
    (D : g.S.D = c.D) (inner : g.inner = c.said.inner)
    (mine : ∀ x, g.mine x = c.f.mine.getD x true)
    (mem : Mem g.S g.T st) (parent : Found' g ρ st a r t false)
    (kind : ∃ room, t = .arr room u ∨ t = .list room u)
    (read : st.read a = .ok v) (counted : count v = .ok n) (bound : i+k ≤ n)
    (text : (g.T a.o).text = true → wr = false)
    (paths : (viewed c.D .cut r).at_ = (viewed c.D .rest source).at_)
    (firm : ∀ l ∈ (viewed c.D .rest source).at_, Firmly c l)
    (full : G.v.has = .full)
    (loans : ∀ l ∈ (viewed c.D .rest source).at_, ∃ l' ∈ G.v.loans, l'.loc = l.loc ∧ l'.way = l.way) :
    Fits g.S false g.T (.ref a.o a.way wr (some (i,k)) born false) (.slice u wr) ∧
    Said g ρ st (.ref a.o a.way wr (some (i,k)) born false) (.slice u wr) G.v := by
  have shows : Shows st a .cut false (some (i,k)) := .all (.inr rfl) read counted bound
  have shape : .cut = View.one ∨ ∃ room u, t = .arr room u ∨ t = .list room u ∨ false = true := by
    right
    obtain ⟨room,ht⟩ := kind
    exact ⟨room,u,ht.elim Or.inl (fun e => .inr (.inl e))⟩
  have info : ∀ l ∈ (viewed c.D .cut r).at_, (Still l.loc → insides l.way = []) ∧
      (mineOf g l.loc = false → ∀ m ∈ insides l.way, (l.loc,m) ∈ g.inner) := by
    intro l hl
    rw [paths] at hl
    obtain ⟨f1,f2⟩ := firm l hl
    refine ⟨f1,fun h => ?_⟩
    rw [inner]; apply f2
    rw [← h]
    cases l.loc <;> simp [mineOf,mineB,mine]
  obtain ⟨q,hq,htell⟩ := shows_tells (w := wr) (born := born) D parent shows shape info
  rw [paths] at hq
  obtain ⟨q',hq',loc,way⟩ := loans q hq
  have tell : Tells g ρ q' ⟨a.o,a.way,wr,some (i,k),born,false⟩ := by
    unfold Tells Way at htell ⊢; rw [loc,way]; exact htell
  have there := shows_there (w := wr) (born := born) parent shows shape
  obtain ⟨obj,hb,_,_⟩ := read_get read
  have inBounds : a.o < g.T.n := by rw [← mem.size]; exact (List.getElem?_eq_some_iff.mp hb).1
  obtain ⟨u0,hr0,_,hfit⟩ := parent.here
  have bare : a.s = none := by cases e : a.s <;> simp_all
  rw [bare] at hfit
  obtain ⟨room,ht⟩ := kind
  have apt : tyAt g.S.D (g.T a.o).ty a.way = some (.arr room u) ∨ tyAt g.S.D (g.T a.o).ty a.way = some (.list room u) := by
    rw [hfit.1]; exact ht.elim (fun e => .inl (congrArg some e)) (fun e => .inr (congrArg some e))
  refine ⟨.slice inBounds apt (fun h => h) text,?_⟩
  refine ⟨⟨?_,by simp,?_,by simp [codesOf],?_⟩,?_⟩
  · intro h; rw [full] at h; cases h
  · intro _ ref hr; rw [refs_one hr]; exact ⟨q',hq',tell⟩
  · intro _ ref hr; rw [refs_one hr]; exact ⟨q',hq',tell,fun _ => there⟩
  · intro _ hv; have z := (some_false hv).1; cases z

#print axioms rest_interval_bound
#print axioms rest_parent_said
end Ku.Event.Revised
