import Ku.EventDefLendFull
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

/-- The concrete parent condition needed by an iterator rest. It
only concerns the actual selected source; it does not assume Said of
the returned value or its poststate. The compiler/Shape must establish
it for each relevant generated event. -/
def RestParentReady (c : Cx) (g : Call) (ρ : Env) (st : St) (p : Place) (r : Found) (u : Ty) (wr : Bool) : Prop :=
  ∀ a s v, st.place ρ p = .ok (a,s) → s.read a = .ok v →
    ∃ b par ty value n, b.o = a.o ∧ actualAround s a = .ok (some (b.way,n)) ∧
      Found' g ρ s b par ty false ∧ (∃ room, ty = .arr room u ∨ ty = .list room u) ∧
      s.read b = .ok value ∧ count value = .ok n ∧
      ((g.T b.o).text = true → wr = false) ∧
      (viewed c.D .cut par).at_ = (viewed c.D .rest r).at_

theorem lend_rest_split (p : Place) (wr : Bool) (as : View)
    (kind : as = .rest) :
    lend p wr false as false = (find p false >>= fun r => do
      let c ← read
      lendOneTail p wr (viewed c.D as r)) := by
  subst as; cases wr <;> rfl

theorem viewed_rest_bare_loan {c : Cx} {x : Nat} {as : View}
    (kind : as = .rest) :
    ∃ q, (viewed c.D as (bareVar c x)).at_ = [q] ∧ q.loc = .var x := by
  subst as
  exact ⟨_,rfl,rfl⟩

theorem lend_rest_root_full {c : Cx} {p : Place} {w : W} {wr : Bool} {x : Nat} {as : View}
    (root : p.root = .var x) (kind : as = .rest)
    (ok : Ok c (lend p wr false as false c w).2) :
    (w.f.vs.getD x {}).has = .full := by
  rw [lend_rest_split p wr as kind] at ok
  have t (r : Found) : Tri c (fun _ => False)
      (do let c ← read; lendOneTail p wr (viewed c.D as r)) (fun _ _ => False) :=
    by_read lendOneTail_mono
  have findOk : Ok c (find p false c w).2 := (t _).mono _ ok
  by_cases hway : p.way = []
  · obtain ⟨pr,pw⟩ := p
    dsimp only at root hway
    subst pr; subst pw
    have he := find_bare_var c w x
    have hFact := (find_f (c := c) (f := w.f) (p := ⟨.var x,[]⟩) (names := false)).spec w rfl findOk
    let r := viewed c.D as (bareVar c x)
    have tailOk : Ok c (lendOneTail ⟨.var x,[]⟩ wr r c (find ⟨.var x,[]⟩ false c w).2).2 := by
      change Ok c (lendOneTail ⟨.var x,[]⟩ wr (viewed c.D as (bareVar c x)) c (find ⟨.var x,[]⟩ false c w).2).2
      rw [← he]; exact ok
    have firstOk := (lendOneRest_mono (c := c) (p := ⟨.var x,[]⟩) (wr := wr) (r := r)).mono _ tailOk
    obtain ⟨q,hq,loc⟩ := viewed_rest_bare_loan (c := c) (x := x) kind
    change r.at_ = [q] at hq
    change Ok c (r.at_.forM (lendAt (if wr then .value else .read) r.by_) c _).2 at firstOk
    rw [hq] at firstOk
    change Ok c (lendAt (if wr then .value else .read) r.by_ q c (find ⟨.var x,[]⟩ false c w).2).2 at firstOk
    have actMono := tri_act (c := c) (a := q) (by_ := r.by_) (busy := none)
      (how := if wr then .value else .read) (F := fun _ => True) (G := fun _ => True) (fun _ _ _ => trivial)
    have actOk : Ok c (act q (if wr then .value else .read) r.by_ none c
      (usable x c (find ⟨.var x,[]⟩ false c w).2).2).2 := by
      simp only [lendAt,loc,usableAt,lone,bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure] at firstOk
      generalize hu : usable x c (find ⟨.var x,[]⟩ false c w).2 = u at firstOk ⊢
      obtain ⟨_,s⟩ := u
      dsimp only at firstOk ⊢
      generalize ha : act q (if wr then .value else .read) r.by_ none c s = a at firstOk ⊢
      cases a; exact firstOk
    have h := (tri_usable (c := c) (x := x) (P := fun u => u.f = w.f)).spec _ hFact (actMono.mono _ actOk)
    rw [h.1] at h; exact h.2
  · have okBegun := find_begun_ok findOk
    unfold begun at okBegun
    rw [root] at okBegun
    have hNE : p.way.isEmpty = false := by cases e : p.way <;> simp_all
    simp only [hNE,Bool.false_eq_true,ite_false] at okBegun
    have h := (tri_usable (c := c) (x := x) (P := fun u => u.f = w.f)).spec w rfl okBegun
    rw [h.1] at h; exact h.2

end Ku.Event.Revised
