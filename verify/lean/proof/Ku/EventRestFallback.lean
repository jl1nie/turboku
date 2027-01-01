import Ku.EventPastAroundRest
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

theorem part_lend_rest_fallback_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {d : List Nat} {p : Place} {wr b : Bool} {t u : Ty} {l : List (Val × Ty × VF)}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d) (carry : Carried g ρ st l)
    (ty : ReadType c g ρ p t b)
    (full : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full)
    (path : .to ∉ p.way ∨ w.f.old = false)
    (ready : RestFallbackReady c g ρ st p (find p false c w).1 u wr)
    (ok : Ok c (defPartJ false false (.lend p wr .rest) c w).2)
    (numbers : ∃ ν, numOf ρ st ν ∧ Num.Holds (defPartJ false false (.lend p wr .rest) c w).2.f.nums ν) :
    Safe (Part.make st ρ none (.lend p wr .rest)) fun (v,s) =>
      AtCore c g ρ s (defPartJ false false (.lend p wr .rest) c w).2.f ∧ Live S g k ρ s d ∧
        Carried g ρ s (l ++ [(v,.slice u wr,(defPartJ false false (.lend p wr .rest) c w).1.v)]) := by
  have jEq : defPartJ false false (.lend p wr .rest) = lend p wr false .rest := rfl
  rw [jEq] at ok numbers ⊢
  obtain ⟨hr,ht,hi⟩ := ty
  let r := (find p false c w).1
  obtain ⟨lent,found,firm,hfull,_,loans⟩ := lend_core_exact h.tab h.typ h.cov hr ht path hi full (w := wr) (as := .rest) ok
  have cov := lent.cov h.cov numbers
  rcases found with stop | ⟨a,s,same,place,fnd⟩
  · simp [Part.make,St.find,stop,bind,Got.bind,Safe]
  · obtain ⟨v,read⟩ := found_read_core (h.typ.same same) fnd
    obtain ⟨i,n,around,window,source,text,paths⟩ := ready a s v place read
    let born := match a.since with | some n => n | _ => s.now
    have ⟨fit,said⟩ := rest_fallback_said (born := born) (h.typ.same same) (same.mem live.fine.mem) source window text paths firm hfull loans
    have actual : Part.make st ρ none (.lend p wr .rest) = .ok (.ref a.o a.way wr (some (i,n)) born false,s.coin.2.coin.2) := by
      simp only [Part.make,St.find,place,read,bind,Got.bind]
      change (actualAround s a).bind (fun q => .ok (match q with
        | some (w,n) => Val.ref a.o w wr (some (s.coin.1 % (n+1),s.coin.2.coin.1 % (n-s.coin.1 % (n+1)+1))) born false
        | none => Val.ref a.o a.way wr a.s born false,s.coin.2.coin.2)) = _
      rw [around,window]
      rfl
    rw [actual]
    have frame : Same st s.coin.2.coin.2 := (same.trans same_coin).trans same_coin
    have hm := (tri_lend_more (c := c) (m := w.f.more) (p := p) (wr := wr) (as := .rest)).spec w (.inl rfl) ok
    have more : More g ρ st (lend p wr false .rest false c w).2.f := by
      intro q hq
      rcases hm with e | e
      · exact h.more q (e.symm.trans hq)
      · rw [e] at hq; cases hq
    exact ⟨⟨frame.cov cov,h.typ.same frame,frame.tab h.tab,more.same frame⟩,live.same frame,
      carried_append (carry.same frame) fit (Ku.Event.same_said (same_coin.trans same_coin) said) hfull⟩

theorem dead_core_part_lend_rest_fallback_rule {S : World} {c : Cx} {k : Nat} {ρ : Env} {d : List Nat}
    {p : Place} {wr b : Bool} {t u : Ty} {w : W} {prior : List Judge.Got}
    (path : .to ∉ p.way ∨ w.f.old = false)
    (rules : ∀ g st, AtCore c g ρ st w.f → Live S g k ρ st d →
      ReadType c g ρ p t b ∧ RestFallbackReady c g ρ st p (find p false c w).1 u wr ∧
      ∃ ν, numOf ρ st ν ∧ Num.Holds (defPartJ false false (.lend p wr .rest) c w).2.f.nums ν) :
    DeadCorePartRule S c k false false ρ (.lend p wr .rest) (.slice u wr) d w prior := by
  intro g st l plan h live carry ok
  obtain ⟨ty,ready,num⟩ := rules g st h live
  have full : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full := fun _ root => lend_rest_root_full root rfl ok
  exact (part_lend_rest_fallback_core h live carry ty full path ready ok num).map fun (v,s) ⟨ha,hl,hc⟩ => ⟨g,Grown.refl _,ha,hl,hc⟩

#print axioms rest_fallback_said
#print axioms part_lend_rest_fallback_core
#print axioms dead_core_part_lend_rest_fallback_rule
end Ku.Event.Revised
