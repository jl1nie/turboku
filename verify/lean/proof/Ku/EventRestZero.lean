import Ku.FAllMore
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1500000

/-- The reserved zero-length reference carries no reachable references.
The machine's special zero slice therefore fits every element type and
needs no loan witness from the checker. -/
theorem rest_zero_said {g : Call} {ρ : Env} {st : St} {u : Ty} {wr : Bool} {born : Nat} {G : Judge.Got}
    (full : G.v.has = .full) :
    Fits g.S false g.T (.ref 0 [] wr (some (0,0)) born false) (.slice u wr) ∧
    Said g ρ st (.ref 0 [] wr (some (0,0)) born false) (.slice u wr) G.v := by
  refine ⟨.zero,⟨⟨?_,by simp,?_,by simp [codesOf],?_⟩,?_⟩⟩
  · intro h; rw [full] at h; cases h
  · intro _ q hq; simp [refs] at hq
  · intro _ q hq; simp [refs] at hq
  · intro _ hv; have z := (some_false hv).1; cases z

def RestZeroReady (ρ : Env) (st : St) (p : Place) : Prop :=
  ∀ a s v, st.place ρ p = .ok (a,s) → s.read a = .ok v → Zero a

theorem part_lend_rest_zero_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {d : List Nat} {p : Place} {wr b : Bool} {t u : Ty} {l : List (Val × Ty × VF)}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d) (carry : Carried g ρ st l)
    (ty : ReadType c g ρ p t b)
    (full : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full)
    (path : FindReady c g ρ st w.f p)
    (ready : RestZeroReady ρ st p)
    (ok : Ok c (defPartJ false false (.lend p wr .rest) c w).2)
    (numbers : ∃ ν, numOf ρ st ν ∧ Num.Holds (defPartJ false false (.lend p wr .rest) c w).2.f.nums ν) :
    Safe (Part.make st ρ none (.lend p wr .rest)) fun (v,s) =>
      AtCore c g ρ s (defPartJ false false (.lend p wr .rest) c w).2.f ∧ Live S g k ρ s d ∧
        Carried g ρ s (l ++ [(v,.slice u wr,(defPartJ false false (.lend p wr .rest) c w).1.v)]) := by
  have jEq : defPartJ false false (.lend p wr .rest) = lend p wr false .rest := rfl
  rw [jEq] at ok numbers ⊢
  obtain ⟨hr,ht,hi⟩ := ty
  obtain ⟨lent,found,_,hfull,_,_⟩ := lend_core_exact h.tab h.typ h.cov hr ht path hi full (w := wr) (as := .rest) ok
  have cov := lent.cov h.cov numbers
  rcases found with stop | ⟨a,s,same,place,fnd⟩
  · simp [Part.make,St.find,stop,bind,Got.bind,Safe]
  · obtain ⟨v,read⟩ := found_read_core (h.typ.same same) fnd
    obtain ⟨obj,way,window⟩ := ready a s v place read
    let born := match a.since with | some n => n | _ => s.now
    have ⟨fit,said⟩ := rest_zero_said (g := g) (ρ := ρ) (st := s) (u := u) (wr := wr) (born := born) hfull
    have actual : Part.make st ρ none (.lend p wr .rest) = .ok (.ref 0 [] wr (some (0,0)) born false,s.coin.2.coin.2) := by
      simp only [Part.make,St.find,place,read,bind,Got.bind]
      rw [way,window,obj]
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

theorem dead_core_part_lend_rest_zero_rule {S : World} {c : Cx} {k : Nat} {ρ : Env} {d : List Nat}
    {p : Place} {wr b : Bool} {t u : Ty} {w : W} {prior : List Judge.Got}
    (path : ∀ (g : Call) (st : St), AtCore c g ρ st w.f → Live S g k ρ st d → FindReady c g ρ st w.f p)
    (rules : ∀ g st, AtCore c g ρ st w.f → Live S g k ρ st d →
      ReadType c g ρ p t b ∧ RestZeroReady ρ st p ∧
      ∃ ν, numOf ρ st ν ∧ Num.Holds (defPartJ false false (.lend p wr .rest) c w).2.f.nums ν) :
    DeadCorePartRule S c k false false ρ (.lend p wr .rest) (.slice u wr) d w prior := by
  intro g st l plan h live carry ok
  obtain ⟨ty,ready,num⟩ := rules g st h live
  have full : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full := fun _ root => lend_rest_root_full root rfl ok
  exact (part_lend_rest_zero_core h live carry ty full (path g st h live) ready ok num).map fun (v,s) ⟨ha,hl,hc⟩ => ⟨g,Grown.refl _,ha,hl,hc⟩

/-- The source inspection is local to the actual machine read; the
special zero case is included without a global nonzero assumption. -/
def RestReadyAll (c : Cx) (g : Call) (ρ : Env) (st : St) (p : Place) (r : Found) (u : Ty) (wr : Bool) : Prop :=
  ∀ a s v, st.place ρ p = .ok (a,s) → s.read a = .ok v →
    Zero a ∨ ((∃ b par ty value n, b.o = a.o ∧ actualAround s a = .ok (some (b.way,n)) ∧
      Found' g ρ s b par ty false ∧ (∃ room, ty = .arr room u ∨ ty = .list room u) ∧
      s.read b = .ok value ∧ count value = .ok n ∧
      ((g.T b.o).text = true → wr = false) ∧
      (viewed c.D .cut par).at_ = (viewed c.D .rest r).at_) ∨
     (∃ i n, actualAround s a = .ok none ∧ a.s = some (i,n) ∧ Found' g ρ s a r u true ∧
      ((g.T a.o).text = true → wr = false) ∧ r.at_ = (viewed c.D .rest r).at_))

theorem rest_ready_all_cases {c : Cx} {g : Call} {ρ : Env} {st : St} {p : Place} {r : Found} {u : Ty} {wr : Bool}
    (h : RestReadyAll c g ρ st p r u wr) : RestZeroReady ρ st p ∨ RestReady c g ρ st p r u wr := by
  by_cases exists_ : ∃ a s v, st.place ρ p = .ok (a,s) ∧ s.read a = .ok v
  · obtain ⟨a,s,v,hp,hv⟩ := exists_
    have same : ∀ a' s' v', st.place ρ p = .ok (a',s') → s'.read a' = .ok v' → a' = a ∧ s' = s ∧ v' = v := by
      intro a' s' v' hp' hv'
      rw [hp] at hp'
      have pair := Base.Got.ok.inj hp'
      have ⟨ha,hs⟩ := Prod.mk.inj pair
      subst a'; subst s'
      rw [hv] at hv'
      exact ⟨rfl,rfl,(Base.Got.ok.inj hv').symm⟩
    rcases h a s v hp hv with zero | nonzero
    · left; intro a' s' v' ha hv'
      obtain ⟨ha',hs',hv''⟩ := same a' s' v' ha hv'
      subst a'; exact zero
    · right; intro a' s' v' ha hv'
      obtain ⟨ha',hs',hv''⟩ := same a' s' v' ha hv'
      subst a'; subst s'; subst v'; exact nonzero
  · left; intro a s v hp hv; exact (exists_ ⟨a,s,v,hp,hv⟩).elim

theorem dead_core_part_lend_rest_all_rule {S : World} {c : Cx} {k : Nat} {ρ : Env} {d : List Nat}
    {p : Place} {wr b : Bool} {t u : Ty} {w : W} {prior : List Judge.Got}
    (path : ∀ (g : Call) (st : St), AtCore c g ρ st w.f → Live S g k ρ st d → FindReady c g ρ st w.f p)
    (rules : ∀ g st, AtCore c g ρ st w.f → Live S g k ρ st d →
      ReadType c g ρ p t b ∧ RestReadyAll c g ρ st p (find p false c w).1 u wr ∧
      ∃ ν, numOf ρ st ν ∧ Num.Holds (defPartJ false false (.lend p wr .rest) c w).2.f.nums ν) :
    DeadCorePartRule S c k false false ρ (.lend p wr .rest) (.slice u wr) d w prior := by
  intro g st l plan h live carry ok
  obtain ⟨ty,ready,num⟩ := rules g st h live
  have full : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full := fun _ root => lend_rest_root_full root rfl ok
  rcases rest_ready_all_cases ready with zero | other
  · exact (part_lend_rest_zero_core h live carry ty full (path g st h live) zero ok num).map fun (v,s) ⟨ha,hl,hc⟩ => ⟨g,Grown.refl _,ha,hl,hc⟩
  · rcases rest_ready_cases other with parent | fallback
    · exact (part_lend_rest_core h live carry ty full (path g st h live) parent ok num).map fun (v,s) ⟨ha,hl,hc⟩ => ⟨g,Grown.refl _,ha,hl,hc⟩
    · exact (part_lend_rest_fallback_core h live carry ty full (path g st h live) fallback ok num).map fun (v,s) ⟨ha,hl,hc⟩ => ⟨g,Grown.refl _,ha,hl,hc⟩

#print axioms rest_ready_all_cases
#print axioms dead_core_part_lend_rest_all_rule
#print axioms rest_zero_said
#print axioms part_lend_rest_zero_core
#print axioms dead_core_part_lend_rest_zero_rule
end Ku.Event.Revised
