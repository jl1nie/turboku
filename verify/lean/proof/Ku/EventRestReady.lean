import Ku.EventRestFallback
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1500000

/-- Each of the two source-shape rules can be chosen on the actual
machine read. The machine's place/read are deterministic, so one
choice suffices for a fixed state; no future result is assumed. -/
def RestReady (c : Cx) (g : Call) (ρ : Env) (st : St) (p : Place) (r : Found) (u : Ty) (wr : Bool) : Prop :=
  ∀ a s v, st.place ρ p = .ok (a,s) → s.read a = .ok v →
    ((∃ b par ty value n, b.o = a.o ∧ actualAround s a = .ok (some (b.way,n)) ∧
      Found' g ρ s b par ty false ∧ (∃ room, ty = .arr room u ∨ ty = .list room u) ∧
      s.read b = .ok value ∧ count value = .ok n ∧
      ((g.T b.o).text = true → wr = false) ∧
      (viewed c.D .cut par).at_ = (viewed c.D .rest r).at_) ∨
     (∃ i n, actualAround s a = .ok none ∧ a.s = some (i,n) ∧ Found' g ρ s a r u true ∧
      ((g.T a.o).text = true → wr = false) ∧ r.at_ = (viewed c.D .rest r).at_))

theorem rest_ready_cases {c : Cx} {g : Call} {ρ : Env} {st : St} {p : Place} {r : Found} {u : Ty} {wr : Bool}
    (h : RestReady c g ρ st p r u wr) : RestParentReady c g ρ st p r u wr ∨ RestFallbackReady c g ρ st p r u wr := by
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
    rcases h a s v hp hv with parent | fallback
    · left; intro a' s' v' ha hv'
      obtain ⟨ha',hs',hv''⟩ := same a' s' v' ha hv'
      subst a'; subst s'; subst v'; exact parent
    · right; intro a' s' v' ha hv'
      obtain ⟨ha',hs',hv''⟩ := same a' s' v' ha hv'
      subst a'; subst s'; subst v'; exact fallback
  · left; intro a s v hp hv
    exact (exists_ ⟨a,s,v,hp,hv⟩).elim

theorem dead_core_part_lend_rest_ready_rule {S : World} {c : Cx} {k : Nat} {ρ : Env} {d : List Nat}
    {p : Place} {wr b : Bool} {t u : Ty} {w : W} {prior : List Judge.Got}
    (path : .to ∉ p.way ∨ w.f.old = false)
    (rules : ∀ g st, AtCore c g ρ st w.f → Live S g k ρ st d →
      ReadType c g ρ p t b ∧ RestReady c g ρ st p (find p false c w).1 u wr ∧
      ∃ ν, numOf ρ st ν ∧ Num.Holds (defPartJ false false (.lend p wr .rest) c w).2.f.nums ν) :
    DeadCorePartRule S c k false false ρ (.lend p wr .rest) (.slice u wr) d w prior := by
  intro g st l plan h live carry ok
  obtain ⟨ty,ready,num⟩ := rules g st h live
  have full : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full := fun _ root => lend_rest_root_full root rfl ok
  rcases rest_ready_cases ready with parent | fallback
  · exact (part_lend_rest_core h live carry ty full path parent ok num).map fun (v,s) ⟨ha,hl,hc⟩ => ⟨g,Grown.refl _,ha,hl,hc⟩
  · exact (part_lend_rest_fallback_core h live carry ty full path fallback ok num).map fun (v,s) ⟨ha,hl,hc⟩ => ⟨g,Grown.refl _,ha,hl,hc⟩

#print axioms rest_ready_cases
#print axioms dead_core_part_lend_rest_ready_rule
end Ku.Event.Revised
