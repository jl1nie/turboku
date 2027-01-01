import Ku.EventPastAroundRest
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

end Ku.Event.Revised
