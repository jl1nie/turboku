import Ku.EventOpenSingle
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- The names=true path has the same fact-preserving read effect,
independent of how the actual discriminant location is chosen. -/
theorem tri_open_there {c : Cx} {g : Call} {ρ : Env} {st : St} {p : Place} {m : Option Place} :
    Tri c (fun w => Cov g ρ st w.f ∧ w.f.more = m) (there p true)
      fun _ w => Cov g ρ st w.f ∧ w.f.more = m := by
  unfold there
  have findKeep : Tri c (fun w => Cov g ρ st w.f ∧ w.f.more = m) (find p true)
      fun _ w => Cov g ρ st w.f ∧ w.f.more = m := by
    exact tri_fix (F := fun f => Cov g ρ st f ∧ f.more = m) (find_f (f := default)) fun f h =>
      find_f.post (fun _ w hw => by rwa [hw])
  refine by_seq findKeep fun r => ?_
  refine by_seq ((tri_forM (c := c) (P := fun w => Cov g ρ st w.f ∧ w.f.more = m)
    (Z := fun _ => True) (l := r.at_)
    (fun q _ => by_seq (usableAt_f (F := fun f => Cov g ρ st f ∧ f.more = m)) fun _ => ?_)).post fun _ _ h => h.1)
    fun _ => tri_pure fun _ h => h
  have h : Tri c (fun w => Cov g ρ st w.f ∧ w.f.more = m) (act q .read r.by_)
      fun _ w => Cov g ρ st w.f ∧ w.f.more = m := by
    apply (tri_act (c := c) (how := .read) (a := q) (by_ := r.by_)
      (F := fun f => Cov g ρ st f ∧ f.more = m) (G := fun f => Cov g ρ st f ∧ f.more = m))
    intro now f hf
    exact ⟨(less_read (c := c)).cov hf.1,by simpa [Cx.actOn] using hf.2⟩
  exact h.post fun _ _ h => ⟨h,trivial⟩

/-- This is a cached-place correspondence only. It does not assume
the safety or postcondition of the Part, get, or whole event. -/
def OpenKnownRead (g : Call) (ρ : Env) (st : St) (p : Place) (a : Base.At)
    (q : Place) (r : Found) (t : Ty) : Prop :=
  st.find ρ (some (p,a)) q = .stop ∨
    ∃ b s, Same st s ∧ st.find ρ (some (p,a)) q = .ok (b,s) ∧
      FoundZ g ρ s b r t false

theorem open_named_num {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {p q : Place} {a : Base.At} {lo hi : Int} {d : List Nat} {t dest : Ty}
    (h : AtMore c g ρ st w.f) (live : Live S g k ρ st d)
    (known : OpenKnownRead g ρ st p a q (there q true c w).1 t)
    (numTy : t.int = true) (destTy : dest.int = true ∨ dest = .bool ∨ dest = .void)
    (ok : Ok c (part (.num (.cut lo hi (.at_ q))) true c w).2) :
    Safe (Part.make st ρ (some (p,a)) (.num (.cut lo hi (.at_ q)))) fun (v,s) =>
      AtMore c g ρ s (part (.num (.cut lo hi (.at_ q))) true c w).2.f ∧ Live S g k ρ s d ∧
      Said g ρ s v dest ({} : Judge.Got).v ∧ Fits g.S false g.T v dest ∧ ∃ n, v = .int n := by
  have fact : (part (.num (.cut lo hi (.at_ q))) true c w).2 = (there q true c w).2 := by
    unfold part
    simp [discard,Functor.mapConst,StateT.map,bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure]
    cases there q true c w <;> rfl
  obtain ⟨hc,hm⟩ := (tri_open_there (m := w.f.more) (p := q) (c := c)).spec w ⟨h.cov,rfl⟩ (fact ▸ ok)
  unfold OpenKnownRead at known
  rcases known with stop | ⟨b,s,same,find,hf⟩
  · simp [Part.make,stop,bind,Got.bind,Safe]
  · rcases hf with found | ⟨bad,_⟩
    · obtain ⟨v,hr,hn,hfit⟩ := found.here
      have hs : b.s = none := by cases e : b.s <;> simp_all
      rw [hs] at hfit
      rcases int_fits hfit.2 numTy with hv | ⟨n,hv⟩
      · subst v
        simp only [Part.make,find,hr,bind,Got.bind,St.num]
        have sa : Same st ((s.any).2.saw b) := same.trans ((same_any (st := s)).trans same_saw)
        rw [fact]
        exact ⟨⟨⟨sa.cov hc,sa.typ h.typ,sa.tab h.tab⟩,fun q hq => h.more.same sa q (hm.symm.trans hq)⟩,
          live.same sa,⟨⟨by simp,by simp,by simp [refs],by simp [codesOf],by simp [refs]⟩,by simp [refs]⟩,.int destTy,_,rfl⟩
      · subst v
        simp only [Part.make,find,hr,bind,Got.bind,St.num]
        have sa : Same st (s.saw b) := same.trans same_saw
        rw [fact]
        exact ⟨⟨⟨sa.cov hc,sa.typ h.typ,sa.tab h.tab⟩,fun q hq => h.more.same sa q (hm.symm.trans hq)⟩,
          live.same sa,⟨⟨by simp,by simp,by simp [refs],by simp [codesOf],by simp [refs]⟩,by simp [refs]⟩,.int destTy,_,rfl⟩
    · cases bad

#print axioms tri_open_there
#print axioms open_named_num
end Ku.Event.Revised
