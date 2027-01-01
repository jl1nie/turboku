import Ku.EventDefText
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 500000

/-- For a value with no reference/function metadata and no owner,
taking it by copy changes only the facts of the actual there. -/
theorem take_plain_eval {c : Cx} {w : W} {p : Place} {t : Ty}
    (ht : (there p false c w).1.ty = t)
    (ho : c.D.own t = false) (hv : views c.D t = false)
    (hs : shares c.D t = false) (hf : fns c.D t = false) :
    (take p false false c w).2 = (there p false c w).2 ∧
      (take p false false c w).1.v = {has := .full} := by
  unfold take isOwned ofD
  simp only [bind,ReaderT.bind,StateT.bind,read,readThe,MonadReaderOf.read,ReaderT.read,
    pure,ReaderT.pure,StateT.pure]
  generalize he : there p false c w = result at ht ⊢
  obtain ⟨r,s⟩ := result
  dsimp only at ht ⊢
  simp only [ht,ho,hv,hs,hf,Bool.false_eq_true,Bool.or_false,Bool.false_or,
    Bool.and_false,Bool.false_and,ite_false,ite_true,bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure]
  cases p with
  | mk root way =>
    cases root <;> cases way <;>
      simp [fit,fitG,ht,ho,hv,hs,hf,bind,ReaderT.bind,StateT.bind,read,readThe,MonadReaderOf.read,ReaderT.read,
        pure,ReaderT.pure,StateT.pure,un] <;> try rfl
    all_goals rw [show (get : J W) c s = (s,s) from rfl]; exact ⟨rfl,rfl⟩

theorem part_take_copy_machine {st s : St} {ρ : Env} {p : Place} {a : Base.At} {v : Val}
    (hp : st.place ρ p = .ok (a,s)) (hr : s.read a = .ok v)
    (hn : v ≠ .none) (plain : v.owned.isEmpty = true) :
    Part.make st ρ none (.take p false) = .ok (v,s.saw a) := by
  simp only [Part.make,St.find,hp,hr,bind,Got.bind]
  cases v <;> simp_all

theorem plain_take_said {g : Call} {ρ : Env} {st : St} {v : Val} {t : Ty}
    (fit : Fits g.S false g.T v t) (hn : v ≠ .none)
    (hv : views g.S.D t = false) (hs : shares g.S.D t = false) (hf : fns g.S.D t = false) :
    Said g ρ st v t {has := .full} := by
  have hrefs := plain_no_refs fit hv hs
  have hcodes := plain_no_codes fit hf
  refine ⟨⟨by simp,fun _ => hn,by simp [hrefs],by simp [hcodes],by simp [hrefs]⟩,by simp [hrefs]⟩

theorem part_take_plain_live {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {w : W} {d : List Nat} {p : Place} {t : Ty}
    {l : List (Val × Ty × VF)} {extra ptr : Bool}
    (h : At c g ρ st w.f) (live : Live S g k ρ st d) (carry : Carried g ρ st l)
    (ty : ReadType c g ρ p t false)
    (ho : c.D.own t = false) (hv : views c.D t = false)
    (hs : shares c.D t = false) (hf : fns c.D t = false)
    (okThere : Ok c (there p false c w).2) :
    Safe ((Part.take p false).make st ρ none) fun (v,s) =>
      At c g ρ s (defPartJ extra ptr (.take p false) c w).2.f ∧ Live S g k ρ s d ∧
        Carried g ρ s (l ++ [(v,t,(defPartJ extra ptr (.take p false) c w).1.v)]) := by
  obtain ⟨hr,ht,hi⟩ := ty
  obtain ⟨hc,hfind⟩ := (tri_there h.tab h.typ hr ht hi).spec w h.cov okThere
  rcases hfind with hstop | ⟨a,s,same,hp,fnd⟩
  · simp [Part.make,St.find,hstop,bind,Got.bind,Safe]
  · rcases fnd with found | ⟨bad,_⟩
    · obtain ⟨v,hr,hn,hfit⟩ := found.here
      have ha : a.s = none := by cases e : a.s <;> simp_all
      rw [ha] at hfit
      have fit : Fits g.S false g.T v t := hfit.2
      have ht : (there p false c w).1.ty = t := found.ty
      obtain ⟨state,metadata⟩ := take_plain_eval ht ho hv hs hf
      have own := plain_no_owned fit (by rw [h.typ.D]; exact ho)
      rw [part_take_copy_machine hp hr hn (by simp [own])]
      have jEq : defPartJ extra ptr (.take p false) = take p false false := rfl
      rw [jEq,state,metadata]
      have sa : Same st (s.saw a) := same.trans same_saw
      have val := plain_take_said (g := g) (ρ := ρ) (st := st) fit hn
        (by rw [h.typ.D]; exact hv) (by rw [h.typ.D]; exact hs) (by rw [h.typ.D]; exact hf)
      exact ⟨⟨sa.cov hc,sa.typ h.typ,sa.tab h.tab⟩,live.same sa,
        carried_append (carry.same sa) fit (Ku.Event.same_said sa val) rfl⟩
    · cases bad

theorem dead_part_take_plain_rule {S : World} {c : Cx} {k : Nat} {ρ : Env} {w : W} {d : List Nat}
    {p : Place} {t : Ty} {extra ptr : Bool} {prior : List Judge.Got}
    (types : ∀ (g : Call) (st : St), At c g ρ st w.f → Live S g k ρ st d → ReadType c g ρ p t false)
    (ho : c.D.own t = false) (hv : views c.D t = false)
    (hs : shares c.D t = false) (hf : fns c.D t = false)
    (okThere : Ok c (there p false c w).2) :
    DeadPartRule S c k extra ptr ρ (.take p false) t d w prior := by
  intro g st l plan h live carry ok
  exact (part_take_plain_live (extra := extra) (ptr := ptr) h live carry (types g st h live)
    ho hv hs hf okThere).map fun (v,s) ⟨ha,hl,hc⟩ => ⟨g,Grown.refl _,ha,hl,hc⟩

#print axioms dead_part_take_plain_rule
#print axioms take_plain_eval
#print axioms part_take_plain_live
end Ku.Event.Revised
