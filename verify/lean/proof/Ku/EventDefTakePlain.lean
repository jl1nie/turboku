import Ku.EventHandPlain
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

end Ku.Event.Revised
