import Ku.EventArgs
import Ku.Runs

namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- I: an indirect callee is a full variable of function or closure type. -/
def WhoReady (c : Cx) (w : W) (f : Who) : Prop :=
  match f with
  | .fn _ => True
  | .val x => (w.f.vs.getD x {}).has = .full ∧
      ∃ p r, handTy c x = .fn p r ∨ handTy c x = .clo p r

/-- The actual chosen function is in the judge's set of codes, and
each captured binding has the type required by the chosen function. -/
theorem who_safe {c : Cx} {g : Call} {ρ : Env} {st : St}
    {w : W} {f : Who} (h : Before c g ρ st w) (ready : WhoReady c w f) :
    Safe (whoE st ρ f) fun (j,vars) =>
      (f = .fn j ∧ vars = []) ∨
        ∃ x, f = .val x ∧ j ∈ (w.f.vs.getD x {}).codes ∧ EnvT g.S g.T j vars := by
  cases f with
  | fn j => exact .inl ⟨rfl,rfl⟩
  | val x =>
    obtain ⟨full,params,ret,hty⟩ := ready
    obtain ⟨o,b,hl,hb,hbl,hr,hne,hval⟩ := hand_source h.cov full
    have hf : Fits g.S false g.T b.val (handTy c x) := by
      rcases h.typ.typed.fits o b hb with h | h'
      · exact (hne h).elim
      · rw [(h.typ.vars x o hl).1] at h'; exact h'
    have hcode : ∃ j vars, b.val = .code j vars ∧ EnvT g.S g.T j vars := by
      generalize hbv : b.val = v at hf ⊢
      rcases hty with hty | hty <;> rw [hty] at hf <;> cases hf
      · contradiction
      · rename_i h; simp [Ty.int] at h
      · rename_i h; simp [Ty.int] at h
      · rename_i h1 h2 h3 h4 h5
        exact ⟨_,_,rfl,fun x o ho => by first | exact h1 x o (Num.lookup_mem ho) | exact h2 x o (Num.lookup_mem ho) | exact h3 x o (Num.lookup_mem ho) | exact h4 x o (Num.lookup_mem ho) | exact h5 x o (Num.lookup_mem ho)⟩
      · contradiction
      · rename_i h; simp [Ty.int] at h
      · rename_i h; simp [Ty.int] at h
      · rename_i h1 h2 h3 h4 h5
        exact ⟨_,_,rfl,fun x o ho => by first | exact h1 x o (Num.lookup_mem ho) | exact h2 x o (Num.lookup_mem ho) | exact h3 x o (Num.lookup_mem ho) | exact h4 x o (Num.lookup_mem ho) | exact h5 x o (Num.lookup_mem ho)⟩
    obtain ⟨j,vars,he,henv⟩ := hcode
    have hmem : (j,vars) ∈ codesOf b.val := by rw [he]; simp [codesOf]
    have hj := (hval.codes (j,vars) hmem).1
    rw [he] at hr
    rw [who_value hr]
    exact .inr ⟨x,rfl,hj,henv⟩

#print axioms who_safe
end Ku.Event
