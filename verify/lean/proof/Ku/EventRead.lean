import Ku.EventJoin
import Ku.EventSwap
/-! F, read-only prefixes: the E theorem tri_there supplies a real machine
place, not an assumed post-Cov. -/
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def readP (st : St) (ρ : Env) (p : Place) : Base.Got (Base.At × St × Val) := do
  let (a, s) ← st.place ρ p
  let v ← s.read a
  pure (a, s, v)

/-- FoundZ's zero-slice case is a real read too: Typ.first says object
zero exists and is live. No non-empty value is claimed for that case. -/
theorem found_read {c : Cx} {g : Call} {ρ : Env} {st : St}
    {a : Base.At} {r : Found} {t : Ty} {b : Bool}
    (ht : Typ c g ρ st) (h : FoundZ g ρ st a r t b) :
    ∃ v, st.read a = .ok v := by
  rcases h with h | ⟨_, h⟩
  · obtain ⟨v, e, _, _⟩ := h.here
    exact ⟨v, e⟩
  · obtain ⟨o, w, s⟩ := h
    obtain ⟨obj, ho, hl⟩ := ht.first
    refine ⟨obj.val, ?_⟩
    simp [St.read, St.obj, o, w, ho, hl, bind, Base.Got.bind, Val.get]

theorem readP_safe {c : Cx} {g : Call} {ρ : Env} {st : St}
    {p : Place} {r : Found} {t : Ty} {b : Bool}
    (ht : Typ c g ρ st) (h : Finds g ρ st p r t b) :
    Safe (readP st ρ p) fun (_, s, _) => Same st s := by
  unfold readP
  rcases h with h | ⟨a, s, hs, h, hfound⟩
  · simp [h, bind, Base.Got.bind, Safe]
  · obtain ⟨v, hv⟩ := found_read (hs.typ ht) hfound
    simp only [h, bind, Base.Got.bind, hv]
    exact hs

def ReadType (c : Cx) (g : Call) (ρ : Env) (p : Place)
    (t : Ty) (b : Bool) : Prop :=
  Rooted g ρ p.root ∧
  wayTy g.S.D (rootTy c p.root, false) p.way = some (t, b) ∧
  ∀ i, .elem i ∈ p.way → okIdx c i

/-- Actual shallow look prefix: judge there, then machine place/read/saw.
Cov is proved for the resulting state and judge fact by E. -/
theorem look_prefix {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {p : Place} {t : Ty} {b : Bool} (h : Before c g ρ st w)
    (ty : ReadType c g ρ p t b)
    (ok : Ok c ((there p false c) w).2) :
    Safe (readP st ρ p) fun (a, s, _) =>
      Cov g ρ (s.saw a) ((there p false c) w).2.f := by
  obtain ⟨hr, hp, hi⟩ := ty
  obtain ⟨hc, hfind⟩ := (tri_there h.tab h.typ hr hp hi).spec w h.cov ok
  exact (readP_safe h.typ hfind).map fun (a, s, v) hs =>
    same_saw.cov (hs.cov hc)

theorem look_judge {node : Ku.Mean.Node} {p : Place}
    (h : node.what = .look p false) (l : List (Nat × Bool)) :
    Ku.Judge.does node (some l) = (do discard (there p); cleanJ l) := by
  unfold Ku.Judge.does cleanJ
  rw [h]
  rfl

/-- Shallow look, conditional only on the common cleanup/edge/guard
interfaces. Deep look additionally invokes St.whole and is not this case. -/
theorem look_shallow {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {p : Place}
    {c : Cx} {g : Call} {w : W} {t : Ty} {b : Bool}
    {Q : Val × St → Prop}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .look p false)
    (h : Before c g ρ st w) (ty : ReadType c g ρ p t b)
    (ok : Ok c ((there p false c) w).2)
    (okClean : Ok c ((cleanJ e.gone c) ((there p false c) w).2).2)
    (clean : ∀ (a : Base.At) (s : St), CleanRule c rest g ρ (s.saw a) ((there p false c) w).2 e.gone)
    (guard : ∀ s, GuardRule ρ s e)
    (edge : ∀ g', EdgeRule rest k e g' ρ ((cleanJ e.gone c) ((there p false c) w).2).2.f Q) :
    Safe (step pr rest n (.ev k i ρ) st) Q := by
  rw [step_ev hf he]
  have hstep : evE pr rest n k e ρ st =
      (readP st ρ p).bind fun (a, s, _) => doneE rest k e (s.saw a) ρ := by
    simp only [evE, hw, readP, Bool.false_eq_true, ite_false]
    cases hp : st.place ρ p with
    | ok a => obtain ⟨a, s⟩ := a; cases hs : s.read a <;> simp [bind, Base.Got.bind, hs, pure]
    | stop => rfl
    | bad z => rfl
  rw [hstep]
  exact Safe.bind (look_prefix h ty ok) fun (a, s, v) _ hc =>
    done_cov hc okClean (clean a s) guard edge (by intro p hp; rw [hw] at hp; cases hp)

#print axioms found_read
#print axioms readP_safe
#print axioms look_prefix
#print axioms look_judge
#print axioms look_shallow
end Ku.Event

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
theorem look_prefix_at {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {p : Place} {t : Ty} {b : Bool} (h : At c g ρ st w.f)
    (ty : ReadType c g ρ p t b)
    (ok : Ok c ((there p false c) w).2) :
    Safe (readP st ρ p) fun (a, s, _) =>
      At c g ρ (s.saw a) ((there p false c) w).2.f := by
  obtain ⟨hr, hp, hi⟩ := ty
  obtain ⟨hc, hfind⟩ := (tri_there h.tab h.typ hr hp hi).spec w h.cov ok
  exact (readP_safe h.typ hfind).map fun (a, s, v) hs =>
    ⟨same_saw.cov (hs.cov hc),(hs.trans same_saw).typ h.typ,(hs.trans same_saw).tab h.tab⟩

theorem look_shallow {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {p : Place}
    {c : Cx} {g : Call} {w w0 : W} {M : Form} {t : Ty} {b : Bool}
    
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .look p false)
    (ctx : c = M.cx k) (start : w0 = reset w i)
    (hj : (c.f.evs.getD i default).what = .look p false)
    (gone : c.f.gone.map (·.getD i []) = some e.gone)
    (h : At c g ρ st w0.f) (ty : ReadType c g ρ p t b)
    (ok : Ok c ((there p false c) w0).2)
    (okClean : Ok c ((cleanJ e.gone c) ((there p false c) w0).2).2)
    (clean : ∀ (a : Base.At) (s : St), LocalCleanRule c rest g ρ (s.saw a) ((there p false c) w0).2 e.gone)
    (guard : GuardRule c ρ e (judgeAfter c i w).f)
    (selected : SelectedAtRule c i w ρ e)
    (edge : LocalEdgeRule M rest k i w g ρ) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  subst c
  subst w0
  rw [step_ev hf he]
  have hstep : evE pr rest n k e ρ st =
      (readP st ρ p).bind fun (a, s, _) => doneE rest k e (s.saw a) ρ := by
    simp only [evE, hw, readP, Bool.false_eq_true, ite_false]
    cases hp : st.place ρ p with
    | ok a => obtain ⟨a, s⟩ := a; cases hs : s.read a <;> simp [bind, Base.Got.bind, hs, pure]
    | stop => rfl
    | bad z => rfl
  rw [hstep]
  exact Safe.bind (look_prefix_at h ty ok) fun (a, s, v) _ hc =>
    done_cov (w := w) (i := i) hc okClean (clean a s) (by
        unfold judgeAfter
        rw [gone,look_judge hj]
        rfl) guard selected edge (by intro p hp; rw [hw] at hp; cases hp)
#print axioms look_prefix_at
#print axioms look_shallow
end Ku.Event.Revised
