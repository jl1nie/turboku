import Ku.EventLiveControl
import Ku.EventDeep
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
theorem look_prefix_live {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {p : Place} {t : Ty} {b : Bool} (h : At c g ρ st w.f)
    (ty : ReadType c g ρ p t b)
    (ok : Ok c ((there p false c) w).2) :
    Safe (readP st ρ p) fun (a, s, _) =>
      At c g ρ (s.saw a) ((there p false c) w).2.f ∧ Same st (s.saw a) := by
  obtain ⟨hr, hp, hi⟩ := ty
  obtain ⟨hc, hfind⟩ := (tri_there h.tab h.typ hr hp hi).spec w h.cov ok
  exact (readP_safe h.typ hfind).map fun (a, s, v) hs =>
    ⟨⟨same_saw.cov (hs.cov hc),(hs.trans same_saw).typ h.typ,(hs.trans same_saw).tab h.tab⟩,hs.trans same_saw⟩

theorem look_shallow_live {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {p : Place}
    {c : Cx} {g : Call} {w w0 : W} {M : Form} {t : Ty} {b : Bool}
    
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .look p false)
    (ctx : c = M.cx k) (start : w0 = reset w i)
    (hj : (c.f.evs.getD i default).what = .look p false)
    (gone : c.f.gone.map (·.getD i []) = some e.gone)
    (h : At c g ρ st w0.f) (live : Live M.S g k ρ st (M.dead k i)) (ty : ReadType c g ρ p t b)
    (ok : Ok c ((there p false c) w0).2)
    (okClean : Ok c ((cleanJ e.gone c) ((there p false c) w0).2).2)
    (clean : ∀ (a : Base.At) (s : St), CleanRule M.S c k rest g ρ (s.saw a) ((there p false c) w0).2 e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : GuardRule c ρ e (judgeAfter c i w).f)
    (selected : SelectedRule c i w ρ e)
    (edge : EdgeRule M rest k i w g ρ) :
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
  exact Safe.bind (look_prefix_live h ty ok) fun (a, s, v) _ ⟨hc,hs⟩ =>
    done_live_dead (w := w) (i := i) (Grown.refl _) hc (live.same hs) okClean (clean a s) (by
        unfold judgeAfter
        rw [gone,look_judge hj]
        rfl) dead guard selected edge (by intro p hp; rw [hw] at hp; cases hp)
theorem deepLook_read_live {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {p : Place} {t : Ty} {b : Bool} (h : At c g ρ st w.f)
    (ty : ReadType c g ρ p t b) (ok : Ok c ((deepLookJ p c) w).2) :
    Safe (readP st ρ p) fun (a,s,v) => At c g ρ (s.sees a v) ((deepLookJ p c) w).2.f ∧ Same st (s.sees a v) := by
  let r := (there p false c w).1
  let w' := (there p false c w).2
  have ht : Tri c (fun z => z.f = w'.f) (deepTail r) fun _ z => z.f = w'.f := tri_deepTail_f
  have ok' : Ok c w' := ht.mono w' ok
  have fact : ((deepLookJ p c) w).2.f = w'.f := ht.spec w' rfl ok
  obtain ⟨hr,hty,hi⟩ := ty
  obtain ⟨hc,hfind⟩ := (tri_there h.tab h.typ hr hty hi).spec w h.cov ok'
  exact (readP_safe h.typ hfind).map fun (a,s,v) hs => by
    rw [fact]
    exact ⟨⟨(hs.trans same_sees).cov hc,(hs.trans same_sees).typ h.typ,(hs.trans same_sees).tab h.tab⟩,hs.trans same_sees⟩

theorem event_look_deep_live {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {p : Place}
    {c : Cx} {g : Call} {w w0 : W} {M : Form} {t : Ty} {b : Bool} 
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .look p true)
    (ctx : c = M.cx k) (start : w0 = reset w i)
    (hj : (c.f.evs.getD i default).what = .look p true)
    (gone : c.f.gone.map (·.getD i []) = some e.gone) (h : At c g ρ st w0.f) (live : Live M.S g k ρ st (M.dead k i))
    (ty : ReadType c g ρ p t b) (ok : Ok c ((deepLookJ p c) w0).2)
    (ready : DeepRule st ρ p)
    (okClean : Ok c ((cleanJ e.gone c) ((deepLookJ p c) w0).2).2)
    (clean : ∀ (a : Base.At) (s : St) (v : Val),
      CleanRule M.S c k rest g ρ (s.sees a v) ((deepLookJ p c) w0).2 e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : GuardRule c ρ e (judgeAfter c i w).f)
    (selected : SelectedRule c i w ρ e)
    (edge : EdgeRule M rest k i w g ρ) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  subst c
  subst w0
  rw [step_ev hf he]
  have eq : evE pr rest n k e ρ st =
    (readP st ρ p).bind fun (a,s,v) => (s.whole n [v]).bind fun _ =>
      doneE rest k e (s.sees a v) ρ := by
    simp only [evE,hw,readP,ite_true]
    cases hp : st.place ρ p with
    | ok a => obtain ⟨a,s⟩ := a; cases hs : s.read a <;> simp [bind,Base.Got.bind,hs,pure]
    | stop => rfl
    | bad z => rfl
  rw [eq]
  exact Safe.bind (deepLook_read_live h ty ok) fun (a,s,v) he ⟨hc,hs⟩ =>
    Safe.bind (whole_ready (ready a s v he) n) fun _ _ _ =>
      done_live_dead (w := w) (i := i) (Grown.refl _) hc (live.same hs) okClean (clean a s v) (by
        unfold judgeAfter
        rw [gone,deepLook_judge hj]
        rfl) dead guard selected edge (by intro p hp; rw [hw] at hp; cases hp)
#print axioms look_prefix_live
#print axioms look_shallow_live
#print axioms deepLook_read_live
#print axioms event_look_deep_live
end Ku.Event.Revised
