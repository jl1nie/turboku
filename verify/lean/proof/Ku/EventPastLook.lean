import Ku.EventPastControl
import Ku.EventNumCore
import Ku.EventDeep
import Ku.EventMoreJudge
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
theorem found_read_core {c : Cx} {g : Call} {ρ : Env} {st : St}
    {a : Base.At} {r : Found} {t : Ty} {b : Bool}
    (ht : TypCore c g ρ st) (h : FoundZ g ρ st a r t b) :
    ∃ v, st.read a = .ok v := by
  rcases h with h | ⟨_, h⟩
  · obtain ⟨v, e, _, _⟩ := h.here
    exact ⟨v, e⟩
  · obtain ⟨o, w, s⟩ := h
    obtain ⟨obj, ho, hl⟩ := ht.first
    refine ⟨obj.val, ?_⟩
    simp [St.read, St.obj, o, w, ho, hl, bind, Base.Got.bind, Val.get]

theorem readP_safe_core {c : Cx} {g : Call} {ρ : Env} {st : St}
    {p : Place} {r : Found} {t : Ty} {b : Bool}
    (ht : TypCore c g ρ st) (h : Finds g ρ st p r t b) :
    Safe (readP st ρ p) fun (_, s, _) => Same st s := by
  unfold readP
  rcases h with h | ⟨a, s, hs, h, hfound⟩
  · simp [h, bind, Base.Got.bind, Safe]
  · obtain ⟨v, hv⟩ := found_read_core (ht.same hs) hfound
    simp only [h, bind, Base.Got.bind, hv]
    exact hs

theorem look_prefix_core {P : Place → Prop} {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {p : Place} {t : Ty} {b : Bool} (h : AtCore c g ρ st w.f)
    (hT : ThereCoreFor c g ρ P) (hP : P p) (ty : ReadType c g ρ p t b)
    (ok : Ok c ((there p false c) w).2) :
    Safe (readP st ρ p) fun (a, s, _) =>
      AtCore c g ρ (s.saw a) ((there p false c) w).2.f ∧ Same st (s.saw a) := by
  obtain ⟨hr, hp, hi⟩ := ty
  obtain ⟨hc, hfind⟩ := (hT h.tab h.typ hr hp hi hP).spec w h.cov ok
  have hm := (tri_there_more (c := c) (m := w.f.more) (p := p)).spec w rfl ok
  exact (readP_safe_core h.typ hfind).map fun (a, s, v) hs => by
    have same : Same st (s.saw a) := hs.trans same_saw
    exact ⟨⟨same.cov hc,h.typ.same same,same.tab h.tab,
      fun p hp => (h.more.same same) p (hm.symm.trans hp)⟩,same⟩

theorem look_shallow_core {P : Place → Prop} {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {p : Place}
    {c : Cx} {g : Call} {w w0 : W} {M : Form} {t : Ty} {b : Bool}
    
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .look p false)
    (ctx : c = M.cx k) (start : w0 = reset w i)
    (hj : (c.f.evs.getD i default).what = .look p false)
    (gone : c.f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore c g ρ st w0.f) (live : Live M.S g k ρ st (M.dead k i)) (hT : ThereCoreFor c g ρ P) (hP : P p) (ty : ReadType c g ρ p t b)
    (ok : Ok c ((there p false c) w0).2)
    (okClean : Ok c ((cleanJ e.gone c) ((there p false c) w0).2).2)
    (clean : ∀ (a : Base.At) (s : St), CoreCleanRule M.S c k rest g ρ (s.saw a) ((there p false c) w0).2 e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : CoreGuardRule c ρ e (judgeAfter c i w).f)
    (selected : CoreSelectedRule c i w ρ e)
    (edge : CoreEdgeRule M rest k i w g ρ) :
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
  exact Safe.bind (look_prefix_core h hT hP ty ok) fun (a, s, v) _ ⟨hc,hs⟩ =>
    done_core_live_dead (w := w) (i := i) (Grown.refl _) hc (live.same hs) okClean (clean a s) (by
        unfold judgeAfter
        rw [gone,look_judge hj]
        rfl) dead guard selected edge (by intro p hp; rw [hw] at hp; cases hp)
theorem deepLook_read_core {P : Place → Prop} {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {p : Place} {t : Ty} {b : Bool} (h : AtCore c g ρ st w.f)
    (hT : ThereCoreFor c g ρ P) (hP : P p) (ty : ReadType c g ρ p t b) (ok : Ok c ((deepLookJ p c) w).2) :
    Safe (readP st ρ p) fun (a,s,v) => AtCore c g ρ (s.sees a v) ((deepLookJ p c) w).2.f ∧ Same st (s.sees a v) := by
  let r := (there p false c w).1
  let w' := (there p false c w).2
  have ht : Tri c (fun z => z.f = w'.f) (deepTail r) fun _ z => z.f = w'.f := tri_deepTail_f
  have ok' : Ok c w' := ht.mono w' ok
  have fact : ((deepLookJ p c) w).2.f = w'.f := ht.spec w' rfl ok
  obtain ⟨hr,hty,hi⟩ := ty
  obtain ⟨hc,hfind⟩ := (hT h.tab h.typ hr hty hi hP).spec w h.cov ok'
  exact (readP_safe_core h.typ hfind).map fun (a,s,v) hs => by
    rw [fact]
    have same : Same st (s.sees a v) := hs.trans same_sees
    have hm := (tri_there_more (c := c) (m := w.f.more) (p := p)).spec w rfl ok'
    exact ⟨⟨same.cov hc,h.typ.same same,same.tab h.tab,
      fun p hp => (h.more.same same) p (hm.symm.trans hp)⟩,same⟩

theorem event_look_deep_core {P : Place → Prop} {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {p : Place}
    {c : Cx} {g : Call} {w w0 : W} {M : Form} {t : Ty} {b : Bool} 
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .look p true)
    (ctx : c = M.cx k) (start : w0 = reset w i)
    (hj : (c.f.evs.getD i default).what = .look p true)
    (gone : c.f.gone.map (·.getD i []) = some e.gone) (h : AtCore c g ρ st w0.f) (live : Live M.S g k ρ st (M.dead k i))
    (hT : ThereCoreFor c g ρ P) (hP : P p) (ty : ReadType c g ρ p t b) (ok : Ok c ((deepLookJ p c) w0).2)
    (ready : DeepRule st ρ p)
    (okClean : Ok c ((cleanJ e.gone c) ((deepLookJ p c) w0).2).2)
    (clean : ∀ (a : Base.At) (s : St) (v : Val),
      CoreCleanRule M.S c k rest g ρ (s.sees a v) ((deepLookJ p c) w0).2 e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : CoreGuardRule c ρ e (judgeAfter c i w).f)
    (selected : CoreSelectedRule c i w ρ e)
    (edge : CoreEdgeRule M rest k i w g ρ) :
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
  exact Safe.bind (deepLook_read_core h hT hP ty ok) fun (a,s,v) he ⟨hc,hs⟩ =>
    Safe.bind (whole_ready (ready a s v he) n) fun _ _ _ =>
      done_core_live_dead (w := w) (i := i) (Grown.refl _) hc (live.same hs) okClean (clean a s v) (by
        unfold judgeAfter
        rw [gone,deepLook_judge hj]
        rfl) dead guard selected edge (by intro p hp; rw [hw] at hp; cases hp)
theorem look_shallow_core_no_to {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {p : Place}
    {c : Cx} {g : Call} {w w0 : W} {M : Form} {t : Ty} {b : Bool}
    
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .look p false)
    (ctx : c = M.cx k) (start : w0 = reset w i)
    (hj : (c.f.evs.getD i default).what = .look p false)
    (gone : c.f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore c g ρ st w0.f) (live : Live M.S g k ρ st (M.dead k i)) (hP : .to ∉ p.way) (ty : ReadType c g ρ p t b)
    (ok : Ok c ((there p false c) w0).2)
    (okClean : Ok c ((cleanJ e.gone c) ((there p false c) w0).2).2)
    (clean : ∀ (a : Base.At) (s : St), CoreCleanRule M.S c k rest g ρ (s.saw a) ((there p false c) w0).2 e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : CoreGuardRule c ρ e (judgeAfter c i w).f)
    (selected : CoreSelectedRule c i w ρ e)
    (edge : CoreEdgeRule M rest k i w g ρ) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s :=
  look_shallow_core hf he hw ctx start hj gone h live there_core_no_to hP ty ok okClean clean dead guard selected edge

theorem event_look_deep_core_no_to {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {p : Place}
    {c : Cx} {g : Call} {w w0 : W} {M : Form} {t : Ty} {b : Bool} 
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .look p true)
    (ctx : c = M.cx k) (start : w0 = reset w i)
    (hj : (c.f.evs.getD i default).what = .look p true)
    (gone : c.f.gone.map (·.getD i []) = some e.gone) (h : AtCore c g ρ st w0.f) (live : Live M.S g k ρ st (M.dead k i))
    (hP : .to ∉ p.way) (ty : ReadType c g ρ p t b) (ok : Ok c ((deepLookJ p c) w0).2)
    (ready : DeepRule st ρ p)
    (okClean : Ok c ((cleanJ e.gone c) ((deepLookJ p c) w0).2).2)
    (clean : ∀ (a : Base.At) (s : St) (v : Val),
      CoreCleanRule M.S c k rest g ρ (s.sees a v) ((deepLookJ p c) w0).2 e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : CoreGuardRule c ρ e (judgeAfter c i w).f)
    (selected : CoreSelectedRule c i w ρ e)
    (edge : CoreEdgeRule M rest k i w g ρ) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s :=
  event_look_deep_core hf he hw ctx start hj gone h live there_core_no_to hP ty ok ready okClean clean dead guard selected edge

#print axioms look_shallow_core_no_to
#print axioms event_look_deep_core_no_to
#print axioms found_read_core
#print axioms readP_safe_core
#print axioms look_prefix_core
#print axioms look_shallow_core
#print axioms deepLook_read_core
#print axioms event_look_deep_core
end Ku.Event.Revised
