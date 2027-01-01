import Ku.EventPastControl
import Ku.EventNumCore
import Ku.EventCheck
import Ku.EventMoreJudge
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 800000
theorem check_reads_core {P : Place → Prop} {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {a n : NumE} (h : AtCore c g ρ st w.f)
    (thereCore : ThereCoreFor c g ρ P) (pa : NumPlaces P a) (pn : NumPlaces P n) (settled : Settled g ρ st)
    (ta : NumTy c g ρ a) (tn : NumTy c g ρ n)
    (oa : Ok c (num a c w).2) (on : Ok c (checkRead c w a n)) :
    Cov g ρ st (checkRead c w a n).f ∧ Ku.Cover.Out ρ st a ∧
      ∀ s, Same st s → Ku.Cover.Out ρ s n := by
  obtain ⟨hca,ha⟩ := (tri_num_core_of thereCore h.tab h.typ settled ta pa).spec w h.cov oa
  have hcn := (tri_num_core_of thereCore h.tab h.typ settled tn pn).spec (num a c w).2 hca on
  refine ⟨hcn.1,ha,?_⟩
  intro s hs
  have hsettled : Settled g ρ s := by simpa only [Settled, hs.var] using settled
  exact ((tri_num_core_of thereCore (hs.tab h.tab) (h.typ.same hs) hsettled tn pn).spec
     (num a c w).2 (hs.cov hca) on).2

theorem event_check_core_of {P : Place → Prop} {pr : Prog} {rest : Rest} {fuel k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {a n : NumE} {le sure : Bool}
    {c : Cx} {g : Call} {w w0 : W} {ν : Num.Key → Int} {M : Form}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .check a n le sure) (haAt : AtCore c g ρ st w0.f)
    (live : Live M.S g k ρ st (M.dead k i))
    (ctx : c = M.cx k) (start : w0 = reset w i)
    (hjNode : (c.f.evs.getD i default).what = .check a n le sure)
    (gone : c.f.gone.map (·.getD i []) = some e.gone)
    (thereCore : ThereCoreFor c g ρ P) (pa : NumPlaces P a) (pn : NumPlaces P n)
    (num : CheckNumbers c g ρ st w0 a n le sure ν)
    (okClean : Ok c ((cleanJ e.gone c) ((checkThen a n le sure (pure ()) c) w0).2).2)
    (clean : ∀ s, CoreCleanRule M.S c k rest g ρ s ((checkThen a n le sure (pure ()) c) w0).2 e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : CoreGuardRule c ρ e (judgeAfter c i w).f)
    (selected : CoreSelectedRule c i w ρ e)
    (edge : CoreEdgeRule M rest k i w g ρ) :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  subst c
  subst w0
  rw [check_machine hf he hw]
  have eq : (do
      let (x,s) ← a.eval st ρ
      let (y,s) ← n.eval s ρ
      if 0 ≤ x ∧ x + (if le then 0 else 1) ≤ y then doneE rest k e s ρ
      else if sure && !s.small then .bad .outside else .stop) =
      ((do let (x,s) ← a.eval st ρ; let (y,s) ← n.eval s ρ; pure (x,y,s)) : Base.Got (Int × Int × St)).bind
        fun (x,y,s) =>
          if 0 ≤ x ∧ x + (if le then 0 else 1) ≤ y then doneE rest k e s ρ
          else if sure && !s.small then .bad .outside else .stop := by
    cases ha : a.eval st ρ with
    | ok v => obtain ⟨x,s⟩ := v; cases hn : n.eval s ρ <;> simp [bind, Got.bind, hn, pure]
    | stop => rfl
    | bad z => rfl
  rw [eq]
  obtain ⟨hc,ha,hn⟩ := check_reads_core haAt thereCore pa pn live.settled num.tyA num.tyN num.okA num.okN
  exact Safe.bind (check_eval ha hn num.value num.counts) fun (x,y,s) _ ⟨hs,hx,hy⟩ => by
    dsimp only
    by_cases h : 0 ≤ x ∧ x + (if le then 0 else 1) ≤ y
    · rw [ite_eq_left h]
      obtain ⟨j,hj,hcov⟩ := check_learn hc num.value num.holds num.fineA num.fineN hx hy h
      have hcov' : Cov g ρ s ((checkThen a n le sure (pure ()) (M.cx k)) (reset w i)).2.f := by
        rw [check_num_fact num.enabled hj]
        exact hs.cov hcov
      have hm1 := (tri_num_more (c := M.cx k) (m := (reset w i).f.more) (e := a)).spec
        (reset w i) rfl num.okA
      have hm2 := (tri_num_more (c := M.cx k) (m := (reset w i).f.more) (e := n)).spec
        (Ku.Judge.num a (M.cx k) (reset w i)).2 hm1 num.okN
      have hm : ((checkThen a n le sure (pure ()) (M.cx k)) (reset w i)).2.f.more
          = (reset w i).f.more := by
        rw [check_num_fact num.enabled hj]
        exact hm2
      have more : More g ρ s ((checkThen a n le sure (pure ()) (M.cx k)) (reset w i)).2.f := by
        intro p hp
        exact (haAt.more.same hs) p (hm.symm.trans hp)
      exact done_core_live_dead (w := w) (i := i) (Grown.refl _) ⟨hcov',haAt.typ.same hs,hs.tab haAt.tab,more⟩ (live.same hs) okClean (clean s)
        (by unfold judgeAfter; rw [gone,check_judge hjNode,check_seq a n le sure (cleanJ e.gone)]; rfl)
        dead guard selected edge (by intro p hp; rw [hw] at hp; cases hp)
    · rw [ite_eq_right h, hs.small, live.real]
      rcases check_guard num.holds num.fineA num.fineN num.omitted hx hy with he | he
      · exact (h he).elim
      · simp [he, Safe]

theorem event_check_core_no_to {pr : Prog} {rest : Rest} {fuel k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {a n : NumE} {le sure : Bool}
    {c : Cx} {g : Call} {w w0 : W} {ν : Num.Key → Int} {M : Form}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .check a n le sure) (haAt : AtCore c g ρ st w0.f)
    (live : Live M.S g k ρ st (M.dead k i))
    (ctx : c = M.cx k) (start : w0 = reset w i)
    (hjNode : (c.f.evs.getD i default).what = .check a n le sure)
    (gone : c.f.gone.map (·.getD i []) = some e.gone)
    (pa : NumPlaces (fun p => .to ∉ p.way) a) (pn : NumPlaces (fun p => .to ∉ p.way) n)
    (num : CheckNumbers c g ρ st w0 a n le sure ν)
    (okClean : Ok c ((cleanJ e.gone c) ((checkThen a n le sure (pure ()) c) w0).2).2)
    (clean : ∀ s, CoreCleanRule M.S c k rest g ρ s ((checkThen a n le sure (pure ()) c) w0).2 e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : CoreGuardRule c ρ e (judgeAfter c i w).f)
    (selected : CoreSelectedRule c i w ρ e)
    (edge : CoreEdgeRule M rest k i w g ρ) :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s :=
  event_check_core_of hf he hw haAt live ctx start hjNode gone there_core_no_to pa pn num okClean clean dead guard selected edge

#print axioms event_check_core_no_to
#print axioms check_reads_core
#print axioms event_check_core_of
end Ku.Event.Revised
