import Ku.EventJoin
import Ku.EventLiveControl
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def checkThen (a n : NumE) (le sure : Bool) (tail : J Unit) : J Unit := do
  let c ← read
  num a; num n
  if c.nums then
    let s := (← get).f.nums
    let can := Num.inside s a n le
    modify fun w => { w with checks := w.checks ++ [(w.now, sure, can)] }
    if sure && !can then err s!"R13 a check was left out that is needed {if c.o.tell then (reprStr s).replace "\n" " " else ""}"
    match Num.behind s a n le with
    | some s => upd fun f => { f with nums := s }
    | none => modify fun w => { w with ends := true }
  else if sure && !c.o.later then err "R13 a check was left out"
  tail

theorem check_judge {node : Ku.Mean.Node} {a n : NumE} {le sure : Bool}
    (h : node.what = .check a n le sure) (l : List (Nat × Bool)) :
    Ku.Judge.does node (some l) = checkThen a n le sure (cleanJ l) := by
  unfold Ku.Judge.does checkThen cleanJ
  rw [h]
  rfl

theorem check_machine {pr : Prog} {rest : Rest} {fuel k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {a n : NumE} {le sure : Bool}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .check a n le sure) :
    step pr rest fuel (.ev k i ρ) st = (do
      let (x, s) ← a.eval st ρ
      let (y, s) ← n.eval s ρ
      if 0 ≤ x ∧ x + (if le then 0 else 1) ≤ y then doneE rest k e s ρ
      else if sure && !s.small then .bad .outside else .stop) := by
  rw [step_ev hf he]
  simp only [evE, hw]

/-- The two actual evaluations, including stop and the shared numerical
valuation. The I premise Counts is essential (NumLink). -/
theorem check_eval {ρ : Env} {st : St} {a n : NumE}
    {ν : Num.Key → Int} (ha : Ku.Cover.Out ρ st a)
    (hn : ∀ s, Same st s → Ku.Cover.Out ρ s n)
    (hv : numOf ρ st ν) (hc : Counts ρ st ν) :
    Safe (do let (x, s) ← a.eval st ρ; let (y, s) ← n.eval s ρ; pure (x,y,s))
      fun (x,y,s) => Same st s ∧ Num.Ev ν a x ∧ Num.Ev ν n y := by
  rcases ha with h | ⟨x, s, hs, h, hx⟩
  · simp [h, bind, Got.bind, Safe]
  · rcases (hn s hs).back hs with e | ⟨y, s', hs', e, hy⟩
    · simp [h, e, bind, Got.bind, Safe]
    · simp only [h, bind, Got.bind, e, pure]
      exact ⟨hs', hx ν hv hc, hy ν hv hc⟩

/-- For a check omitted by the judge, the actual two results satisfy the
check; for a retained check the false branch is a normal stop. -/
theorem check_guard {s : Num.State} {ν : Num.Key → Int}
    {a n : NumE} {x y : Int} {le sure : Bool}
    (h : Num.Holds s ν) (ha : Num.fine a = true) (hn : Num.fine n = true)
    (cert : sure = true → Num.inside s a n le = true)
    (hx : Num.Ev ν a x) (hy : Num.Ev ν n y) :
    (0 ≤ x ∧ x + (if le then 0 else 1) ≤ y) ∨ sure = false := by
  cases sure
  · exact .inr rfl
  · exact .inl (Num.inside_right h ha hn (cert rfl) hx hy)

/-- On a successful check, the new numerical fact can be transported by
the existing Num.behind_right theorem; this is not an assumed post-Cov. -/
theorem check_learn {g : Call} {ρ : Env} {st : St} {f : Fact}
    {ν : Num.Key → Int} {a n : NumE} {x y : Int} {le : Bool}
    (h : Cov g ρ st f) (hv : numOf ρ st ν) (hh : Num.Holds f.nums ν)
    (ha : Num.fine a = true) (hn : Num.fine n = true)
    (hx : Num.Ev ν a x) (hy : Num.Ev ν n y)
    (ok : 0 ≤ x ∧ x + (if le then 0 else 1) ≤ y) :
    ∃ s, Num.behind f.nums a n le = some s ∧ Cov g ρ st { f with nums := s } := by
  obtain ⟨s, he, hs⟩ := Num.behind_right hh ha hn hx hy ok.1 ok.2
  exact ⟨s, he, { h with nums := ⟨ν, hv, hs⟩ }⟩

theorem check_seq (a n : NumE) (le sure : Bool) (tail : J Unit) :
    checkThen a n le sure tail = (do checkThen a n le sure (pure ()); tail) := by
  unfold checkThen
  simp only [bind_assoc]
  funext c w
  simp [bind, ReaderT.bind, StateT.bind, read, pure]
  generalize e0 : (readThe Cx : J Cx) c w = rw
  obtain ⟨c',w'⟩ := rw
  simp only
  generalize e1 : num a c w' = nw
  obtain ⟨_,w1⟩ := nw
  simp only
  generalize e2 : num n c w1 = nw
  obtain ⟨_,w2⟩ := nw
  simp only
  split
  · simp [bind, ReaderT.bind, StateT.bind, get, getThe, modify, modifyGet, err, upd, MonadStateOf.get, MonadStateOf.modifyGet, liftM, monadLift, MonadLift.monadLift, StateT.get, StateT.modifyGet, pure]
    split <;> cases hb : Num.behind w2.f.nums a n le <;> simp [bind, ReaderT.bind, StateT.bind, StateT.modifyGet, pure]
    all_goals rfl
  · split <;> rfl

def checkRead (c : Cx) (w : W) (a n : NumE) : W :=
  (num n c (num a c w).2).2
theorem check_num_fact {c : Cx} {w : W} {a n : NumE} {le sure : Bool}
    {s : Num.State} (hc : c.nums = true)
    (hb : Num.behind (checkRead c w a n).f.nums a n le = some s) :
    ((checkThen a n le sure (pure ()) c) w).2.f = {(checkRead c w a n).f with nums := s} := by
  unfold checkThen checkRead at *
  simp [bind, ReaderT.bind, StateT.bind, read, pure]
  have hread : (readThe Cx : J Cx) c w = (c,w) := rfl
  rw [hread]
  simp only
  generalize e1 : num a c w = nw at *
  obtain ⟨_,w1⟩ := nw
  simp only at *
  generalize e2 : num n c w1 = nw at *
  obtain ⟨_,w2⟩ := nw
  simp only at *
  simp only [hc, ite_true]
  simp [bind, ReaderT.bind, StateT.bind, get, getThe, modify, modifyGet, err, upd, MonadStateOf.get, MonadStateOf.modifyGet, liftM, monadLift, MonadLift.monadLift, StateT.get, StateT.modifyGet, pure]
  split <;> simp [hb, bind, ReaderT.bind, StateT.bind, StateT.modifyGet, pure] <;> rfl

/-- The two judge reads may weaken facts. E proves Cov of their actual
output, not that the facts remain unchanged. -/
theorem check_reads {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {a n : NumE} (h : Before c g ρ st w) (settled : Settled g ρ st)
    (ta : NumTy c g ρ a) (tn : NumTy c g ρ n)
    (oa : Ok c (num a c w).2) (on : Ok c (checkRead c w a n)) :
    Cov g ρ st (checkRead c w a n).f ∧ Ku.Cover.Out ρ st a ∧
      ∀ s, Same st s → Ku.Cover.Out ρ s n := by
  obtain ⟨hca,ha⟩ := (tri_num h.tab h.typ settled ta).spec w h.cov oa
  have hcn := (tri_num h.tab h.typ settled tn).spec (num a c w).2 hca on
  refine ⟨hcn.1,ha,?_⟩
  intro s hs
  have hsettled : Settled g ρ s := by simpa only [Settled, hs.var] using settled
  exact ((tri_num (hs.tab h.tab) (hs.typ h.typ) hsettled tn).spec
     (num a c w).2 (hs.cov hca) on).2

/-- I: the valuation is shared by the two machine evaluations, and the
judge may omit a check only when inside is true. The exact update is
check_num_fact, not an assumption. -/
structure CheckNumbers (c : Cx) (g : Call) (ρ : Env) (st : St)
    (w : W) (a n : NumE) (le sure : Bool) (ν : Num.Key → Int) : Prop where
  value : numOf ρ st ν
  counts : Counts ρ st ν
  holds : Num.Holds (checkRead c w a n).f.nums ν
  enabled : c.nums = true
  tyA : NumTy c g ρ a
  tyN : NumTy c g ρ n
  okA : Ok c (num a c w).2
  okN : Ok c (checkRead c w a n)
  fineA : Num.fine a = true
  fineN : Num.fine n = true
  omitted : sure = true → Num.inside (checkRead c w a n).f.nums a n le = true

/-- Successful checks preserve the updated numeric Cov by E/I. On a
failed check no omitted check can reach .bad, by inside_right. -/
theorem event_check {pr : Prog} {rest : Rest} {fuel k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {a n : NumE} {le sure : Bool}
    {c : Cx} {g : Call} {w : W} {ν : Num.Key → Int} {Q : Val × St → Prop}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .check a n le sure) (h : Before c g ρ st w)
    (settled : Settled g ρ st) (num : CheckNumbers c g ρ st w a n le sure ν)
    (okClean : Ok c ((cleanJ e.gone c) ((checkThen a n le sure (pure ()) c) w).2).2)
    (clean : ∀ s, CleanRule c rest g ρ s ((checkThen a n le sure (pure ()) c) w).2 e.gone)
    (guard : ∀ s, GuardRule ρ s e)
    (edge : ∀ g', EdgeRule rest k e g' ρ ((cleanJ e.gone c) ((checkThen a n le sure (pure ()) c) w).2).2.f Q) :
    Safe (step pr rest fuel (.ev k i ρ) st) Q := by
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
  obtain ⟨hc,ha,hn⟩ := check_reads h settled num.tyA num.tyN num.okA num.okN
  exact Safe.bind (check_eval ha hn num.value num.counts) fun (x,y,s) _ ⟨hs,hx,hy⟩ => by
    dsimp only
    by_cases h : 0 ≤ x ∧ x + (if le then 0 else 1) ≤ y
    · rw [ite_eq_left h]
      obtain ⟨j,hj,hcov⟩ := check_learn hc num.value num.holds num.fineA num.fineN hx hy h
      have hcov' : Cov g ρ s ((checkThen a n le sure (pure ()) c) w).2.f := by
        rw [check_num_fact num.enabled hj]
        exact hs.cov hcov
      exact done_cov hcov' okClean (clean s) guard edge (by intro p hp; rw [hw] at hp; cases hp)
    · rw [ite_eq_right h]
      rcases check_guard num.holds num.fineA num.fineN num.omitted hx hy with he | he
      · exact (h he).elim
      · simp [he, Safe]

#print axioms check_seq
#print axioms check_num_fact
#print axioms check_reads
#print axioms event_check
#print axioms check_judge
#print axioms check_machine
#print axioms check_eval
#print axioms check_guard
#print axioms check_learn
end Ku.Event

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
theorem event_check {pr : Prog} {rest : Rest} {fuel k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {a n : NumE} {le sure : Bool}
    {c : Cx} {g : Call} {w w0 : W} {ν : Num.Key → Int} {M : Form}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .check a n le sure) (haAt : At c g ρ st w0.f)
    (live : Live M.S g k ρ st (M.dead k i))
    (ctx : c = M.cx k) (start : w0 = reset w i)
    (hjNode : (c.f.evs.getD i default).what = .check a n le sure)
    (gone : c.f.gone.map (·.getD i []) = some e.gone)
    (num : CheckNumbers c g ρ st w0 a n le sure ν)
    (okClean : Ok c ((cleanJ e.gone c) ((checkThen a n le sure (pure ()) c) w0).2).2)
    (clean : ∀ s, CleanRule M.S c k rest g ρ s ((checkThen a n le sure (pure ()) c) w0).2 e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : GuardRule c ρ e (judgeAfter c i w).f)
    (selected : SelectedRule c i w ρ e)
    (edge : EdgeRule M rest k i w g ρ) :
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
  obtain ⟨hc,ha,hn⟩ := check_reads ⟨haAt.cov,haAt.typ,haAt.tab⟩ live.settled num.tyA num.tyN num.okA num.okN
  exact Safe.bind (check_eval ha hn num.value num.counts) fun (x,y,s) _ ⟨hs,hx,hy⟩ => by
    dsimp only
    by_cases h : 0 ≤ x ∧ x + (if le then 0 else 1) ≤ y
    · rw [ite_eq_left h]
      obtain ⟨j,hj,hcov⟩ := check_learn hc num.value num.holds num.fineA num.fineN hx hy h
      have hcov' : Cov g ρ s ((checkThen a n le sure (pure ()) (M.cx k)) (reset w i)).2.f := by
        rw [check_num_fact num.enabled hj]
        exact hs.cov hcov
      exact done_live_dead (w := w) (i := i) (Grown.refl _) ⟨hcov',hs.typ haAt.typ,hs.tab haAt.tab⟩ (live.same hs) okClean (clean s)
        (by unfold judgeAfter; rw [gone,check_judge hjNode,check_seq a n le sure (cleanJ e.gone)]; rfl)
        dead guard selected edge (by intro p hp; rw [hw] at hp; cases hp)
    · rw [ite_eq_right h, hs.small, live.real]
      rcases check_guard num.holds num.fineA num.fineN num.omitted hx hy with he | he
      · exact (h he).elim
      · simp [he, Safe]
#print axioms event_check
end Ku.Event.Revised
