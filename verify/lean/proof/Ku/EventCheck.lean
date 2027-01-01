import Ku.EventCore
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def checkJ (a n : NumE) (le sure : Bool) : J Unit := do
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

#print axioms check_machine
#print axioms check_eval
#print axioms check_guard
#print axioms check_learn
end Ku.Event
