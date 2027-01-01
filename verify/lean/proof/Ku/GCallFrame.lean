import Ku.GFrame
import Ku.EventLiveCallLink
import Ku.EventPastCall
import Ku.Library
/-! # G 1, for the caller: `CallFrameRule`

F asks of G that a call leaves the variables of the caller there (`EventLiveCallLink.lean`). It follows from `run_stays`. -/
namespace Ku.G
open Ku.Base Ku.Judge Ku.Cover Ku.Event Ku.Event.Revised
set_option autoImplicit true

/-- A variable of this call is no node: so says what is known of types. -/
theorem slot_plain {c : Cx} {g : Call} {ρ : Env} {st : St} {x o : Nat} {b : Obj} (ht : TypCore c g ρ st) (hm : Mem g.S g.T st)
    (hx : ρ.lookup x = some o) (hb : st.objs[o]? = some b) : b.arena = none := by
  have h1 := (ht.vars x o hx).2
  cases e : b.arena with
  | none => rfl
  | some a => have h2 := (hm.node o b hb).mpr (by simp [e]); simp [h1] at h2

/-- **The rule that F asks for**, for every depth of the run, every callee and whatever it gets. -/
theorem call_frame_rule {pr : Prog} (own : endsOwn pr = true) (out : OutsideStays pr) {c : Cx} {g : Call} {ρ : Env} {st : St}
    (ht : TypCore c g ρ st) (hm : Mem g.S g.T st) (n j : Nat) (vs : List Val) (vars : Env) : CallFrameRule (run pr n) g ρ st j vs vars := by
  intro v s ok x o b _ hx hb hl
  have h := run_stays own out n st.objs.length (.call j vs vars) st (Nat.le_refl _) trivial (v, s) ok
  obtain ⟨b', h1, h2, _⟩ := h.live o b (List.getElem?_eq_some_iff.mp hb).1 hb hl (slot_plain ht hm hx hb)
  exact ⟨b', h1, h2⟩

/-- The same as F asks for it where a function is called: after the arguments were handed over. The premises are those of the event itself. -/
theorem call_frame_args {pr : Prog} (own : endsOwn pr = true) (out : OutsideStays pr) {S : World} {k : Nat} {d : List Nat} {c : Cx} {g : Call} {ρ : Env}
    {solo : Nat → Bool} {xs : List Nat} {st : St} {w : W} (ha : AtCore c g ρ st w.f) (live : Live S g k ρ st d) (ok : Ok c (argsRun c xs w).2)
    (rules : ArgsLiveRules c g ρ solo xs st w []) (n : Nat) :
    ∀ vs s j vars, xs.foldlM (argE solo ρ) ([], st) = .ok (vs, s) → CallFrameRule (run pr n) g ρ s j vs vars := by
  intro vs s j vars h
  have h1 := args_live_core (ps := []) ha live (by simp [PayloadsGood]) ok rules
  simp only [List.map_nil] at h1
  rw [h] at h1
  exact call_frame_rule own out h1.1.typ h1.2.1.fine.mem n j vs vars

/-! ## Code that is not in ku -/
mutual
theorem out_stays (as_ : List Val) : ∀ (o : Out) (st : St), Ends (o.make as_ st) fun p => Stays B st p.2
  | .nothing, _ => .pure .refl
  | .never, _ => .stop
  | .num .., _ => .pure (.same same_coin)
  | .ptr, _ => .pure .refl
  | .tup l, st => by unfold Out.make; exact Ends.bind _ (outs_stay as_ l st) fun _ h => .pure h
  | .own k l, st => by unfold Out.make; exact Ends.bind _ (outs_stay as_ l st) fun _ h => .pure h
  | .alt l, st => by unfold Out.make; exact (pick_stays as_ l _ _).mono fun _ h => (Stays.same same_coin).trans h
  | .part i, st => by
    unfold Out.make
    split
    · exact .pure (.same (same_coin.trans same_coin))
    · exact Ends.bind (fun _ => True) .any fun _ _ => Ends.bind (fun _ => True) .any fun _ _ => .pure (.same same_coin)
    · exact .bad
  | .text, st => .pure ((Stays.same same_coin).trans (.add rfl))
  | .fresh _, st => .pure ((Stays.same same_coin).trans (.add rfl))
  | .mark _, st => by unfold Out.make; split; exact .pure .refl; exact .bad
theorem outs_stay (as_ : List Val) : ∀ (l : List Out) (st : St), Ends (Out.makes as_ l st) fun p => Stays B st p.2
  | [], _ => .pure .refl
  | o :: r, st => by
    unfold Out.makes
    exact Ends.bind _ (out_stays as_ o st) fun p h => Ends.bind _ (outs_stay as_ r p.2) fun _ h' => .pure (h.trans h')
theorem pick_stays (as_ : List Val) : ∀ (l : List (Nat × Out)) (n : Nat) (st : St), Ends (Out.pick as_ l n st) fun p => Stays B st p.2
  | [], _, _ => .stop
  | (t, o) :: r, 0, st => by
    unfold Out.pick
    refine Ends.bind _ (out_stays (B := B) as_ o st) fun p h => ?_
    split <;> exact .pure h
  | _ :: r, n + 1, st => by unfold Out.pick; exact pick_stays as_ r n st
end
/-- Each promise of `Library.lean` keeps the variables of others there: so `OutsideStays` is no more than that code keeps its promise. -/
theorem promise_stays (p : Promise) (as_ : List Val) (st : St) : Ends (p.run as_ st) fun q => Stays B st q.2 := by
  unfold Promise.run
  refine Ends.bind (Stays B st) (fun s h => ?_) fun s h => (out_stays as_ p.out s).mono fun _ h' => h.trans h'
  have h := (fills_only h).2
  refine ⟨Nat.le_of_not_lt fun hn => ?_, fun o b _ h1 h2 h3 => ?_⟩
  · have h1 := h s.objs.length
    simp [List.getElem?_eq_getElem hn] at h1
  · have h4 := h o
    rw [h1] at h4
    cases e : s.objs[o]? with
    | none => simp [e] at h4
    | some b' => simp only [e, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h4; exact ⟨b', rfl, h4.1.trans h2, h4.2.trans h3⟩
#print axioms promise_stays
#print axioms call_frame_args
#print axioms call_frame_rule
end Ku.G
