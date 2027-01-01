import Ku.EventFillStep
import Ku.EventHandGeneral

namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- I/G: type, object and function-table facts after the actual hand.
The Cov and Said parts are proved by hand_general, not assumed here. -/
def HandStateRule (c : Cx) (g : Call) (ρ : Env) (st : St) (x : Nat) (own : Bool) : Prop :=
  ∀ v s, st.hand ρ x own = .ok (v,s) → Typ c g ρ s ∧ Tab c g ρ s ∧ Mem g.S g.T s

/-- General hand (references/owners/captured code) followed by a typed
nested fill to which E's tri_find applies. The actual write is produced
by nested_write_wr, and the actual store loop by fill_store_tri. -/
theorem event_fill_general_nested {pr : Prog} {rest : Rest} {fuel k i x : Nat}
    {fn : Fun} {e : Ev} {p : Place} {ρ : Env} {st : St}
    {c : Cx} {g : Call} {w : W} {Q : Val × St → Prop}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .fill p x) (agree : pr.solo k x = c.D.own (handTy c x))
    (h : Before c g ρ st w)
    (full : (w.f.vs.getD x {}).has = .full)
    (okHand : Ok c ((hand x c) w).2)
    (move : pr.solo k x = true → HandMoveRule c g ρ st w x)
    (handState : HandStateRule c g ρ st x (pr.solo k x))
    (ty : ReadType c g ρ p (handTy c x) false)
    (rootFull : ∀ y, p.root = .var y → (((hand x c) w).2.f.vs.getD y {}).has = .full)
    (okFind : Ok c (fillFind c ((hand x c) w).2 p).2)
    (okStores : Ok c (fillPost c ((hand x c) w).2 p ((hand x c) w).1))
    (nested : ∀ v s a s', st.hand ρ x (pr.solo k x) = .ok (v,s) →
      s.place ρ p = .ok (a,s') → a.way ≠ [])
    (rely : Rely c g ρ)
    (free : FillFree c (fillFind c ((hand x c) w).2 p).1.at_
      (turns g.S.D (handTy c x)) (fillFind c ((hand x c) w).2 p).2.f)
    (apart : ∀ q ∈ (fillFind c ((hand x c) w).2 p).1.at_,
      Apart c g ρ q (turns g.S.D (handTy c x)))
    (freeV : ∀ q ∈ (fillFind c ((hand x c) w).2 p).1.at_,
      Free c q (turns g.S.D (handTy c x)) ((hand x c) w).1.v.loans)
    (node : ∀ v s a s', st.hand ρ x (pr.solo k x) = .ok (v,s) →
      s.place ρ p = .ok (a,s') → (g.T a.o).node = true →
        ∀ r ∈ refs v, There s' r ∧ Firm g r)
    (aside : ∀ v s a s' s'', st.hand ρ x (pr.solo k x) = .ok (v,s) →
      s.place ρ p = .ok (a,s') → s'.write a v = .ok s'' →
      Aside g ρ s'' (fillFact c ((hand x c) w).2 p ((hand x c) w).1))
    (okClean : Ok c ((cleanJ e.gone c) (fillPost c ((hand x c) w).2 p ((hand x c) w).1)).2)
    (clean : ∀ s, CleanRule c rest g ρ s (fillPost c ((hand x c) w).2 p ((hand x c) w).1) e.gone)
    (guard : ∀ s, GuardRule ρ s e)
    (edge : ∀ g', EdgeRule rest k e g' ρ ((cleanJ e.gone c) (fillPost c ((hand x c) w).2 p ((hand x c) w).1)).2.f Q) :
    Safe (step pr rest fuel (.ev k i ρ) st) Q := by
  rw [fill_machine hf he hw]
  refine Safe.bind (hand_general h full agree okHand move) fun (v,s) hh ⟨hc,hsaid,hfull,hfit⟩ => ?_
  obtain ⟨ht,hb,hm⟩ := handState v s hh
  have hwrite := fill_place_write ⟨hc,ht,hb⟩ hm ty rootFull hsaid hfit hfull
    okFind okStores (nested v s · · hh) rely free apart freeV
    (node v s · · hh) (aside v s · · · hh)
  change Safe ((s.place ρ p).bind fun (a,s) => (s.write a v).bind (fun s => doneE rest k e s ρ)) Q
  have eq : ((s.place ρ p).bind fun (a,s) => (s.write a v).bind (fun s => doneE rest k e s ρ)) =
    ((s.place ρ p).bind fun (a,s) => s.write a v).bind (fun s => doneE rest k e s ρ) := by
    cases hplace : s.place ρ p with
    | ok q => obtain ⟨a,s⟩ := q; cases hwr : s.write a v <;> simp [Base.Got.bind,hwr]
    | stop => rfl
    | bad z => rfl
  rw [eq]
  exact Safe.bind hwrite fun s _ hc =>
    done_cov hc okClean (clean s) guard edge (by intro p hp; rw [hw] at hp; cases hp)

#print axioms event_fill_general_nested
end Ku.Event
