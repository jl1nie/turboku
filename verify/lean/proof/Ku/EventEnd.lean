import Ku.EventCore
import Ku.Runs
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def endsJ (l : List Nat) (gone : List (Nat × Bool)) : J Unit := do
  cleanJ gone
  for x in l do
    if (← vf x).has != .none && !(← vf x).free then if ← isOwned (← ty x) then err s!"R2 {x} ends and is not cleaned up"
    setV x {}
    unsay x
    write { loc := .var x } .gone
    loses x
    upd fun f => { f with marks := f.marks.map fun m => { m with young := m.young.filter (· != .var x), sure := m.sure.filter (· != x) } }

theorem end_judge {node : Ku.Mean.Node} {l : List Nat}
    (h : node.what = .end_ l) (gone : List (Nat × Bool)) :
    Ku.Judge.does node (some gone) = endsJ l gone := by
  unfold Ku.Judge.does endsJ cleanJ
  rw [h]
  rfl

theorem turn_judge {node : Ku.Mean.Node} {l : List Nat}
    (h : node.what = .turn l) (gone : List (Nat × Bool)) :
    Ku.Judge.does node (some gone) = endsJ l gone := by
  unfold Ku.Judge.does endsJ cleanJ
  rw [h]
  rfl

theorem fail_judge {node : Ku.Mean.Node} {l : List Nat}
    (h : node.what = .fail l) (gone : List (Nat × Bool)) :
    Ku.Judge.does node (some gone) = endsJ l gone := by
  unfold Ku.Judge.does endsJ cleanJ
  rw [h]
  rfl

theorem end_machine {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {l : List Nat} {ρ : Env} {st : St}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .end_ l ∨ e.what = .turn l ∨ e.what = .fail l) :
    step pr rest n (.ev k i ρ) st = (do
      let (_, s) ← rest (.vars e.gone ρ) st
      onE rest k e (ρ.ends s l) ρ) := by
  rw [step_ev hf he]
  rcases hw with hw | hw | hw <;> simp only [evE, hw]

theorem left_same {o : Nat} {s s1 s2 : St} (hs : Same s s1)
    (hl : Left o s1 s2) : Left o s s2 := by
  exact ⟨fun i b hb => hl.objs i b (by rw [hs.objs]; exact hb),
    fun i b hb => by rw [← hs.objs]; exact hl.back i b hb,
    hl.asked.trans hs.asked⟩

/-- A single actual Env.ends is E's Left, including the bookkeeping of
lost owners before killing the object. Ownership absence is separate. -/
theorem ends_one_left {st : St} {ρ : Env} {x o : Nat}
    (h : ρ.lookup x = some o) : Left o st (ρ.ends st [x]) := by
  simp only [Env.ends, List.filterMap_cons, h, List.filterMap_nil,
    List.foldl_cons, List.foldl_nil]
  change Left o st ((match st.objs[o]? with
    | some b => if b.live then st.loses b.val else st
    | none => st).kill fun i _ => [o].contains i)
  cases hb : st.objs[o]? with
  | none => simpa only [List.contains_cons, List.contains_nil, Bool.or_false] using (kill_left (o := o) (st := st))
  | some b =>
    by_cases hl : b.live = true
    · simp only [hl, ite_true]
      exact left_same (same_loses (st := st) (v := b.val)) (by simpa only [List.contains_cons, List.contains_nil, Bool.or_false] using (kill_left (o := o) (st := st.loses b.val)))
    · simp only [hl, Bool.false_eq_true, ite_false]
      simpa only [List.contains_cons, List.contains_nil, Bool.or_false] using (kill_left (o := o) (st := st))

theorem ends_one_cov {c : Cx} {g : Call} {ρ : Env} {st : St}
    {x o : Nat} {f f' : Fact}
    (hc : Cov g ρ st f) (h : ρ.lookup x = some o) (lone : Lone g ρ x o)
    (tab : Tab c g ρ st) (went : Went x f f')
    (aside : Aside g ρ (ρ.ends st [x]) f') :
    Cov g ρ (ρ.ends st [x]) f' :=
  gone_cov hc (ends_one_left h) lone tab went aside

#print axioms end_judge
#print axioms turn_judge
#print axioms fail_judge
#print axioms end_machine
#print axioms left_same
#print axioms ends_one_left
#print axioms ends_one_cov
end Ku.Event
