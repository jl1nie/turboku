import Ku.EventPastControl
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

-- Exact equality rather than Fact.has: the replay checker must compare
-- the complete result of Judge.goes, including error and cleanup lists.
deriving instance DecidableEq for Fact
deriving instance DecidableEq for W

def withGone (c : Cx) (l : Array (List (Nat × Bool))) : Cx :=
  {c with f := {c.f with gone := some l}}

def withoutGone (c : Cx) : Cx := {c with f := {c.f with gone := none}}

/-- A finite post-solve certificate check on the actual incoming W.
It compares automatic cleanup against stored cleanup at the final
table, not at an arbitrary state or an earlier iteration. -/
def goneReplayCheck (c : Cx) (l : Array (List (Nat × Bool))) (i : Nat) (w : W) : Bool :=
  decide (goes (withGone c l) i w = goes (withoutGone c) i w)

theorem gone_replay_exact {c : Cx} {l : Array (List (Nat × Bool))} {i : Nat} {w : W}
    (check : goneReplayCheck c l i w = true) :
    goes (withGone c l) i w = goes (withoutGone c) i w := by
  exact of_decide_eq_true check

theorem gone_replay_ok {c : Cx} {l : Array (List (Nat × Bool))} {i : Nat} {w : W}
    (check : goneReplayCheck c l i w = true)
    (ok : Ok (withoutGone c) (goes (withoutGone c) i w).1) :
    Ok (withGone c l) (goes (withGone c l) i w).1 := by
  rw [gone_replay_exact check]
  exact ok

theorem gone_replay_edges {c : Cx} {l : Array (List (Nat × Bool))} {i : Nat} {w : W}
    (check : goneReplayCheck c l i w = true) {t : Nat} {f : Fact} :
    (t,f) ∈ (goes (withGone c l) i w).2 ↔ (t,f) ∈ (goes (withoutGone c) i w).2 := by
  rw [gone_replay_exact check]

theorem gone_replay_same_fact {c : Cx} {l : Array (List (Nat × Bool))} {i : Nat} {w : W}
    (check : goneReplayCheck c l i w = true) :
    (goes (withGone c l) i w).1.f = (goes (withoutGone c) i w).1.f :=
  congrArg (fun x : W × List (Nat × Fact) => x.1.f) (gone_replay_exact check)

/-- A fixed-point witness is the finite final-pass set of actual incoming
states. Validate every entry before using its facts with stored gone.
Constructing this witness from the partial solver is a separate I task. -/
def goneReplayTableCheck (c : Cx) (l : Array (List (Nat × Bool)))
    (rows : List (Nat × W)) : Bool :=
  rows.all fun (i,w) => goneReplayCheck c l i w

theorem gone_replay_table {c : Cx} {l : Array (List (Nat × Bool))} {rows : List (Nat × W)}
    (check : goneReplayTableCheck c l rows = true) {i : Nat} {w : W}
    (h : (i,w) ∈ rows) :
    goes (withGone c l) i w = goes (withoutGone c) i w := by
  exact gone_replay_exact (List.all_eq_true.mp check (i,w) h)

#print axioms gone_replay_exact
#print axioms gone_replay_ok
#print axioms gone_replay_edges
#print axioms gone_replay_same_fact
#print axioms gone_replay_table
end Ku.Event.Revised
