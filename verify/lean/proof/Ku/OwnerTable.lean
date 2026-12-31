import Ku.Owner
/-! # A table for `takes`, and examples

Nothing has to be proven of how the table is made: `takes` looks at it. -/
namespace Ku.Owner
open Ku.Base Ku.Judge Ku.Cover
def K.join (a b : K) : K := if a == b then a else .maybe
def Tab.join (l : List Nat) (A B : Tab) : Tab := l.map fun x => (x, (A.has x).join (B.has x))
/-- From the first event on, until nothing is new. -/
def tableOf (S : World) (pr : Prog) (k : Nat) (f : Fun) : List (Option Tab) := Id.run do
  let own := (mine pr k).eraseDups.filter (pr.solo k)
  let mut t : Array (Option Tab) := (Array.replicate f.evs.length none).setIfInBounds 0 (some (f.params.map (·, .held)))
  for _ in List.range (3 * own.length + 3) do
    for (e, i) in f.evs.zipIdx do
      if let some A := t.getD i none then if let some B := ev S pr k A e then
        for j in e.to do t := t.setIfInBounds j (some (match t.getD j none with | none => own.map fun x => (x, B.has x) | some C => C.join own B))
  return t.toList
def tables (S : World) (pr : Prog) : Tables := pr.funs.zipIdx.map fun (f, k) => tableOf S pr k f
/-- The first event of each function that is refused. -/
def why (S : World) (pr : Prog) (t : Tables) : List (Nat × Nat) := pr.funs.zipIdx.filterMap fun (f, k) => if f.prim != .no then none else
  (f.evs.zipIdx.find? fun (e, i) => match t.get k i with | some A => (ev S pr k A e).isNone | none => false).map fun (_, i) => (k, i)
/-! ## Examples: `own struct H { a: u8 } drop d`; 0 is `main`, 1 is `d`, 2 is `eat(h: H)`, 3 is `fill(p: &mut H)` -/
namespace Example
def H : Ty := .struct 0 []
def D : Defs := { (default : Defs) with structs := #[{ (default : StructDef) with name := "H", fields := [("a", .u8)], own := true, drop := some 1 }] }
def S : World where
  D := D
  globs := 1
  glob := fun _ => .u8
  params := fun k => if k = 1 ∨ k = 2 then [H] else if k = 3 then [.lent H true] else []
  ret := fun _ => .void
  ty := fun k x => if (k, x) ∈ [(0, 0), (0, 3), (1, 0), (2, 0), (3, 1), (3, 2)] then H else if (k, x) ∈ [(0, 2), (3, 0)] then .lent H true else if (k, x) = (1, 1) then .u8 else .void
def h : Do := .def_ 0 (.own 1) [.num (.lit 1)]
def eat (r : Nat) : Do := .call r (.fn 2) [0]
def line (l : List (Do × List (Nat × Bool))) : List Ev := l.zipIdx.map fun ((d, g), i) => { what := d, gone := g, to := match d with | .ret _ => [] | _ => [i + 1] }
def prog (main : List Ev) : Prog := { globs := [.int 0], funs := [{ params := [], evs := main, solo := [0, 3] },
  { params := [0], solo := [0], evs := line [(.begin_ 1 .none, []), (.open_ ⟨.var 0, []⟩ [(1, .take ⟨.var 0, [.part 0]⟩ false)] true, []), (.ret none, [])] },
  { params := [0], solo := [0], evs := line [(.ret none, [(0, false)])] },
  { params := [0], solo := [1, 2], evs := line [(.def_ 1 (.own 1) [.num (.lit 2)], []), (.swap 2 ⟨.var 0, [.to]⟩ 1, []), (.ret none, [(2, false)])] }] }
def yes (main : List Ev) : Bool := takes S (prog main) (tables S (prog main))
/-- What the machine says: is something lost, or which way it breaks. -/
def says (main : List Ev) : String := match (prog main).go 60 0 [1, 0, 1] with | .ok (_, st) => if st.lost then "lost" else "fine" | .bad w => reprStr w | .stop => "stop"
-- cleaned up at the end; given away; filled behind a reference and given away
#guard yes (line [(h, []), (.ret none, [(0, false)])]) && says (line [(h, []), (.ret none, [(0, false)])]) == "fine"
#guard yes (line [(h, []), (eat 1, []), (.ret none, [])]) && says (line [(h, []), (eat 1, []), (.ret none, [])]) == "fine"
def filled : List Ev := line [(h, []), (.def_ 2 .same [.lend ⟨.var 0, []⟩ true .one], []), (.call 1 (.fn 3) [2], []), (eat 1, []), (.ret none, [])]
#guard yes filled && says filled == "fine"
-- given away on one way only: cleaned up if it is there
def oneWay (sure : Bool) : List Ev := [{ what := h, to := [1, 2] }, { what := eat 1, to := [3] }, { what := .point, to := [3] }, { what := .ret none, gone := [(0, !sure)], to := [] }]
#guard yes (oneWay false) && says (oneWay false) == "fine"
#guard !yes (oneWay true)
-- lost: at the end, and by another value; cleaned up twice; given away twice
#guard !yes (line [(h, []), (.ret none, [])]) && says (line [(h, []), (.ret none, [])]) == "lost"
#guard !yes (line [(h, []), (h, []), (.ret none, [(0, false)])]) && says (line [(h, []), (h, []), (.ret none, [(0, false)])]) == "lost"
#guard !yes (line [(h, []), (eat 1, []), (.ret none, [(0, false)])]) && says (line [(h, []), (eat 1, []), (.ret none, [(0, false)])]) == "Ku.Base.Why.again"
#guard !yes (line [(h, []), (eat 1, []), (eat 1, []), (.ret none, [])]) || says (line [(h, []), (eat 1, []), (eat 1, []), (.ret none, [])]) != "lost"
-- copied
#guard !yes (line [(h, []), (.def_ 3 .same [.take ⟨.var 0, []⟩ false], []), (.ret none, [(0, false), (3, false)])])
end Example
end Ku.Owner
