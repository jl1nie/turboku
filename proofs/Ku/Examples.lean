import Ku.Names
/-! # Examples: what breaks and is refused, and what has to pass

The names (A3, L1, ...) are those of `examples/names.txt`, where they stand as programs of ku. -/
namespace Ku.Ex
open Stmt Args
/-- The numbers of the types. -/
abbrev u : Nat := 0        -- a number
abbrev su : Nat := 1       -- []mut u8
abbrev E : Nat := 2        -- enum E { N(u16), S([]mut u8) }
abbrev sE : Nat := 3       -- []mut E
abbrev P : Nat := 4        -- struct P { e: E, k: u8 }
abbrev sP : Nat := 5       -- []mut P
abbrev Q : Nat := 6        -- struct Q { v: []mut E }
def types : Types := ⟨[.num, .slice 0, .enum [0, 1], .slice 2, .struct [2, 0], .slice 4, .struct [3]]⟩
def seqs : List Stmt → Stmt
  | [] => .skip
  | [a] => a
  | a :: r => .seq a (seqs r)
def g (n : Nat) : Opd := .glob n
def x (n : Nat) : Opd := .var n
structure Case where
  name : String
  pr : Prog
  main : Stmt
  /-- which way to go at each `choice` -/
  orc : List Bool := []
def Case.breaks (c : Case) : Bool := (run c.pr 60 [] c.main (init c.orc)).isBad
def Case.runs (c : Case) : Bool := (run c.pr 60 [] c.main (init c.orc)).isOk
def Case.passes (c : Case) : Bool := Ku.names c.pr c.main

/-- `if let N(&mut n) = g { s  n = .. }` -/
def look (o : Opd) (n : Nat) (s : Stmt) : Stmt := .name o 0 (.seq s (.use (x n)))

def a3drop : Case := ⟨"A3 a drop function", ⟨types, [E], [], [⟨[.view u], write (g 0)⟩]⟩,
  look (g 0) 0 (place u (hid .drop (call 0 (view (x 1) nil)))), []⟩
def a3table : Case := ⟨"A3 a function that is only in a table", ⟨types, [E], [], [⟨[], write (g 0)⟩]⟩,
  look (g 0) 0 (hid .table (call 0 nil)), []⟩
def a4 : Case := ⟨"A4 a slice in a global variable", ⟨types, [E, sE], [], []⟩,
  seqs [store (g 1) (g 0), load (g 1) (look (x 0) 1 (write (g 0)))], []⟩
def a5keep : Case := ⟨"A5 a slice that came as a parameter is kept outside",
  ⟨types, [], [[.view u]], [⟨[.fn 0], place u (callv 0 (view (x 1) nil))⟩]⟩,
  place su (seqs [call 0 (clo (store (x 0) (x 1)) nil), load (x 0) (use (x 1))]), []⟩
def recs : Prog := ⟨types, [], [[.fn 1], []],
  [⟨[.fn 0], callv 0 (clo (callv 0 (clo skip nil)) nil)⟩, ⟨[.fn 1], callv 0 nil⟩]⟩
def a5again : Case := ⟨"A5 entered again", recs,
  place E (call 0 (clo (choice (write (x 0)) (look (x 0) 2 (callv 1 nil))) nil)), [false, true]⟩

def l1 : Case := ⟨"L1 a slice of what is inside is stored", ⟨types, [E, su], [], []⟩,
  seqs [name (g 0) 0 (store (g 1) (x 0)), write (g 0), load (g 1) (use (x 0))], []⟩
def l2 : Case := ⟨"L2 a stored slice is handed over", ⟨types, [E, sE], [], [⟨[.view E], look (x 0) 1 (write (g 0))⟩]⟩,
  seqs [store (g 1) (g 0), load (g 1) (call 0 (view (x 0) nil))], []⟩
def l3 : Case := ⟨"L3 two stored slices are handed over",
  ⟨types, [E, sE, sE], [], [⟨[.view E, .view E], look (x 0) 2 (write (x 1))⟩]⟩,
  seqs [store (g 1) (g 0), store (g 2) (g 0),
    load (g 1) (load (g 2) (call 0 (view (x 0) (view (x 1) nil))))], []⟩
def l4 : Case := ⟨"L4 the struct around it is written over", ⟨types, [P, sP], [], []⟩,
  seqs [store (g 1) (g 0), load (g 1) (look (.fld (x 0) 0) 1 (write (g 0)))], []⟩
def l5 : Case := ⟨"L5 a closure that was handed over changes it", ⟨types, [E], [[]], [⟨[.fn 0], look (g 0) 1 (callv 0 nil)⟩]⟩,
  call 0 (clo (write (g 0)) nil), []⟩
def l6 : Case := ⟨"L6 a named function that was handed over changes it",
  ⟨types, [E], [[]], [⟨[.fn 0], look (g 0) 1 (callv 0 nil)⟩, ⟨[], write (g 0)⟩]⟩,
  call 0 (clo (call 1 nil) nil), []⟩
def l7 : Case := ⟨"L7 a closure sees one place by its parameter and as a global",
  ⟨types, [E], [[.view E]], [⟨[.fn 0], callv 0 (view (g 0) nil)⟩]⟩,
  call 0 (clo (look (x 0) 1 (write (g 0))) nil), []⟩
def l11 : Case := ⟨"L11 a drop function writes to what is inside", ⟨types, [E], [], [⟨[.view u], use (x 0)⟩]⟩,
  place su (seqs [name (g 0) 0 (store (x 0) (x 1)), write (g 0),
    hid .drop (load (x 0) (call 0 (view (x 1) nil)))]), []⟩
def l13 : Case := ⟨"L13 entered again: lent to another function", recs,
  place E (call 0 (clo (choice (write (x 0)) (look (x 0) 2 (call 1 (fwd 1 nil)))) nil)), [false, true]⟩
def l14 : Case := ⟨"L14 entered again: a closure inside", recs,
  place E (call 0 (clo (choice (write (x 0)) (look (x 0) 2 (call 1 (clo (callv 1 nil) nil)))) nil)), [false, true]⟩
def l15 : Case := ⟨"L15 a struct with a stored slice is lent",
  ⟨types, [E, Q], [], [⟨[.view Q], load (.fld (x 0) 0) (look (x 1) 2 (write (g 0)))⟩]⟩,
  seqs [store (.fld (g 1) 0) (g 0), call 0 (view (g 1) nil)], []⟩
def l16 : Case := ⟨"L16 who it is lent to changes it by a stored slice",
  ⟨types, [E, sE], [], [⟨[.view E], look (x 0) 1 (load (g 1) (write (x 2)))⟩]⟩,
  seqs [store (g 1) (g 0), call 0 (view (g 0) nil)], []⟩
def l19 : Case := ⟨"L19 a drop function changes it by a stored slice",
  ⟨types, [E, sE], [], [⟨[.view u], load (g 1) (write (x 1))⟩]⟩,
  seqs [store (g 1) (g 0), look (g 0) 0 (place u (hid .drop (call 0 (view (x 1) nil))))], []⟩
def l20 : Case := ⟨"L20 a drop function changes it by a view that it holds", ⟨types, [], [], [⟨[.view E], write (x 0)⟩]⟩,
  place E (place sE (seqs [store (x 1) (x 0),
    look (x 0) 2 (hid .drop (load (x 1) (call 0 (view (x 3) nil))))])), []⟩
def holes : List Case :=
  [a3drop, a3table, a4, a5keep, a5again, l1, l2, l3, l4, l5, l6, l7, l11, l13, l14, l15, l16, l19, l20]

/-! These were refused before the rule for names too. -/
def b1 : Case := ⟨"a global is changed while it is viewed", ⟨types, [E], [], []⟩, look (g 0) 0 (write (g 0)), []⟩
def b2 : Case := ⟨"a function that changes a global is called while that is viewed", ⟨types, [E], [], [⟨[], write (g 0)⟩]⟩,
  look (g 0) 0 (call 0 nil), []⟩
def b3 : Case := ⟨"who a global is lent to changes it",
  ⟨types, [E], [], [⟨[.view E], look (x 0) 1 (write (g 0))⟩]⟩, call 0 (view (g 0) nil), []⟩
def b4 : Case := ⟨"a closure that changes a local is handed over while that is viewed", ⟨types, [], [[]], [⟨[.fn 0], callv 0 nil⟩]⟩,
  place E (look (x 0) 1 (call 0 (clo (write (x 0)) nil))), []⟩
def b5 : Case := ⟨"a view of a local is stored in a global", ⟨types, [su], [], []⟩,
  seqs [place u (store (g 0) (x 0)), load (g 0) (use (x 0))], []⟩
def refused : List Case := [b1, b2, b3, b4, b5]

/-! These have to pass. -/
def ok1 : Case := ⟨"what is inside a local enum is changed", ⟨types, [], [], [⟨[.view u], use (x 0)⟩]⟩,
  place E (look (x 0) 1 (call 0 (view (x 1) nil))), []⟩
def ok2 : Case := ⟨"copied out of a stored slice and written back", ⟨types, [E, sE], [], []⟩,
  seqs [store (g 1) (g 0), load (g 1) (seqs [use (x 0), write (g 0), write (x 0)])], []⟩
def ok3 : Case := ⟨"each gets a closure that changes a variable outside",
  ⟨types, [E], [[.view E]], [⟨[.fn 0], loop (callv 0 (view (g 0) nil))⟩]⟩,
  place u (call 0 (clo (seqs [use (x 1), write (x 0)]) nil)), [true, true, false]⟩
def ok4 : Case := ⟨"who an enum is lent to writes over it", ⟨types, [], [], [⟨[.view E], write (x 0)⟩]⟩,
  place E (seqs [call 0 (view (x 0) nil), look (x 0) 1 skip]), []⟩
def fine : List Case := [ok1, ok2, ok3, ok4]
#guard (holes ++ refused).all fun c => c.breaks && !c.passes
#guard fine.all fun c => c.passes && c.runs
end Ku.Ex
