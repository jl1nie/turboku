import Ku.Marks
/-! Writes all small programs of the shapes below as ku text, each with what the model says of it and what it prints. -/
open Ku.Marks
namespace Ku.MarksAsk
def ns := [0, 1]
instance : Inhabited Stmt := ⟨.skip⟩
def norm (ms : List Nat) (A : Abs) : Abs :=
  let h := ms.filter A.held
  let d := ns.map fun x => (A.dep x).map fun S => ms.filter S
  { held := h.contains, dep := fun x => (d[x]?.getD none).map fun l => l.contains }
def same (ms : List Nat) (A B : Abs) : Bool := sub ns ms A B && sub ns ms B A
/-- Puts in what holds at each loop: the statement, what holds behind it, and what holds at each `break` and `continue`. -/
partial def infer (seen : Nat → Bool) : Stmt → List Nat → List Nat → Abs → Stmt × Option Abs × List (Bool × Abs)
  | .seq a b, i, o, A =>
    let (a, r, l) := infer seen a i o A
    match r with
    | none => (.seq a b, none, l)
    | some B => let (b, r, l') := infer seen b i o B; (.seq a b, r, l ++ l')
  | .choice a b, i, o, A =>
    let (a, r, l) := infer seen a i o A
    let (b, r', l') := infer seen b i o A
    (.choice a b, match r, r' with
      | some B, some B' => some (norm (i ++ o) (meet (i ++ o) B B'))
      | some B, none => some B
      | none, r' => r', l ++ l')
  | .scope m s, i, o, A =>
    let (s, r, l) := infer seen s (m :: i) o (A.free m)
    (.scope m s, r.map fun B => norm (i ++ o) (if B.held m then B.kill m else B), l)
  | .loop _ _ s, i, o, A =>
    let ms := i ++ o
    let rec go : Nat → Abs → Stmt × Option Abs × List (Bool × Abs)
      | 0, I => (.loop I I s, none, [])
      | n + 1, I =>
        let (s', r, l) := infer seen s [] ms I
        let back := (r.map fun B => (false, B)).toList ++ l.filter (!·.1)
        let I' := norm ms (back.foldl (fun I B => let B' := (kills I.held ms B.2).2; { I with dep := fun x => join1 (I.dep x) (B'.dep x) }) I)
        if same ms I I' then
          match l.filter (·.1) with
          | [] => (.loop I I s', none, [])
          | e :: es => let E := es.foldl (fun E B => norm ms (meet ms E B.2)) e.2; (.loop I E s', some E, [])
        else go n I'
    go 12 (norm ms A)
  | .leave b, i, o, A => (.leave b, none, [(b, norm o (kills (fun _ => false) i A).2)])
  | s, i, o, A => (s, (plan ns seen s { inner := i, outer := o, turn := none } A).bind (fun r => r.2.map (norm (i ++ o))), [])

structure Tr where
  σ : State
  mask : Nat
  h : Nat
  broke : Bool
def Tr.say (t : Tr) (c : Nat) : Tr := { t with h := (t.h * 31 + c) % 65536 }
def tab (n : Nat) (f : Nat → α) : Array α := ((List.range n).map f).toArray
def tidy (σ : State) : State :=
  let p := tab σ.many σ.place; let l := tab σ.many σ.live; let c := tab σ.many σ.child; let v := tab 2 σ.var; let w := tab 12 σ.was
  { σ with place := fun i => p.getD i 0, live := fun i => l.getD i false, child := fun i => c.getD i none, var := fun i => v.getD i 0, was := fun i => w.getD i 0 }
def look (t : Tr) (x : Nat) : Tr := if t.σ.live (t.σ.var x) then t else { t with broke := true }
def exec : Nat → Code → Tr → Out × Tr
  | 0, _, t => (.bad, { t with h := 99999 })
  | n + 1, k, t =>
    let ok (t : Tr) : Out × Tr := (.done, { t with σ := tidy t.σ })
    match k with
    | .skip => (.done, t)
    | .seq a b => match exec n a t with
      | (.done, t) => exec n b t
      | r => r
    | .choice a b => let t' := { t with mask := t.mask / 2 }; if t.mask % 2 = 1 then exec n a t' else exec n b t'
    | .loop s => match exec n s t with
      | (.leave true, t) => (.done, t)
      | (.bad, t) => (.bad, t)
      | (_, t) => exec n (.loop s) t
    | .leave b => (.leave b, t)
    | .take m => ok ({ t with σ := t.σ.set m t.σ.top }.say 3)
    | .anew m => ok (({ t with σ := (t.σ.back (t.σ.was m)).set m t.σ.top }.say 3).say 4)
    | .kill m => ok ({ t with σ := t.σ.back (t.σ.was m) }.say 4)
    | .new x y => ok { look t y with σ := t.σ.make x y }
    | .copy x y => ok { t with σ := t.σ.put x (t.σ.var y) }
    | .next x y => ok { look t y with σ := t.σ.put x ((t.σ.child (t.σ.var y)).getD (t.σ.var y)) }
    | .use x => let t := look t x; ok (t.say (t.σ.var x))
def runs (k : Code) : List Tr := (List.range 16).map fun m => (exec 400 k { σ := start, mask := m, h := 0, broke := false }).2

/-! ## As text -/
def cond := Stmt.choice .skip (.leave true)
def dflt : Abs := first
def while_ (s : Stmt) : Stmt := .loop dflt dflt (.seq cond s)
def tx (fn : Bool) : Stmt → String
  | .skip => ""
  | .seq a b => let x := tx fn a; let y := tx fn b; if x = "" then y else if y = "" then x else x ++ "\n " ++ y
  | .choice a b => "if c() { " ++ tx fn a ++ " }" ++ (match b with | .skip => "" | b => " else { " ++ tx fn b ++ " }")
  | .scope m (.seq (.mark n) s) => if m = n then s!"\{ {if s.marks.contains m then "var" else "let"} m{m} = mark()\n {tx fn s} }" else s!"\{ var m{m}: Mark\n m{n} = mark()\n {tx fn s} }"
  | .scope m s => s!"\{ var m{m}: Mark\n {tx fn s} }"
  | .loop _ _ (.seq _ s) => "while c() { " ++ tx false s ++ " }"
  | .loop _ _ _ => "?"
  | .leave true => if fn then "return x0" else "break"
  | .leave false => "continue"
  | .mark m => s!"m{m} = mark()"
  | .back m => s!"back(m{m})"
  | .stay m => s!"stay(m{m})"
  | .new x y => s!"x{x} = cons(x{y})"
  | .copy x y => s!"x{x} = x{y}"
  | .next x y => if x = y then s!"if let Some(n) = x{y}.next \{ x{x} = n }" else s!"if let Some(n) = x{y}.next \{ x{x} = n } else \{ x{x} = x{y} }"
  | .use x => s!"at(x{x})"
/-- The whole function: `s`, and at its end `return x0`, which the caller uses. -/
def whole (s : Stmt) : Stmt := .seq (.loop dflt dflt (.seq s (.leave true))) (.use 0)

/-! ## The shapes -/
def A (m : Nat) : List Stmt := [.mark m, .back m, .stay m]
def N : List Stmt := [.new 0 0, .new 1 1, .new 1 0, .copy 0 1, .copy 1 0, .next 0 0, .next 1 0, .use 0, .use 1]
def all2 (l r : List Stmt) : List Stmt := l.flatMap fun a => r.map (.seq a)
/-- every k-th -/
def some_ (k : Nat) (l : List Stmt) : List Stmt := (l.zipIdx.filter fun p => p.2 % k = p.2 / k % k).map (·.1)
def L := A 0 ++ N
def fin : List Stmt := [.skip, .use 1]
def lets (l : List Stmt) : List Stmt := l.map fun s => .scope 0 (.seq (.mark 0) s)
def vars (l : List Stmt) : List Stmt := l.map (.scope 0)
def one : List (String × List Stmt) :=
  let l1 := L; let l2 := all2 L L; let l3 := all2 L l2
  let ways := L.flatMap fun a => (Stmt.skip :: L).map fun b => Stmt.choice a b
  let jump := (Stmt.skip :: L).flatMap fun a => [true, false].map fun b => Stmt.choice (.seq a (.leave b)) .skip
  let ret := (Stmt.skip :: L).map fun a => Stmt.choice (.seq a (.leave true)) .skip
  [("let", all2 (lets (l1 ++ l2)) fin ++ some_ 3 (all2 (lets l3) fin)), ("var", all2 (vars l2) fin ++ some_ 5 (all2 (vars l3) fin)),
   ("if", all2 (lets ways) fin ++ some_ 3 (all2 (lets (all2 ways L)) fin) ++ some_ 5 (all2 (lets (all2 L ways)) fin) ++ some_ 5 (all2 (vars (all2 ways L)) fin)),
   ("while", all2 (lets (l1.map while_)) fin ++ all2 (lets (l2.map while_)) fin ++ some_ 3 (all2 (vars (all2 (l2.map while_) L)) [.skip]) ++ some_ 5 (all2 (lets (l3.map while_)) fin)),
   ("inside", all2 ((lets l2).map while_) fin ++ all2 ((vars l2).map while_) fin ++ some_ 5 (all2 ((lets l3).map while_) fin)),
   ("break", all2 (lets (jump.map while_)) fin ++ some_ 5 (all2 (lets ((all2 L (all2 jump L)).map while_)) fin) ++ some_ 5 (all2 ((lets (all2 L (all2 jump L))).map while_) fin) ++ some_ 7 (all2 ((vars (all2 L (all2 jump L))).map while_) fin)),
   ("return", lets (all2 ret L) ++ lets (all2 L ret) ++ some_ 3 (lets (all2 L (all2 ret L))) ++ some_ 5 (vars (all2 L (all2 ret L))))]
def two : List (String × List Stmt) :=
  let l := A 0 ++ A 1 ++ [.new 0 0, .new 1 0, .copy 0 1, .next 1 0, .use 0, .use 1]
  let l2 := all2 l l
  let both (l : List Stmt) : List Stmt := l.map fun s => .scope 0 (.seq (.mark 0) (.scope 1 (.seq (.mark 1) s)))
  let ways := l.flatMap fun a => (Stmt.skip :: l).map fun b => Stmt.choice a b
  [("two", both l2 ++ some_ 3 (both (all2 l l2)) ++ some_ 3 (both (all2 ways l)) ++ some_ 3 (both (l2.map while_)) ++
     some_ 3 (l2.map fun s => Stmt.scope 0 (.seq (.mark 0) (.seq (.new 1 0) (while_ (.scope 1 (.seq (.mark 1) s)))))))]
/-- `k` marks before, of which nothing stays. -/
def more : List (String × List Stmt) :=
  let pad (k : Nat) (s : Stmt) : Stmt := (List.range k).foldr (fun i s => .seq (.scope (i + 2) (.seq (.mark (i + 2)) (.stay (i + 2)))) s) s
  let l := lets L ++ lets (all2 L L)
  [("seven", l.map (pad 7)), ("eight", l.map (pad 8)), ("nine", (some_ 5 l).map (pad 9))]

/-- The marks are right, whatever becomes of the nodes. -/
def marksOk (s : Stmt) : Bool := (plan ns (fun _ => false) (infer (fun _ => false) s [] [] first).1 none_ first).isSome
def says (p : String × Nat × Stmt) : String :=
  let s := whole p.2.2
  let (s, _, _) := infer s.seen s [] [] first
  let was := old ns s
  let now := check ns s
  let r := was.map runs
  let broke := (r.map fun l => l.any (·.broke)).getD false
  let hs := (r.map fun l => " ".intercalate (l.map fun t => toString t.h)).getD ""
  s!"### {p.1} {p.2.1}|{now.isSome},{was.isSome},{broke}|{if broke then "" else hs}\nfn go_@() -> Shared<Node> \{ var x0 = cons0()\n var x1 = x0\n {tx true p.2.2}\n return x0 }\nfn t_@(c9: bool) \{ for m in 0..16 \{ begin()\n mask = m\n at(go_@())\n if bad \{ print(\"BAD\{m} \") }\n print(\"\{h} \") } }\n"
def main (a : List String) : IO Unit := do
  let l := if a.head? = some "more" then more else one ++ two
  for (n, ss) in l do
    let mut i := 0
    for s in ss do
      -- of those where only the use of the mark is wrong, one of 8 is enough
      if marksOk (whole s) || i % 8 = 0 then IO.print (says (n, i, s))
      i := i + 1
end Ku.MarksAsk
def main := Ku.MarksAsk.main
