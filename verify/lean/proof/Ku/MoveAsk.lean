import Ku.Move
/-! Writes small programs in which a value goes through one to three hands, each with what the model says of it. -/
open Ku.Move
namespace Ku.MoveAsk
partial def infer (pr : List Fun) (sc : List Nat) : Expr → Abs → Expr × Option Out :=
  let R := always
  let bin (mk : Expr → Expr → Expr) (e f : Expr) (A : Abs) (next : Way → Abs) : Expr × Option Out :=
    let (e, o) := infer pr sc e A
    match o with
    | some { n := some w, .. } => let (f, _) := infer pr sc f (next w); (mk e f, chk pr R sc (mk e f) A)
    | _ => (mk e f, chk pr R sc (mk e f) A)
  let one (mk : Expr → Expr) (e : Expr) (A : Abs) : Expr × Option Out := let e := (infer pr sc e A).1; (mk e, chk pr R sc (mk e) A)
  fun e A => match e with
  | .mk e f => bin .mk e f A (·.A)
  | .let_ x e f => bin (.let_ x) e f A fun w => w.A.set x w.d
  | .seq e f => bin .seq e f A (·.A)
  | .call k e f => bin (.call k) e f A (·.A)
  | .arr a e => let e := (infer pr (a :: sc) e A).1; (.arr a e, chk pr R sc (.arr a e) A)
  | .set x e => one (.set x) e A
  | .repl x e => one (.repl x) e A
  | .brk e => one .brk e A
  | .ret e => one .ret e A
  | .try_ b e => one (.try_ b) e A
  | .clo e => one .clo e A
  | .use e => one .use e A
  | .if_ e f => let e := (infer pr sc e A).1; let f := (infer pr sc f A).1; (.if_ e f, chk pr R sc (.if_ e f) A)
  | .match_ e x f g =>
    let (e, o) := infer pr sc e A
    let (f, g) := match o with
      | some { n := some w, .. } => ((infer pr sc f (w.A.set x w.d)).1, (infer pr sc g w.A).1)
      | _ => (f, g)
    (.match_ e x f g, chk pr R sc (.match_ e x f g) A)
  | .loop _ e =>
    let rec go : Nat → Abs → Expr × Option Out
      | 0, I => (.loop I e, none)
      | n + 1, I =>
        let (e', o) := infer pr sc e I
        match o with
        | none => (.loop I e', none)
        | some o =>
          let J := match meet (some ⟨I, some []⟩) (meet o.n o.c) with | some w => w.A.map (·.map List.eraseDups) | none => I
          if le J I then (.loop I e', chk pr R sc (.loop I e') A) else go n J
    go 9 A
  | e => (e, chk pr R sc e A)

structure Hand where
  name : String
  e : Nat → Expr → Expr
  t : Nat → String → String
def lits := "val(0)"
def coin (a b : Expr) := Expr.if_ a b
def L (e : Expr) := Expr.loop [] e
/-- `i`: the variable that it may use. -/
def hands : List Hand := [
  ⟨"let", fun i e => .let_ i e (.var i), fun i s => s!"\{ let x{i} = {s}\n x{i} }"⟩,
  ⟨"set", fun i e => .let_ i .lit (.seq (.set i e) (.var i)), fun i s => s!"\{ var x{i} = {lits}\n x{i} = {s}\n x{i} }"⟩,
  ⟨"block", fun _ e => e, fun _ s => s!"\{ {s} }"⟩,
  ⟨"if", fun _ e => coin e .lit, fun _ s => s!"if c() \{ {s} } else \{ {lits} }"⟩,
  ⟨"else", fun _ e => coin .lit e, fun _ s => s!"if c() \{ {lits} } else \{ {s} }"⟩,
  ⟨"match", fun i e => .match_ e i (.var i) .lit, fun i s => s!"\{ let z{i} = {s}\n match opt(z{i}) \{ Some(x{i}) => x{i}, None => {lits} } }"⟩,
  ⟨"match2", fun i e => .match_ e i (.var i) .lit, fun i s => s!"\{ let z{i} = {s}\n let o{i} = Some(z{i})\n match o{i} \{ Some(x{i}) => x{i}, None => {lits} } }"⟩,
  ⟨"arm", fun _ e => coin e .lit, fun _ s => s!"match c() \{ true => {s}, false => {lits} }"⟩,
  ⟨"break", fun _ e => L (.brk e), fun _ s => s!"loop \{ break {s} }"⟩,
  ⟨"break2", fun _ e => L (.seq (coin (.brk .lit) .lit) (.brk e)), fun _ s => s!"loop \{ if c() \{ break {lits} }\n break {s} }"⟩,
  ⟨"break3", fun _ e => L (.seq (coin (.brk e) .lit) (coin (.brk .lit) .lit)), fun _ s => s!"loop \{ if c() \{ break {s} }\n if !c() \{ break {lits} } }"⟩,
  ⟨"later", fun i e => .let_ i .lit (.seq (L (.seq (.set i e) (.brk .lit))) (.var i)), fun i s => s!"\{ var x{i}: T\n loop \{ x{i} = {s}\n break }\n x{i} }"⟩,
  ⟨"later2", fun i e => .let_ i .lit (.seq (coin (.set i e) (.set i .lit)) (.var i)), fun i s => s!"\{ var x{i}: T\n if c() \{ x{i} = {s} } else \{ x{i} = {lits} }\n x{i} }"⟩,
  ⟨"turn", fun i e => .let_ i .lit (.seq (L (coin (.set i e) (.brk .lit))) (.var i)), fun i s => s!"\{ var x{i} = {lits}\n while c() \{ x{i} = {s} }\n x{i} }"⟩,
  ⟨"cont", fun i e => .let_ i .lit (.seq (L (.seq (coin (.brk .lit) .lit) (.seq (.set i e) .cont))) (.var i)), fun i s => s!"\{ var x{i} = {lits}\n loop \{ if !c() \{ break }\n x{i} = {s}\n continue }\n x{i} }"⟩,
  ⟨"return", fun _ e => coin (.ret e) .lit, fun i s => s!"if c() \{ let z{i} = {s}\n return Some(z{i}) } else \{ {lits} }"⟩,
  ⟨"try", fun _ e => .try_ false (coin e .lit), fun i s => s!"\{ let o{i} = if c() \{ let z{i} = {s}\n Some(z{i}) } else \{ None }\n o{i}? }"⟩,
  ⟨"try2", fun _ e => .try_ false e, fun i s => s!"\{ let z{i} = {s}\n opt(z{i})? }"⟩,
  ⟨"clo", fun _ e => .clo e, fun i s => s!"run(|| \{ let z{i} = {s}\n Some(z{i}) })"⟩,
  ⟨"clo2", fun _ e => .clo (.ret e), fun i s => s!"run(|| \{ let z{i} = {s}\n return Some(z{i}) })"⟩,
  ⟨"replace", fun i e => .let_ i e (.repl i .lit), fun i s => s!"\{ var x{i} = {s}\n replace(&mut x{i}, {lits}) }"⟩,
  ⟨"replace2", fun i e => .let_ i .lit (.seq (.repl i e) (.var i)), fun i s => s!"\{ var x{i} = {lits}\n let z{i} = {s}\n let y{i} = replace(&mut x{i}, z{i})\n x{i} }"⟩,
  ⟨"id", fun _ e => .call 0 e .lit, fun i s => s!"\{ let z{i} = {s}\n id(z{i}) }"⟩,
  ⟨"first", fun _ e => .call 1 e .lit, fun i s => s!"\{ let z{i} = {s}\n first(z{i}, {lits}) }"⟩,
  ⟨"other", fun _ e => .call 1 .lit e, fun i s => s!"\{ let z{i} = {s}\n first({lits}, z{i}) }"⟩,
  ⟨"either", fun _ e => .call 2 .lit e, fun i s => s!"\{ let z{i} = {s}\n either({lits}, z{i}) }"⟩]
def funs : List Fun := [⟨[0], 2, .var 0⟩, ⟨[0], 2, .var 0⟩, ⟨[0, 1], 2, .if_ (.var 0) (.var 1)⟩]
def cores : List (String × Expr × String) := [("a", .view 0, "of(&a0)"), ("p", .var 0, "p"), ("q", .var 1, "q"), ("in", .arr 1 (.view 1), "{ var a1: [8]u8\n a1[0] = 5\n of(&a1) }")]
def arr0 := "var a0: [8]u8\n a0[0] = 5\n"
/-- What becomes of the value. `x9` is from outside of `a0`. -/
def ends : List Hand := [
  ⟨"give", fun _ e => .arr 0 e, fun _ s => s!"{arr0} let z1 = {s}\n return Some(z1)"⟩,
  ⟨"used", fun _ e => .arr 0 (.let_ 8 e (.seq (.use (.var 8)) .lit)), fun _ s => s!"{arr0} let x8 = {s}\n see(&x8)\n return Some({lits})"⟩,
  ⟨"later", fun _ e => .let_ 9 .lit (.seq (.arr 0 (.set 9 e)) (.seq (.use (.var 9)) .lit)), fun _ s => s!"var x9 = {lits}\n \{ {arr0} x9 = {s} }\n see(&x9)\n return Some({lits})"⟩,
  ⟨"next", fun _ e => .let_ 9 .lit (.seq (.loop [] (.seq (.use (.var 9)) (.seq (.arr 0 (.set 9 e)) (.if_ (.brk .lit) .lit)))) .lit),
    fun _ s => s!"var x9 = {lits}\n loop \{ see(&x9)\n \{ {arr0} x9 = {s} }\n if !c() \{ break } }\n return Some({lits})"⟩,
  ⟨"value", fun _ e => .let_ 9 (.arr 0 e) (.seq (.use (.var 9)) .lit), fun _ s => s!"let x9 = \{ {arr0} {s} }\n see(&x9)\n return Some({lits})"⟩]
def says (n : Nat) (hs : List Hand) (co : String × Expr × String) (en : Hand) : String :=
  let l := hs.zipIdx 2
  let e := en.e 0 (l.foldr (fun h e => h.1.e h.2 e) co.2.1)
  let t := en.t 0 (l.foldr (fun h t => h.1.t h.2 t) co.2.2)
  let fn : Fun := ⟨[0], 12, e⟩
  let e := (infer funs [] e (begin_ fn)).1
  let ok := check always funs { fn with body := e }
  let broke := if ok then "" else if (List.range 32).any (fun m => let orc := (List.range 5).map fun i => m / 2 ^ i % 2 == 1
    match run (funs ++ [{ fn with body := e }]) 60 (.arr 7 (.let_ 0 (.call 3 (.lit) (.view 7)) (.use (.var 0)))) (init orc) nobody with | .bad => true | _ => false) then "breaks" else "-"
  s!"### {n} {en.name}({"(".intercalate (hs.map (·.name))}({co.1}|{ok}|{broke}\nfn go_@(p: T, q: T) -> Option<T> from p \{ {t} }\nfn t_@(c9: bool) \{ for m in 0..16 \{ begin()\n mask = m\n if let Some(r) = go_@(val(0), val(0)) \{ see(&r) }\n if bad \{ print(\"BAD\{m} \") } }\n print(\"ok \") }\n"
def main (a : List String) : IO Unit := do
  let some k := (a[0]?).bind String.toNat? | return
  let one := hands.map fun h => [h]
  let two := hands.flatMap fun h => hands.map fun g => [h, g]
  let three := (hands.flatMap fun h => two.map (h :: ·))
  let mut n := 0
  for hs in [[]] ++ one ++ two do for co in cores do for en in ends do
    IO.print (says n hs co en); n := n + 1
  for hs in three do for co in cores do for en in ends do
    if k ≠ 0 && (n * 7919) % 100003 % k = 0 then IO.print (says n hs co en)
    n := n + 1
end Ku.MoveAsk
def main := Ku.MoveAsk.main
