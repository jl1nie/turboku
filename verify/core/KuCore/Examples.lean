import KuCore.Safe
/-! # Programs by hand

The theorem is not about nothing: these are taken and run to their end. And each rule is needed: a program without it breaks memory in
the machine, and the rules refuse it. All of it is computed by Lean itself. -/
namespace KuCore.Examples
open KuCore

abbrev u8 : Ty := .int false 8
abbrev u16 : Ty := .int false 16
abbrev view : Ty := .slice false u8

/-- One behind the other. -/
def all : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: l => .seq s (all l)

/-- How it ends. For nodes there is one place for each variant: so each `new` takes away what the one before it made. -/
def says (P : Prog) (n : Nat) : String :=
  match P.run (fun k => k) (fun t a k => 2 + t + a.way.length + k) ((P.nodes.zipIdx.map fun (N, n) => (List.range N.variants.length).map (n, ·)).flatten)
    (fun _ k => P.globs.length + ((P.nodes.take k.1).map (·.variants.length)).sum + k.2) n with
  | .ok .. => "done" | .stop => "stop" | .broken => "broken" | .fuel => "more"

/-- Taken, and runs to its end. -/
def good (P : Prog) : Bool := P.taken && says P 200 == "done"
/-- Refused, also without the strict rules, and it does break memory. -/
def bad (P : Prog) : Bool := !P.taken && !P.takenBy false && says P 200 == "broken"

/-- `fn sum(n: u8) -> u16 { if n == 0 { return 0 } return u16(n) + sum(n - 1) }` and a call: numbers, and a function that calls itself. -/
def sum : Prog := ⟨[], [
  ⟨[u8], u16, [], .decl u8 (.seq (.set (.var 1) (.lit u8 0)) (.decl .bool (.seq (.set (.var 2) (.op false 8 .eq 0 1)) (.seq
    (.ite 2 (.decl u16 (.seq (.set (.var 3) (.lit u16 0)) (.ret 3))) .skip)
    (.decl u8 (.seq (.set (.var 3) (.lit u8 1)) (.decl u8 (.seq (.set (.var 4) (.op false 8 .sub 0 3)) (.decl u16 (.seq (.set (.var 5) (.call 0 [4]))
      (.decl u16 (.seq (.set (.var 6) (.conv u16 0)) (.decl u16 (.seq (.set (.var 7) (.op false 16 .add 6 5)) (.ret 7)))))))))))))))⟩,
  ⟨[], .unit, [], .decl u8 (.seq (.set (.var 0) (.lit u8 5)) (.decl u16 (.set (.var 1) (.call 0 [0]))))⟩], 1, [], []⟩

/-- `struct H { n: u8, s: []u8 }  fn cut(h: &mut H) -> []u8 from h { h.s = h.s[i..i]  return h.s }`, with `h.s` an array of the caller, which
writes to the array through the result's source afterwards: structs, arrays, slices, references, `from`. -/
def cut : Prog := ⟨[⟨.arr 2 u8, true, .pair (.num 1) (.pair (.num 2) .unit)⟩], [
  ⟨[.ref true (.pair u8 view)], view, [0], .decl u16 (.seq (.set (.var 1) (.lit u16 1))
    (.seq (.set (.fld (.deref (.var 0)) true) (.cutS false (.fld (.deref (.var 0)) true) 1 1))
    (.decl view (.seq (.set (.var 2) (.get (.fld (.deref (.var 0)) true))) (.ret 2)))))⟩,
  ⟨[], .unit, [], .decl (.arr 4 u8) (.seq (.set (.var 0) (.start (.arr 4 u8))) (.decl u16 (.decl u16 (all [
    .set (.var 1) (.lit u16 0), .set (.var 2) (.lit u16 3),
    .decl (.pair u8 view) (.decl u8 (.decl view (all [
      .set (.var 4) (.lit u8 7), .set (.var 5) (.cutA false (.var 0) 4 1 2), .set (.var 3) (.mk 4 5),
      .decl (.ref true (.pair u8 view)) (.decl view (all [
        .set (.var 6) (.lend true (.var 3)), .set (.var 7) (.call 0 [6]), .decl u16 (.set (.var 8) (.len (.var 7))),
        .set (.idx (.glob 0) 2 1) (.get (.var 4))]))])))]))))⟩], 1, [], []⟩

/-- Rule 1: a reference stays longer than what it leads to. `var r: &u8  { var x = 1  r = &x }  let y = r.*` -/
def longer : Prog := ⟨[], [⟨[], .unit, [], .decl (.ref false u8) (.seq (.decl u8 (.seq (.set (.var 1) (.lit u8 1)) (.set (.var 0) (.lend false (.var 1)))))
  (.decl u8 (.set (.var 1) (.get (.deref (.var 0))))))⟩], 0, [], []⟩

/-- Rule 5: a function gives back what leads to its own variable. -/
def own : Prog := ⟨[], [⟨[], .ref false u8, [], .decl u8 (.seq (.set (.var 0) (.lit u8 1)) (.decl (.ref false u8) (.seq (.set (.var 1) (.lend false (.var 0))) (.ret 1))))⟩,
  ⟨[], .unit, [], .decl (.ref false u8) (.seq (.set (.var 0) (.call 0 [])) (.decl u8 (.set (.var 1) (.get (.deref (.var 0))))))⟩], 1, [], []⟩

/-- Rule 5: a parameter is kept in a global variable. `var g: []u8  fn keep(s: []u8) { g = s }` -/
def keep : Prog := ⟨[⟨view, true, .nil⟩], [
  ⟨[view], .unit, [], .set (.glob 0) (.get (.var 0))⟩,
  ⟨[], .unit, [], .seq
    (.decl (.arr 1 u8) (.seq (.set (.var 0) (.start (.arr 1 u8))) (.decl u16 (.seq (.set (.var 1) (.lit u16 0)) (.decl u16 (.seq (.set (.var 2) (.lit u16 1))
      (.decl view (.seq (.set (.var 3) (.cutA false (.var 0) 1 1 2)) (.decl .unit (.set (.var 4) (.call 0 [3])))))))))))
    (.decl u16 (.seq (.set (.var 0) (.lit u16 0)) (.decl u8 (.set (.var 1) (.get (.at (.glob 0) 0))))))⟩], 1, [], []⟩

/-- Rule 5: the result looks at another parameter than `from` says. `fn pick(a: &u8, b: &u8) -> &u8 from a { return b }` -/
def other : Prog := ⟨[], [⟨[.ref false u8, .ref false u8], .ref false u8, [0], .ret 1⟩,
  ⟨[], .unit, [], .decl u8 (.seq (.set (.var 0) (.lit u8 1)) (.decl (.ref false u8) (.seq
    (.decl u8 (.seq (.set (.var 2) (.lit u8 2)) (.decl (.ref false u8) (.decl (.ref false u8) (all [
      .set (.var 3) (.lend false (.var 0)), .set (.var 4) (.lend false (.var 2)), .set (.var 1) (.call 0 [3, 4])])))))
    (.decl u8 (.set (.var 2) (.get (.deref (.var 1))))))))⟩], 1, [], []⟩

/-- Rule 5: a parameter is kept where another one leads. `fn keep(h: &mut []u8, s: []u8) { h.* = s }` -/
def into : Prog := ⟨[], [⟨[.ref true (.ref false u8), .ref false u8], .unit, [], .set (.deref (.var 0)) (.get (.var 1))⟩,
  ⟨[], .unit, [], .decl u8 (.seq (.set (.var 0) (.lit u8 1)) (.decl (.ref false u8) (all [.set (.var 1) (.lend false (.var 0)),
    .decl u8 (.seq (.set (.var 2) (.lit u8 2)) (.decl (.ref true (.ref false u8)) (.decl (.ref false u8) (all [
      .set (.var 3) (.lend true (.var 1)), .set (.var 4) (.lend false (.var 2)), .decl .unit (.set (.var 5) (.call 0 [3, 4]))])))),
    .decl u8 (.set (.var 2) (.get (.deref (.var 1))))])))⟩], 1, [], []⟩

/-- A variable without a value is used: also by way of a function that it is lent to. -/
def unset : Prog := ⟨[], [⟨[.ref false u8], u8, [], .decl u8 (.seq (.set (.var 1) (.get (.deref (.var 0)))) (.ret 1))⟩,
  ⟨[], .unit, [], .decl u8 (.decl (.ref false u8) (.seq (.set (.var 1) (.lend false (.var 0))) (.decl u8 (.set (.var 2) (.call 0 [1])))))⟩], 1, [], []⟩

/-- What two parameters share. `fn f(p: &mut P, q: &W) -> &u8 from q { p.a.* = p.x  return q.* }` with `p.a` leading to what `q` leads to: taken by
itself, refused where it is called so. Without enums this is the one place where two ways to one thing matter to memory. -/
def shared : Prog := ⟨[], [⟨[.ref true (.pair (.ref true (.ref false u8)) (.ref false u8)), .ref false (.ref false u8)], .ref false u8, [1],
    .seq (.set (.deref (.fld (.deref (.var 0)) false)) (.get (.fld (.deref (.var 0)) true))) (.decl (.ref false u8) (.seq (.set (.var 2) (.get (.deref (.var 1)))) (.ret 2)))⟩,
  ⟨[], .unit, [], .decl u8 (.seq (.set (.var 0) (.lit u8 1)) (.decl (.ref false u8) (.decl (.ref false u8) (all [
    .set (.var 1) (.lend false (.var 0)),
    .decl u8 (.seq (.set (.var 3) (.lit u8 2)) (.decl (.ref false u8) (.decl (.ref true (.ref false u8)) (.decl (.pair (.ref true (.ref false u8)) (.ref false u8))
      (.decl (.ref true (.pair (.ref true (.ref false u8)) (.ref false u8))) (.decl (.ref false (.ref false u8)) (all [
        .set (.var 4) (.lend false (.var 3)), .set (.var 5) (.lend true (.var 1)), .set (.var 6) (.mk 5 4), .set (.var 7) (.lend true (.var 6)),
        .set (.var 8) (.lend false (.var 1)), .set (.var 2) (.call 0 [7, 8])]))))))),
    .decl u8 (.set (.var 3) (.get (.deref (.var 2))))]))))⟩], 1, [], []⟩

/-- Rules 1 and 7: the value changes while it is looked at, and an `&mut` is used twice. Refused, and no memory breaks: there is no enum. -/
def twice : Prog := ⟨[], [⟨[], .unit, [], .decl u8 (.seq (.set (.var 0) (.lit u8 1)) (.decl (.ref true u8) (.decl (.ref true u8) (.decl u8 (all [
  .set (.var 1) (.lend true (.var 0)), .set (.var 2) (.get (.var 1)), .set (.var 0) (.lit u8 2), .set (.var 3) (.get (.deref (.var 1))), .set (.deref (.var 2)) (.lit u8 3)])))))⟩], 0, [], []⟩

/-! Enums. `enum E { S([]u8), N(u16, u16) }` -/

abbrev E : Ty := .alt view (.alt (.pair u16 u16) .unit)
/-- `x = N(1, 2)`, with the variables from `d` on free -/
def turn (d : Nat) (p : Place) : Stmt := .decl u16 (.decl u16 (.decl (.pair u16 u16) (all [
  .set (.var d) (.lit u16 1), .set (.var (d + 1)) (.lit u16 2), .set (.var (d + 2)) (.mk d (d + 1)), .decl E (.seq (.set (.var (d + 3)) (.inj E 1 (d + 2))) (.set p (.get (.var (d + 3)))))])))
def text (d : Nat) (p : Place) : Stmt := .decl view (.seq (.set (.var d) (.start view)) (.decl E (.seq (.set (.var (d + 1)) (.inj E 0 d)) (.set p (.get (.var (d + 1)))))))

/-- Rule 1: the enum changes while a name leads into it. `var e = S("")  if let S(ref s) = e { e = N(1, 2)  s.len }`. This is what the strict rules
are for: without them it is taken, and breaks. -/
def turned : Prog := ⟨[], [⟨[], .unit, [], .decl E (.seq (text 1 (.var 0)) (.case (.var 0) 0 (some false)
  (.seq (turn 2 (.var 0)) (.decl u16 (.set (.var 2) (.len (.deref (.var 1)))))) .skip))⟩], 0, [], []⟩

/-- Rule 1, by a call: `turn(&mut e, s)` -/
def both : Prog := ⟨[], [⟨[.ref true E, .ref false view], u16, [], .seq (turn 2 (.deref (.var 0))) (.decl u16 (.seq (.set (.var 2) (.len (.deref (.var 1)))) (.ret 2)))⟩,
  ⟨[], .unit, [], .decl E (.seq (text 1 (.var 0)) (.case (.var 0) 0 (some false)
    (.decl (.ref true E) (.seq (.set (.var 2) (.lend true (.var 0))) (.decl u16 (.set (.var 3) (.call 0 [2, 1]))))) .skip))⟩], 1, [], []⟩

/-- Rule 3: a name that leads into an enum which others can change. `var g: E  if let S(ref s) = g { turn()  s.len }` -/
def borrowed : Prog := ⟨[⟨E, true, .tag view (.alt (.pair u16 u16) .unit) false .nil⟩], [⟨[], .unit, [], turn 0 (.glob 0)⟩,
  ⟨[], .unit, [], .case (.glob 0) 0 (some false) (.seq (.decl .unit (.set (.var 1) (.call 0 []))) (.decl u16 (.set (.var 1) (.len (.deref (.var 0)))))) .skip⟩], 1, [], []⟩

/-- Rule 3: a `bool` is not an integer, as not every byte is one. `enum B { T(bool), U(u8) }  var g: B  if let T(ref b) = g { g = U(7)  b.* }` -/
def truth : Prog := ⟨[⟨.alt .bool (.alt u8 .unit), true, .tag .bool (.alt u8 .unit) false (.num 1)⟩], [
  ⟨[], .unit, [], .case (.glob 0) 0 (some false) (.decl u8 (all [.set (.var 1) (.lit u8 7), .decl (.alt .bool (.alt u8 .unit)) (.seq (.set (.var 2) (.inj (.alt .bool (.alt u8 .unit)) 1 1))
    (.set (.glob 0) (.get (.var 2)))), .decl .bool (.set (.var 2) (.get (.deref (.var 0))))])) .skip⟩], 0, [], []⟩

/-- Rule 3: an enum of integers can be named into wherever it is, and may change: then there are other numbers.
`enum W { A(u8, u8), L(u32) }  var g: W  var t: [2]u8  if let A(ref mut a, _) = g { a.* = 0  g = L(9)  a.* = 1  t[a.*] }` stops or not, and breaks nothing. -/
def words : Prog := ⟨[⟨.alt (.pair u8 u8) (.alt (.int false 32) .unit), true, .tag (.pair u8 u8) (.alt (.int false 32) .unit) false (.pair (.num 1) (.num 2))⟩], [
  ⟨[], .unit, [], .case (.glob 0) 0 (some true) (.decl u8 (.decl (.int false 32) (all [
    .set (.var 1) (.lit u8 1), .set (.fld (.deref (.var 0)) false) (.get (.var 1)), .set (.var 2) (.lit (.int false 32) 9),
    .decl (.alt (.pair u8 u8) (.alt (.int false 32) .unit)) (.seq (.set (.var 3) (.inj (.alt (.pair u8 u8) (.alt (.int false 32) .unit)) 1 2)) (.set (.glob 0) (.get (.var 3)))),
    .set (.fld (.deref (.var 0)) false) (.get (.var 1)), .set (.var 1) (.get (.fld (.deref (.var 0)) true)),
    .case (.glob 0) 1 none (.set (.var 2) (.get (.var 3))) .stop]))) .skip⟩], 0, [], []⟩

/-- Own enums: a name into one over a call, a loop and a change by that name; a value taken out; the variant without a value.
`var e = N(1, 2)  if let N(ref mut a, _) = e { loop { a.* = one(a)  break } }  if let S(s) = e { stop }  e = S("")  if let S(s) = e { s.len } else { stop }` -/
def names : Prog := ⟨[], [⟨[.ref false u16], u16, [], .decl u16 (.seq (.set (.var 1) (.get (.deref (.var 0)))) (.ret 1))⟩,
  ⟨[], .unit, [], .decl E (all [turn 1 (.var 0),
    .case (.var 0) 1 (some true) (.loop (.decl (.ref false u16) (.decl u16 (all [.set (.var 2) (.lend false (.fld (.deref (.var 1)) false)), .set (.var 3) (.call 0 [2]),
      .set (.fld (.deref (.var 1)) true) (.get (.var 3)), .brk])))) .stop,
    .case (.var 0) 0 none .stop .skip, text 1 (.var 0), .case (.var 0) 0 none (.decl u16 (.set (.var 2) (.len (.var 1)))) .stop])⟩], 1, [], []⟩

/-! Lists. `var g: [..2]bool` -/

abbrev L : Ty := .list 2 .bool
/-- `push(true)`, with the variables from `d` on free -/
def more (d : Nat) (p : Place) : Stmt := .decl .bool (.seq (.set (.var d) (.lit .bool 1)) (.decl .bool (.set (.var (d + 1)) (.push p d))))

/-- Whatever a list holds, it can be anywhere, also in a global variable: `g.push(true)  g[0]  g[0] = true  g.pop()  g.push(true)  g.clear()  g.len` -/
def shelf : Prog := ⟨[⟨L, true, .gap 2 .bool true⟩], [⟨[], .unit, [], .decl u16 (all [more 1 (.glob 0), .set (.var 0) (.lit u16 0),
  .decl .bool (all [.set (.var 1) (.get (.ent (.glob 0) 0)), .set (.ent (.glob 0) 0) (.get (.var 1)), .set (.var 1) (.last (.glob 0)), more 2 (.glob 0),
    .set (.glob 0) (.start L), .set (.var 0) (.count (.glob 0))])])⟩], 0, [], []⟩

/-- Rule 3: a slice of such a list, which others can change. `g.push(true)  let s = g[..1]  clear()  s[0]` -/
def sliced : Prog := ⟨[⟨L, true, .gap 2 .bool true⟩], [⟨[], .unit, [], .set (.glob 0) (.start L)⟩,
  ⟨[], .unit, [], .seq (more 0 (.glob 0)) (.decl u16 (.decl u16 (.decl (.slice false .bool) (all [.set (.var 0) (.lit u16 0), .set (.var 1) (.lit u16 1),
    .set (.var 2) (.cutL false (.glob 0) 0 1), .decl .unit (.set (.var 3) (.call 0 [])), .decl .bool (.set (.var 3) (.get (.at (.var 2) 0)))]))))⟩], 1, [], []⟩

/-- Rule 1: the same with an own list. `l.push(true)  let e = &l[0]  l.pop()  e.*` -/
def popped : Prog := ⟨[], [⟨[], .unit, [], .decl L (.seq (.set (.var 0) (.start L)) (.seq (more 1 (.var 0)) (.decl u16 (.decl (.ref false .bool) (all [.set (.var 1) (.lit u16 0),
  .set (.var 2) (.lend false (.ent (.var 0) 1)), .decl .bool (.set (.var 3) (.last (.var 0))), .decl .bool (.set (.var 3) (.get (.deref (.var 2))))])))))⟩], 0, [], []⟩

/-! Nodes. `enum Ex { line: u16  Num(u16)  Neg(Shared<Ex>)  Text([]u8) } new take` -/

abbrev Ex : Node := ⟨u16, [u16, .node 0, view]⟩

/-- Names for what is in a node stay good, also when its place is used again: `let a = new Num(3, 3)  let b = new Neg(3, a)  b.line = 3
if let Neg(ref mut c) = b { a = new Num(3, 3)  b = new Neg(3, a)  c.* = a  if let Num(n) = c.* { x = n } else { stop } } else { stop }  a == b` -/
def grove : Prog := ⟨[], [⟨[], .unit, [], .decl u16 (.decl (.node 0) (.decl (.node 0) (.decl (.pair u16 u16) (.decl (.pair u16 (.node 0)) (all [
  .set (.var 0) (.lit u16 3), .set (.var 3) (.mk 0 0), .set (.var 1) (.new 0 0 3), .set (.var 4) (.mk 0 1), .set (.var 2) (.new 0 1 4), .set (.com (.var 2)) (.get (.var 0)),
  .look (.var 2) 1 (some true) (all [.set (.var 1) (.new 0 0 3), .set (.var 2) (.new 0 1 4), .set (.deref (.var 5)) (.get (.var 1)),
    .look (.deref (.var 5)) 0 none (.set (.var 0) (.get (.var 6))) .stop]) .stop,
  .decl .bool (.set (.var 5) (.same 1 2))])))))⟩], 0, [Ex], []⟩

/-- Why a place is for one variant, not only for one type: `if let Neg(ref c) = b { a = new Num(3, 3)  match c.* { Num(n) => x = n, _ => { } } }`.
In a copy of the machine where `new` could put a `Num` where the `Neg` was, this broke: `c` would lead to a number then. -/
def torn : Prog := ⟨[], [⟨[], .unit, [], .decl u16 (.decl (.node 0) (.decl (.node 0) (.decl (.pair u16 u16) (.decl (.pair u16 (.node 0)) (all [
  .set (.var 0) (.lit u16 3), .set (.var 3) (.mk 0 0), .set (.var 1) (.new 0 0 3), .set (.var 4) (.mk 0 1), .set (.var 2) (.new 0 1 4),
  .look (.var 2) 1 (some false) (all [.set (.var 1) (.new 0 0 3), .look (.deref (.var 5)) 0 none (.set (.var 0) (.get (.var 6))) .skip]) .stop])))))⟩], 0, [Ex], []⟩

/-- Rule 8: a node stays, so a slice of an own variable cannot be in it. `fn f() -> Shared<Ex> { var a: [2]u8  return new Text(0, &a) }  if let Text(s) = f() { s[0] }` -/
def kept : Prog := ⟨[], [⟨[], .node 0, [], .decl (.arr 2 u8) (.decl u16 (.decl u16 (.decl view (.decl (.pair u16 view) (.decl (.node 0) (all [
    .set (.var 0) (.start (.arr 2 u8)), .set (.var 1) (.lit u16 0), .set (.var 2) (.lit u16 2), .set (.var 3) (.cutA false (.var 0) 2 1 2), .set (.var 4) (.mk 1 3),
    .set (.var 5) (.new 0 2 4), .ret 5]))))))⟩,
  ⟨[], .unit, [], .decl (.node 0) (.seq (.set (.var 0) (.call 0 [])) (.look (.var 0) 2 none (.decl u16 (.seq (.set (.var 2) (.lit u16 0)) (.decl u8 (.set (.var 3) (.get (.at (.var 1) 2)))))) .stop))⟩], 1, [Ex], []⟩

/-- Rules 3 and 4: an enum in a node can be changed by everybody, as one in a global variable. `struct S { e: E } new take  let s = new S(S(""))
if let S(ref t) = s.e { s.e = N(1, 2)  t.len }` -/
def inside : Prog := ⟨[], [⟨[], .unit, [], .decl E (.decl .unit (.decl (.pair E .unit) (.decl (.node 0) (all [text 4 (.var 0), .set (.var 1) .unit, .set (.var 2) (.mk 0 1),
  .set (.var 3) (.new 0 0 2), .case (.com (.var 3)) 0 (some false) (.seq (turn 5 (.com (.var 3))) (.decl u16 (.set (.var 5) (.len (.deref (.var 4)))))) .skip]))))⟩], 0, [⟨E, [.unit]⟩], []⟩

/-! Values with an owner. `own struct File { id: u8, pos: u16 } drop close` -/

abbrev File : Ty := .own 0 (.pair u8 u16)
/-- `Option<File>` -/
abbrev Opt : Ty := .alt .unit (.alt File .unit)
/-- `fn close(f: File) { let File(id, _) = f }` -/
def close : Fn := ⟨[File], .unit, [], .decl (.pair u8 u16) (.set (.var 1) (.apart 0 0))⟩
/-- `fn open(n: u8) -> File { return File(n, 0) }` -/
def «open» : Fn := ⟨[u8], File, [], .decl u16 (.decl (.pair u8 u16) (.decl File (all [.set (.var 1) (.lit u16 0), .set (.var 2) (.mk 0 1), .set (.var 3) (.own 0 2), .ret 3])))⟩
/-- `fn size(f: &File) -> u16 { return f.pos }` -/
def size : Fn := ⟨[.ref false File], u16, [], .decl u16 (.seq (.set (.var 1) (.get (.fld (.fld (.deref (.var 0)) true) true))) (.ret 1))⟩
/-- `var f = open(1)` and the rest: `f` is 1, and the variables from 2 on are free -/
def having (l : List Stmt) : Stmt := .decl u8 (.decl File (all (.set (.var 0) (.lit u8 1) :: .set (.var 1) (.call 1 [0]) :: l)))
/-- `close(x)` -/
def shut (d x : Nat) : Stmt := .decl .unit (.set (.var d) (.call 0 [x]))
/-- cleans up an `Option<File>` -/
def clean (d x : Nat) : Stmt := .case (.var x) 0 none .skip (.case (.var x) 1 none (shut (d + 1) d) .stop)

/-- Made, lent, put into a global variable and taken out of it again: `var f = open(1)  size(&f)  let o = replace(&mut g, Some(f))  let p = replace(&mut g, None)` -/
def files : Prog := ⟨[⟨Opt, true, .tag .unit (.alt File .unit) false .unit⟩], [close, «open», size, ⟨[], .unit, [], having [
  .decl (.ref false File) (.seq (.set (.var 2) (.lend false (.var 1))) (.decl u16 (.set (.var 3) (.call 2 [2])))),
  .decl Opt (.decl Opt (all [.set (.var 2) (.inj Opt 1 1), .set (.var 3) (.swap (.glob 0) 2), clean 4 3])),
  .decl .unit (.decl Opt (.decl Opt (all [.set (.var 2) .unit, .set (.var 3) (.inj Opt 0 2), .set (.var 4) (.swap (.glob 0) 3), clean 5 4])))]⟩], 3, [], []⟩

/-- Two at once, taken apart, one of them given another value: `var f = open(1)  let g = open(1)  let p = (f, g)  let (a, b) = p  close(b)  f = a  close(f)` -/
def apart : Prog := ⟨[], [close, «open», size, ⟨[], .unit, [], having [.decl File (.decl (.pair File File) (all [.set (.var 2) (.call 1 [0]), .set (.var 3) (.mk 1 2),
  .split 3 (all [shut 6 5, .set (.var 1) (.get (.var 4)), shut 6 1])]))]⟩], 3, [], []⟩

/-- Rule 2: `close(f)  close(f)` -/
def again : Prog := ⟨[], [close, «open», size, ⟨[], .unit, [], having [shut 2 1, shut 2 1]⟩], 3, [], []⟩
/-- Nobody cleans it up: the compiler writes that, so that it never looks like this. -/
def forgot : Prog := ⟨[], [close, «open», size, ⟨[], .unit, [], having []⟩], 3, [], []⟩
/-- On one way only: `if x { close(f) }` -/
def half : Prog := ⟨[], [close, «open», size, ⟨[], .unit, [], having [.decl .bool (.seq (.set (.var 2) (.lit .bool 0)) (.ite 2 (shut 3 1) .skip))]⟩], 3, [], []⟩
/-- Rules 1 and 2: `let r = &f  close(f)  size(r)` -/
def after : Prog := ⟨[], [close, «open», size, ⟨[], .unit, [], having [.decl (.ref false File) (all [.set (.var 2) (.lend false (.var 1)), shut 3 1, .decl u16 (.set (.var 3) (.call 2 [2]))])]⟩], 3, [], []⟩
/-- Overwritten, and what was there is lost: `f = open(1)` without the cleaning that the compiler writes in front -/
def over : Prog := ⟨[], [close, «open», size, ⟨[], .unit, [], having [.set (.var 1) (.call 1 [0]), shut 2 1]⟩], 3, [], []⟩
/-- Rule 3: what has an owner is not integers. `enum K { A(File), B(u8) }  var g: K  if let A(ref f) = g { let o = replace(&mut g, B(1))  size(f) }` -/
def opened : Prog := ⟨[⟨.alt u8 (.alt File .unit), true, .tag u8 (.alt File .unit) false (.num 1)⟩], [close, «open», size, ⟨[], .unit, [], having [
  let K : Ty := .alt u8 (.alt File .unit)
  let drop (d x : Nat) : Stmt := .case (.var x) 0 none .skip (.case (.var x) 1 none (shut (d + 1) d) .stop)
  .seq (.decl K (.decl K (all [.set (.var 2) (.inj K 1 1), .set (.var 3) (.swap (.glob 0) 2), drop 4 3])))
    (.case (.glob 0) 1 (some false) (.decl K (.decl K (all [.set (.var 3) (.inj K 0 0), .set (.var 4) (.swap (.glob 0) 3), drop 5 4, .decl u16 (.set (.var 5) (.call 2 [2]))]))) .skip)]⟩], 3, [], []⟩

/-! Closures. Signature 0 is `fn(u8)`, signature 1 is `fn()`. -/

def calls : List Sig := [⟨[u8], .unit, []⟩, ⟨[], .unit, []⟩]
/-- A closure that has the variables of outside that `e` lends, one each, is function `f`: it is variable `d + 3` in `l`, or behind that. -/
def lent (d n f : Nat) (t : Ty) (e : Exp) (l : List Stmt) : Stmt := .decl t (.decl .unit (.decl (.pair t .unit) (.decl (.fn true n) (all ([
  .set (.var d) e, .set (.var (d + 1)) .unit, .set (.var (d + 2)) (.mk d (d + 1)), .set (.var (d + 3)) (.fn true n f (.pair t .unit) (d + 2))] ++ l)))))
/-- `fn each(f: &fn(u8)) { f(1)  f(1) }` -/
def each : Fn := ⟨[.fn true 0], .unit, [], .decl u8 (all [.set (.var 1) (.lit u8 1), .decl .unit (.set (.var 2) (.via 0 [1])), .decl .unit (.set (.var 2) (.via 0 [1]))])⟩
/-- `fn run(f: &fn()) { f()  f() }` -/
def run : Fn := ⟨[.fn true 1], .unit, [], .seq (.decl .unit (.set (.var 1) (.via 0 []))) (.decl .unit (.set (.var 1) (.via 0 [])))⟩

/-- A variable of outside is changed, and the closure is lent on: `fn on(f: &fn(u8)) { each(&f)  each(&f) }  var n = 0  each(|c| { n += u16(c) })  on(...)` -/
def counted : Prog := ⟨[], [each, ⟨[.fn true 0], .unit, [], .seq (.decl .unit (.set (.var 1) (.call 0 [0]))) (.decl .unit (.set (.var 1) (.call 0 [0])))⟩,
  ⟨[.ref true u16, u8], .unit, [], .decl u16 (.decl u16 (.decl u16 (all [.set (.var 2) (.conv u16 1), .set (.var 3) (.get (.deref (.var 0))), .set (.var 4) (.op false 16 .add 3 2),
    .set (.deref (.var 0)) (.get (.var 4))])))⟩,
  ⟨[], .unit, [], .decl u16 (.seq (.set (.var 0) (.lit u16 0)) (lent 1 0 2 (.ref true u16) (.lend true (.var 0)) [.decl .unit (.set (.var 5) (.call 0 [4])), .decl .unit (.set (.var 5) (.call 1 [4]))]))⟩],
  3, [], calls⟩

/-- Each variable of outside is lent by itself: what one of them has can be put back there, also if the closure has another one that looks elsewhere.
`fn g(s: &mut []u8, t: &[]u8) { run(|| { s.* = s.*[i..i]  t.*.len }) }` -/
def shorter : Prog := ⟨[], [run, ⟨[.ref true view, .ref false view], .unit, [], .decl u16 (all [.set (.var 2) (.lit u16 0), .set (.deref (.var 0)) (.cutS false (.deref (.var 0)) 2 2),
    .set (.var 2) (.len (.deref (.var 1)))])⟩,
  ⟨[.ref true view, .ref false view], .unit, [], let t : Ty := .pair (.ref true view) (.pair (.ref false view) .unit)
    .decl (.ref true view) (.decl (.ref false view) (.decl .unit (.decl (.pair (.ref false view) .unit) (.decl t (.decl (.fn true 1) (all [
      .set (.var 2) (.lend true (.deref (.var 0))), .set (.var 3) (.lend false (.deref (.var 1))), .set (.var 4) .unit, .set (.var 5) (.mk 3 4), .set (.var 6) (.mk 2 5), .set (.var 7) (.fn true 1 1 t 6),
      .decl .unit (.set (.var 8) (.call 0 [7]))]))))))⟩,
  ⟨[], .unit, [], .decl view (.decl view (.decl (.ref true view) (.decl (.ref false view) (all [.set (.var 0) (.start view), .set (.var 1) (.start view), .set (.var 2) (.lend true (.var 0)),
    .set (.var 3) (.lend false (.var 1)), .decl .unit (.set (.var 4) (.call 2 [2, 3]))]))))⟩], 3, [], calls⟩

/-- Rules 1 and 6: what a closure uses is lent, as long as that is there. `fn use(s: &[]u8, f: &fn()) { f()  s.len }  if let S(ref s) = e { use(s, || { e = N(1, 2) }) }` -/
def unseen : Prog := ⟨[], [⟨[.ref false view, .fn true 1], u16, [], .seq (.decl .unit (.set (.var 2) (.via 1 []))) (.decl u16 (.seq (.set (.var 2) (.len (.deref (.var 0)))) (.ret 2)))⟩,
  ⟨[.ref true E], .unit, [], turn 1 (.deref (.var 0))⟩,
  ⟨[], .unit, [], .decl E (.seq (text 1 (.var 0)) (.case (.var 0) 0 (some false) (lent 2 1 1 (.ref true E) (.lend true (.var 0)) [.decl u16 (.set (.var 6) (.call 0 [1, 5]))]) .skip))⟩], 2, [], calls⟩

/-- Rules 5 and 6: a closure puts what one variable has where another one leads. `var s: []u8  { var a: [2]u8  run(|| { s = a[..1] }) }  s[0]` -/
def smuggled : Prog := ⟨[], [run, ⟨[.ref true view, .ref false (.arr 2 u8)], .unit, [], .decl u16 (.decl u16 (all [.set (.var 2) (.lit u16 0), .set (.var 3) (.lit u16 1),
    .set (.deref (.var 0)) (.cutA false (.deref (.var 1)) 2 2 3)]))⟩,
  ⟨[], .unit, [], let A : Ty := .ref false (.arr 2 u8); let t : Ty := .pair (.ref true view) (.pair A .unit)
    .decl view (all [.set (.var 0) (.start view),
      .decl (.arr 2 u8) (.decl (.ref true view) (.decl A (.decl .unit (.decl (.pair A .unit) (.decl t (.decl (.fn true 1) (all [.set (.var 1) (.start (.arr 2 u8)),
        .set (.var 2) (.lend true (.var 0)), .set (.var 3) (.lend false (.var 1)), .set (.var 4) .unit, .set (.var 5) (.mk 3 4), .set (.var 6) (.mk 2 5), .set (.var 7) (.fn true 1 1 t 6),
        .decl .unit (.set (.var 8) (.call 0 [7]))]))))))),
      .decl u16 (.seq (.set (.var 1) (.lit u16 0)) (.decl u8 (.set (.var 2) (.get (.at (.var 0) 1)))))])⟩], 2, [], calls⟩

/-- Rule 6: it may be called more than once, so it cannot give away what it was lent. `run(|| { close(f) })` -/
def spent : Prog := ⟨[], [close, «open», run, ⟨[.ref true File], .unit, [], .decl File (.seq (.set (.var 1) (.get (.deref (.var 0)))) (shut 2 1))⟩,
  ⟨[], .unit, [], having [lent 2 1 3 (.ref true File) (.lend true (.var 1)) [.decl .unit (.set (.var 6) (.call 2 [5]))], shut 2 1]⟩], 4, [], calls⟩

/-- What is no `&fn` has no references in it, as it can be kept anywhere. `var g: fn()  { var x = 1  g = || { x } }  g()` -/
def escaped : Prog := ⟨[], [⟨[.ref false u8], .unit, [], .decl u8 (.set (.var 1) (.get (.deref (.var 0))))⟩, ⟨[], .unit, [], .decl (.fn false 1) (.seq
  (.decl u8 (.decl (.ref false u8) (.decl .unit (.decl (.pair (.ref false u8) .unit) (all [.set (.var 1) (.lit u8 1), .set (.var 2) (.lend false (.var 1)), .set (.var 3) .unit, .set (.var 4) (.mk 2 3),
    .set (.var 0) (.fn false 1 0 (.pair (.ref false u8) .unit) 4)])))))
  (.decl .unit (.set (.var 1) (.via 0 []))))⟩], 1, [], calls⟩

/-- What is written goes only where it can be written. `own struct W { f: []u8 } drop c  fn g(a: &mut &W) { }  fn at(p: &W) { var r = &p.*  let y = &r.f  g(&mut r)  y.len }
var b = W(..)  at(&b)  var r = &b  let y = &r.f  g(&mut r)  y.len  c(b)`: `g` can change `r`, but not what is in `b` behind an `&`. -/
abbrev W : Ty := .own 3 view
def seen : Prog := let look (r : Nat) : Stmt := .decl (.ref false view) (.decl (.ref true (.ref false W)) (.decl .unit (.decl u16 (all [
    .set (.var (r + 1)) (.lend false (.fld (.deref (.var r)) true)), .set (.var (r + 2)) (.lend true (.var r)), .set (.var (r + 3)) (.call 0 [r + 2]), .set (.var (r + 4)) (.len (.deref (.var (r + 1))))]))))
  ⟨[], [⟨[.ref true (.ref false W)], .unit, [], .skip⟩, ⟨[W], .unit, [], .decl view (.set (.var 1) (.apart 3 0))⟩,
  ⟨[.ref false W], .unit, [], .decl (.ref false W) (.seq (.set (.var 1) (.lend false (.deref (.var 0)))) (look 1))⟩,
  ⟨[], .unit, [], .decl W (all [.decl view (.seq (.set (.var 1) (.start view)) (.set (.var 0) (.own 3 1))),
    .decl (.ref false W) (all [.set (.var 1) (.lend false (.var 0)), .decl .unit (.set (.var 2) (.call 2 [1])), look 1]), .decl .unit (.set (.var 1) (.call 1 [0]))])⟩], 3, [], []⟩

/-- A closure reads two variables, and one of them looks at the other. `var x: []u8  let y = &x  run(|| { x.len  y.len })` -/
def beside : Prog := ⟨[], [run, ⟨[.ref false view, .ref false (.ref false view)], .unit, [], .decl u16 (.seq (.set (.var 2) (.len (.deref (.var 0)))) (.set (.var 2) (.len (.deref (.deref (.var 1))))))⟩,
  ⟨[], .unit, [], let A : Ty := .ref false (.ref false view); let t : Ty := .pair (.ref false view) (.pair A .unit)
    .decl view (.decl (.ref false view) (.decl (.ref false view) (.decl A (.decl .unit (.decl (.pair A .unit) (.decl t (.decl (.fn true 1) (all [.set (.var 0) (.start view),
      .set (.var 1) (.lend false (.var 0)), .set (.var 2) (.lend false (.var 0)), .set (.var 3) (.lend false (.var 1)), .set (.var 4) .unit, .set (.var 5) (.mk 3 4), .set (.var 6) (.mk 2 5),
      .set (.var 7) (.fn true 1 1 t 6), .decl .unit (.set (.var 8) (.call 0 [7])), .decl u16 (.set (.var 8) (.len (.deref (.var 1))))]))))))))⟩], 2, [], calls⟩

/-- With `&mut &mut` it is not so: what is called can have a value look at itself. `own struct V { v: []u8, a: [2]u8 } drop c  fn g(x: &mut &mut V) { x.*.v = x.*.a[..] }
var b = V(..)  var r = &mut b  g(&mut r)  c(b)`, where `c` reads `v[0]` of what it was given. -/
def itself : Prog := let V : Ty := .own 3 (.pair view (.arr 2 u8)); let at_ (b : Bool) : Place := .fld (.fld (.deref (.deref (.var 0))) true) b
  ⟨[], [⟨[.ref true (.ref true V)], .unit, [], .decl u16 (.decl u16 (all [.set (.var 1) (.lit u16 0), .set (.var 2) (.lit u16 1), .set (at_ false) (.cutA false (at_ true) 2 1 2)]))⟩,
  ⟨[V], .unit, [], .decl (.pair view (.arr 2 u8)) (.decl u16 (.decl u8 (all [.set (.var 1) (.apart 3 0), .set (.var 2) (.lit u16 0), .set (.var 3) (.get (.at (.fld (.var 1) false) 2))])))⟩,
  ⟨[], .unit, [], .decl V (all [.decl view (.decl (.arr 2 u8) (.decl (.pair view (.arr 2 u8)) (all [.set (.var 1) (.start view), .set (.var 2) (.start (.arr 2 u8)), .set (.var 3) (.mk 1 2), .set (.var 0) (.own 3 3)]))),
    .decl (.ref true V) (.decl (.ref true (.ref true V)) (.decl .unit (all [.set (.var 1) (.lend true (.var 0)), .set (.var 2) (.lend true (.var 1)), .set (.var 3) (.call 0 [2])]))),
    .decl .unit (.set (.var 1) (.call 1 [0]))])⟩], 2, [], []⟩

/-- An index outside stops the program. -/
def outside : Prog := ⟨[⟨.arr 2 u8, true, .pair (.num 1) (.pair (.num 2) .unit)⟩], [⟨[], .unit, [], .decl u8 (.seq (.set (.var 0) (.lit u8 2)) (.decl u8 (.set (.var 1) (.get (.idx (.glob 0) 2 0)))))⟩], 0, [], []⟩

theorem goods : (good sum && good cut && good words && good names && good shelf && good grove && good torn && good files && good apart && good counted && good shorter && good seen && good beside) = true := by decide +kernel
theorem bads : (bad longer && bad own && bad keep && bad other && bad into && bad unset && bad shared && bad borrowed && bad truth && bad sliced && bad kept && bad inside && bad again && bad forgot && bad half && bad after && bad over && bad opened && bad smuggled && bad spent && bad escaped && bad itself) = true := by decide +kernel
theorem only_strict : (!twice.taken && twice.takenBy false && says twice 200 == "done") = true := by decide +kernel
/-- What the strict rules are for: refused only by them, and it breaks. -/
theorem needed : (!turned.taken && turned.takenBy false && says turned 200 == "broken" && !both.taken && both.takenBy false && says both 200 == "broken"
  && !popped.taken && popped.takenBy false && says popped 200 == "broken"
  && !unseen.taken && unseen.takenBy false && says unseen 200 == "broken") = true := by decide +kernel
/-- Each of these really breaks: the machine copies no value with an owner, and loses none. -/
theorem owners : ([again, forgot, half, after, over, opened].all fun P => !P.taken && says P 200 == "broken") = true := by decide +kernel
theorem stops : (outside.taken && says outside 200 == "stop") = true := by decide +kernel

/-- So the theorem says something of them. -/
theorem sum_safe : sum.Safe := taken_safe sum (by decide +kernel)
theorem words_safe : words.Safe := taken_safe words (by decide +kernel)
theorem names_safe : names.Safe := taken_safe names (by decide +kernel)
theorem shelf_safe : shelf.Safe := taken_safe shelf (by decide +kernel)
theorem grove_safe : grove.Safe := taken_safe grove (by decide +kernel)
theorem files_safe : files.Safe := taken_safe files (by decide +kernel)
theorem apart_safe : apart.Safe := taken_safe apart (by decide +kernel)
theorem cut_safe : cut.Safe := taken_safe cut (by decide +kernel)
theorem counted_safe : counted.Safe := taken_safe counted (by decide +kernel)
theorem shorter_safe : shorter.Safe := taken_safe shorter (by decide +kernel)
theorem seen_safe : seen.Safe := taken_safe seen (by decide +kernel)
theorem beside_safe : beside.Safe := taken_safe beside (by decide +kernel)
end KuCore.Examples
