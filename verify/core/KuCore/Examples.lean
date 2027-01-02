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

def says (P : Prog) (n : Nat) : String :=
  match P.run (fun k => k) n with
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
  ⟨[], .unit, [], .decl u8 (.seq (.set (.var 0) (.lit u8 5)) (.decl u16 (.set (.var 1) (.call 0 [0]))))⟩], 1⟩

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
        .set (.idx (.glob 0) 2 1) (.get (.var 4))]))])))]))))⟩], 1⟩

/-- Rule 1: a reference stays longer than what it leads to. `var r: &u8  { var x = 1  r = &x }  let y = r.*` -/
def longer : Prog := ⟨[], [⟨[], .unit, [], .decl (.ref false u8) (.seq (.decl u8 (.seq (.set (.var 1) (.lit u8 1)) (.set (.var 0) (.lend false (.var 1)))))
  (.decl u8 (.set (.var 1) (.get (.deref (.var 0))))))⟩], 0⟩

/-- Rule 5: a function gives back what leads to its own variable. -/
def own : Prog := ⟨[], [⟨[], .ref false u8, [], .decl u8 (.seq (.set (.var 0) (.lit u8 1)) (.decl (.ref false u8) (.seq (.set (.var 1) (.lend false (.var 0))) (.ret 1))))⟩,
  ⟨[], .unit, [], .decl (.ref false u8) (.seq (.set (.var 0) (.call 0 [])) (.decl u8 (.set (.var 1) (.get (.deref (.var 0))))))⟩], 1⟩

/-- Rule 5: a parameter is kept in a global variable. `var g: []u8  fn keep(s: []u8) { g = s }` -/
def keep : Prog := ⟨[⟨view, true, .nil⟩], [
  ⟨[view], .unit, [], .set (.glob 0) (.get (.var 0))⟩,
  ⟨[], .unit, [], .seq
    (.decl (.arr 1 u8) (.seq (.set (.var 0) (.start (.arr 1 u8))) (.decl u16 (.seq (.set (.var 1) (.lit u16 0)) (.decl u16 (.seq (.set (.var 2) (.lit u16 1))
      (.decl view (.seq (.set (.var 3) (.cutA false (.var 0) 1 1 2)) (.decl .unit (.set (.var 4) (.call 0 [3])))))))))))
    (.decl u16 (.seq (.set (.var 0) (.lit u16 0)) (.decl u8 (.set (.var 1) (.get (.at (.glob 0) 0))))))⟩], 1⟩

/-- Rule 5: the result looks at another parameter than `from` says. `fn pick(a: &u8, b: &u8) -> &u8 from a { return b }` -/
def other : Prog := ⟨[], [⟨[.ref false u8, .ref false u8], .ref false u8, [0], .ret 1⟩,
  ⟨[], .unit, [], .decl u8 (.seq (.set (.var 0) (.lit u8 1)) (.decl (.ref false u8) (.seq
    (.decl u8 (.seq (.set (.var 2) (.lit u8 2)) (.decl (.ref false u8) (.decl (.ref false u8) (all [
      .set (.var 3) (.lend false (.var 0)), .set (.var 4) (.lend false (.var 2)), .set (.var 1) (.call 0 [3, 4])])))))
    (.decl u8 (.set (.var 2) (.get (.deref (.var 1))))))))⟩], 1⟩

/-- Rule 5: a parameter is kept where another one leads. `fn keep(h: &mut []u8, s: []u8) { h.* = s }` -/
def into : Prog := ⟨[], [⟨[.ref true (.ref false u8), .ref false u8], .unit, [], .set (.deref (.var 0)) (.get (.var 1))⟩,
  ⟨[], .unit, [], .decl u8 (.seq (.set (.var 0) (.lit u8 1)) (.decl (.ref false u8) (all [.set (.var 1) (.lend false (.var 0)),
    .decl u8 (.seq (.set (.var 2) (.lit u8 2)) (.decl (.ref true (.ref false u8)) (.decl (.ref false u8) (all [
      .set (.var 3) (.lend true (.var 1)), .set (.var 4) (.lend false (.var 2)), .decl .unit (.set (.var 5) (.call 0 [3, 4]))])))),
    .decl u8 (.set (.var 2) (.get (.deref (.var 1))))])))⟩], 1⟩

/-- A variable without a value is used: also by way of a function that it is lent to. -/
def unset : Prog := ⟨[], [⟨[.ref false u8], u8, [], .decl u8 (.seq (.set (.var 1) (.get (.deref (.var 0)))) (.ret 1))⟩,
  ⟨[], .unit, [], .decl u8 (.decl (.ref false u8) (.seq (.set (.var 1) (.lend false (.var 0))) (.decl u8 (.set (.var 2) (.call 0 [1])))))⟩], 1⟩

/-- What two parameters share. `fn f(p: &mut P, q: &W) -> &u8 from q { p.a.* = p.x  return q.* }` with `p.a` leading to what `q` leads to: taken by
itself, refused where it is called so. This is the one place where two ways to one thing matter to memory. -/
def shared : Prog := ⟨[], [⟨[.ref true (.pair (.ref true (.ref false u8)) (.ref false u8)), .ref false (.ref false u8)], .ref false u8, [1],
    .seq (.set (.deref (.fld (.deref (.var 0)) false)) (.get (.fld (.deref (.var 0)) true))) (.decl (.ref false u8) (.seq (.set (.var 2) (.get (.deref (.var 1)))) (.ret 2)))⟩,
  ⟨[], .unit, [], .decl u8 (.seq (.set (.var 0) (.lit u8 1)) (.decl (.ref false u8) (.decl (.ref false u8) (all [
    .set (.var 1) (.lend false (.var 0)),
    .decl u8 (.seq (.set (.var 3) (.lit u8 2)) (.decl (.ref false u8) (.decl (.ref true (.ref false u8)) (.decl (.pair (.ref true (.ref false u8)) (.ref false u8))
      (.decl (.ref true (.pair (.ref true (.ref false u8)) (.ref false u8))) (.decl (.ref false (.ref false u8)) (all [
        .set (.var 4) (.lend false (.var 3)), .set (.var 5) (.lend true (.var 1)), .set (.var 6) (.mk 5 4), .set (.var 7) (.lend true (.var 6)),
        .set (.var 8) (.lend false (.var 1)), .set (.var 2) (.call 0 [7, 8])]))))))),
    .decl u8 (.set (.var 3) (.get (.deref (.var 2))))]))))⟩], 1⟩

/-- Rules 1 and 7: the value changes while it is looked at, and an `&mut` is used twice. Refused, and no memory breaks. -/
def twice : Prog := ⟨[], [⟨[], .unit, [], .decl u8 (.seq (.set (.var 0) (.lit u8 1)) (.decl (.ref true u8) (.decl (.ref true u8) (.decl u8 (all [
  .set (.var 1) (.lend true (.var 0)), .set (.var 2) (.get (.var 1)), .set (.var 0) (.lit u8 2), .set (.var 3) (.get (.deref (.var 1))), .set (.deref (.var 2)) (.lit u8 3)])))))⟩], 0⟩

/-- An index outside stops the program. -/
def outside : Prog := ⟨[⟨.arr 2 u8, true, .pair (.num 1) (.pair (.num 2) .unit)⟩], [⟨[], .unit, [], .decl u8 (.seq (.set (.var 0) (.lit u8 2)) (.decl u8 (.set (.var 1) (.get (.idx (.glob 0) 2 0)))))⟩], 0⟩

theorem goods : (good sum && good cut) = true := by decide +kernel
theorem bads : (bad longer && bad own && bad keep && bad other && bad into && bad unset && bad shared) = true := by decide +kernel
theorem only_strict : (!twice.taken && twice.takenBy false && says twice 200 == "done") = true := by decide +kernel
theorem stops : (outside.taken && says outside 200 == "stop") = true := by decide +kernel

/-- So the theorem says something of them. -/
theorem sum_safe : sum.Safe := taken_safe sum (by decide +kernel)
theorem cut_safe : cut.Safe := taken_safe cut (by decide +kernel)
end KuCore.Examples
