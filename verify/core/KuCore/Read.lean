import KuCore.Judge
import KuCore.Run
/-! Reads the programs that `examples/tocore.py` writes, and says of each what the rules and the machine say. No proof uses it. -/
namespace KuCore
inductive S | w (s : String) | l (xs : List S)
  deriving Inhabited
abbrev R := Except String
partial def many (acc : List S) : List String → List S × List String
  | [] => (acc.reverse, [])
  | ")" :: r | "]" :: r => (acc.reverse, r)
  | "(" :: r | "[" :: r => let (x, r) := many [] r; many (.l x :: acc) r
  | t :: r => many (.w t :: acc) r
def nat : S → R Nat | .w s => (match s.toNat? with | some n => .ok n | _ => .error s) | _ => .error "nat"
def int : S → R Int | .w s => (match s.toInt? with | some n => .ok n | _ => .error s) | _ => .error "int"
def flag (s : S) : R Bool := return (← nat s) != 0
partial def ty : S → R Ty
  | .l (.w "int" :: s :: b :: _) => return .int (← flag s) (← nat b)
  | .l [.w "bool"] => .ok .bool | .l [.w "unit"] => .ok .unit
  | .l [.w "pair", a, b] => return .pair (← ty a) (← ty b)
  | .l [.w "alt", a, b] => return .alt (← ty a) (← ty b)
  | .l [.w "list", n, t] => return .list (← nat n) (← ty t)
  | .l [.w "arr", n, t] => return .arr (← nat n) (← ty t)
  | .l [.w "node", n] => return .node (← nat n)
  | .l [.w "ref", m, t] => return .ref (← flag m) (← ty t)
  | .l [.w "own", n, t] => return .own (← nat n) (← ty t)
  | .l [.w "slice", m, t] => return .slice (← flag m) (← ty t)
  | .l [.w "fun", k, n] => return .fn (← flag k) (← nat n)
  | _ => .error "type"
partial def value : S → R Val
  | .l [.w "num", n] => return .num (← int n) | .l [.w "unit"] => .ok .unit | .l [.w "nil"] => .ok .nil
  | .l [.w "gap", n, t] => return .gap (← nat n) (← ty t) true
  | .l [.w "pair", a, b] => return .pair (← value a) (← value b)
  | .l [.w "tag", a, b, c, v] => return .tag (← ty a) (← ty b) (← flag c) (← value v)
  | .l [.w "many", n, v] => do let v ← value v; return (← nat n).fold (fun _ _ r => Val.pair v r) .unit
  | _ => .error "value"
def op : S → R Op
  | .w "add" => .ok .add | .w "sub" => .ok .sub | .w "mul" => .ok .mul | .w "div" => .ok .div | .w "mod" => .ok .mod | .w "and" => .ok .and
  | .w "or" => .ok .or | .w "xor" => .ok .xor | .w "shl" => .ok .shl | .w "shr" => .ok .shr | .w "eq" => .ok .eq | .w "ne" => .ok .ne
  | .w "lt" => .ok .lt | .w "le" => .ok .le | .w "gt" => .ok .gt | .w "ge" => .ok .ge | _ => .error "op"
partial def plc : S → R Place
  | .l [.w "var", x] => return .var (← nat x) | .l [.w "glob", x] => return .glob (← nat x)
  | .l [.w "fld", p, b] => return .fld (← plc p) (← flag b) | .l [.w "idx", p, n, x] => return .idx (← plc p) (← nat n) (← nat x)
  | .l [.w "deref", p] => return .deref (← plc p) | .l [.w "at", p, x] => return .at (← plc p) (← nat x)
  | .l [.w "ent", p, x] => return .ent (← plc p) (← nat x) | .l [.w "com", p] => return .com (← plc p)
  | _ => .error "place"
def xp : S → R Exp
  | .l [.w "lit", t, n] => return .lit (← ty t) (← int n) | .l [.w "unit"] => .ok .unit | .l [.w "ask", t] => return .ask (← ty t) | .l [.w "start", t] => return .start (← ty t)
  | .l [.w "op", s, b, o, x, y] => return .op (← flag s) (← nat b) (← op o) (← nat x) (← nat y)
  | .l [.w "conv", t, x] => return .conv (← ty t) (← nat x) | .l [.w "get", p] => return .get (← plc p) | .l [.w "swap", p, x] => return .swap (← plc p) (← nat x)
  | .l [.w "lend", m, p] => return .lend (← flag m) (← plc p)
  | .l [.w "cutA", m, p, n, l, h] => return .cutA (← flag m) (← plc p) (← nat n) (← nat l) (← nat h)
  | .l [.w "cutS", m, p, l, h] => return .cutS (← flag m) (← plc p) (← nat l) (← nat h)
  | .l [.w "cutL", m, p, l, h] => return .cutL (← flag m) (← plc p) (← nat l) (← nat h)
  | .l [.w "count", p] => return .count (← plc p) | .l [.w "push", p, x] => return .push (← plc p) (← nat x) | .l [.w "last", p] => return .last (← plc p)
  | .l [.w "len", p] => return .len (← plc p) | .l [.w "mk", x, y] => return .mk (← nat x) (← nat y)
  | .l [.w "is", p, j] => return .is (← plc p) (← nat j)
  | .l [.w "own", n, x] => return .own (← nat n) (← nat x) | .l [.w "apart", n, x] => return .apart (← nat n) (← nat x)
  | .l [.w "inj", t, j, x] => return .inj (← ty t) (← nat j) (← nat x)
  | .l [.w "new", n, j, x] => return .new (← nat n) (← nat j) (← nat x) | .l [.w "same", x, y] => return .same (← nat x) (← nat y)
  | .l [.w "call", f, .l xs] => return .call (← nat f) (← xs.mapM nat)
  | .l [.w "fun", k, n, f, t, x] => return .fn (← flag k) (← nat n) (← nat f) (← ty t) (← nat x)
  | .l [.w "via", x, .l xs] => return .via (← nat x) (← xs.mapM nat)
  | _ => .error "expression"
def how : S → R (Option Bool) | .w "none" => .ok none | h => return some (← flag h)
partial def st : S → R Stmt
  | .l [.w "skip"] => .ok .skip | .l [.w "seq", a, b] => return .seq (← st a) (← st b) | .l [.w "decl", t, b] => return .decl (← ty t) (← st b)
  | .l [.w "set", p, e] => return .set (← plc p) (← xp e) | .l [.w "ite", x, a, b] => return .ite (← nat x) (← st a) (← st b) | .l [.w "loop", b] => return .loop (← st b)
  | .l [.w "case", p, j, h, a, b] => return .case (← plc p) (← nat j) (← how h) (← st a) (← st b)
  | .l [.w "look", p, j, h, a, b] => return .look (← plc p) (← nat j) (← how h) (← st a) (← st b)
  | .l [.w "split", x, b] => return .split (← nat x) (← st b)
  | .l [.w "brk"] => .ok .brk | .l [.w "cont"] => .ok .cont | .l [.w "ret", x] => return .ret (← nat x) | .l [.w "stop"] => .ok .stop
  | _ => .error "statement"
def prog : S → R Prog
  | .l [.w "prog", .l gs, .l fs, m, .l ns, .l ss] => return ⟨← gs.mapM fun | .l [.w "glob", t, m, v] => return ⟨← ty t, ← flag m, ← value v⟩ | _ => .error "global",
      ← fs.mapM fun | .l [.w "fn", .l ps, r, .l src, b] => return ⟨← ps.mapM ty, ← ty r, ← src.mapM nat, ← st b⟩ | _ => .error "function", ← nat m,
      ← ns.mapM fun | .l [.w "type", c, .l vs] => return ⟨← ty c, ← vs.mapM ty⟩ | _ => .error "node type",
      ← ss.mapM fun | .l [.w "sig", .l ps, r, .l src] => return ⟨← ps.mapM ty, ← ty r, ← src.mapM nat⟩ | _ => .error "signature"⟩
  | _ => .error "program"
def readProg (s : String) : R Prog := match (many [] ((s.splitOn " ").filter (· ≠ ""))).1 with | [x] => prog x | _ => .error "one program"
/-- The first statement that the rules refuse, and what is known there. -/
partial def why (strict : Bool) (P : Prog) (F : Fn) (A : Ctx) (s : Stmt) : Option (Stmt × Ctx) :=
  if (stmt strict P F A s).isSome then none else
  match s with
  | .seq a b => match stmt strict P F A a with
    | none => why strict P F A a
    | some o => o.next.bind fun B => why strict P F B b
  | .decl t b => why strict P F (A ++ [(t, .empty)]) b
  | .ite x a b => (if tyAt A x = some .bool then (why strict P F (nums strict A [x]) a).orElse fun _ => why strict P F (nums strict A [x]) b else none).orElse fun _ => some (.ite x .skip .skip, A)
  | .case p j how a b =>
    let d := (do
      let i ← place P A p
      let u ← i.ty.variant j
      if !filled A i.rs then none else
      let N := nums strict A p.nums
      let B := touch strict N i.x i.way false true
      let g ← held strict A i u how N B
      some (g, B))
    match d with
    | none => some (.case p j how .skip .skip, A)
    | some (g, B) => ((why strict P F (g.A ++ [(g.ty, .has g.rs g.ls)]) a).orElse fun _ => why strict P F B b).orElse fun _ => some (.case p j how .skip .skip, A)
  | .look p j how a b =>
    let d := (do
      let i ← place P A p
      let .node n := i.ty | none
      let u ← (← P.nodes[n]?).variants[j]?
      if !filled A i.rs then none else
      let B := touch strict (nums strict A p.nums) i.x i.way false true
      some (← seen A u how B, B))
    match d with
    | none => some (.look p j how .skip .skip, A)
    | some (g, B) => ((why strict P F (g.A ++ [(g.ty, .has g.rs g.ls)]) a).orElse fun _ => why strict P F B b).orElse fun _ => some (.look p j how .skip .skip, A)
  | .split x b => match (do
      let .pair s t := (← A[x]?).1 | none
      let (A, u, v) ← halve strict A x s t
      some (A ++ [(s, u)] ++ [(t, v)])) with
    | none => some (.split x .skip, A)
    | some B => (why strict P F B b).orElse fun _ => some (.split x .skip, B)
  | .loop b => (why strict P F A b).orElse fun _ =>
      -- The state that the turns come to.
      let rec go : Nat → Ctx → Option (Stmt × Ctx)
        | 0, I => some (.loop .skip, I)
        | n + 1, I => match stmt strict P F I b with
          | none => why strict P F I b
          | some o => match joinO (some I) (joinO o.next o.cont) with | some J => go n J | none => none
      go 64 A
  | s => some (s, A)
def whyFn (strict : Bool) (P : Prog) (F : Fn) : String := match why strict P F F.start F.body with
  | some (s, A) => (toString (repr s) ++ " WITH " ++ toString (repr A)).replace "\n" " " |>.replace "KuCore." ""
  | none => "its end"
/-- For each kind of node `m` places, and `new` takes them in turn. With few of them nearly every node is used again while it is still looked at. -/
def places (P : Prog) (m : Nat) : List (Nat × Nat) :=
  (P.nodes.zipIdx.map fun (N, n) => (List.range N.variants.length).flatMap fun j => List.replicate m (n, j)).flatten
def turn (P : Prog) (m : Nat) : Nat → Nat × Nat → Nat :=
  let l := (places P m).toArray
  fun t k => P.globs.length + (l.findIdx? (· == k)).getD 0 + t % m
/-- With these places, this fuel: how it ends. -/
def went (P : Prog) (m n : Nat) : String :=
  match P.run (fun n => (n * 7919 : Nat) % 23) (fun t a k => (t * 31 + a.way.length * 7 + k * 5 + 3 : Nat) % 251) (places P m) (turn P m) n with
  | .ok _ σ => "done" ++ (if P.nodes.isEmpty then String.join ((List.range P.globs.length).filterMap fun o => match σ.cell o with | some (.num n) => some s!" {n}" | _ => none) else "") | .stop => "stop" | .broken => "BROKEN" | .fuel => "fuel"
/-- And with one or two places for each kind, as far as it comes: a tree may lead back to itself then. -/
def tries (P : Prog) : String :=
  if P.nodes.isEmpty then went P 1 3000 else if went P 1 60 == "BROKEN" || went P 2 60 == "BROKEN" then "BROKEN" else went P 97 400
end KuCore
open KuCore
/-- `FILE`: what the rules and the machine say of each program. `FILE judge`: only the rules. `FILE why`: also where
a function is not as it has to be. -/
def main (args : List String) : IO Unit := do
  let h ← IO.FS.Handle.mk args[0]! .read
  let how := args.getD 1 ""
  repeat do
    let l ← h.getLine
    if l.isEmpty then break
    match (l.trimAsciiEnd.toString.splitOn "\t") with
    | [n, said, p] =>
      if p.startsWith "outside" then IO.println s!"{n}\t{said}\t{p}" else
      match readProg p with
      | .error e => IO.println s!"{n}\t{said}\tunread {e}"
      | .ok P =>
        -- `rules`: what global variables begin with is not asked. The Rust version writes its own form of a program without that.
        let taken := fun strict => if how == "rules" then P.fns.all (fnOk strict P) && (match P.fns[P.main]? with | some F => F.params.isEmpty | none => false) else P.takenBy strict
        let a := taken true; let b := taken false
        let bad := (P.fns.zipIdx.filter fun f => !fnOk true P f.1).map (·.2)
        let r := if how == "judge" || how == "rules" || !a && !b then "-" else tries P
        if how == "why" then
          for (f, i) in P.fns.zipIdx do if !fnOk true P f then IO.println s!"   fn {i}: {whyFn true P f}"
        IO.println s!"{n}\t{said}\t{if a then "takes" else s!"refuses {bad}"}\t{if b then "takes" else "refuses"}\t{r}"
    | l => throw (IO.userError s!"{l.length} parts in a line")
