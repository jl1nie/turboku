import Ku.Syntax
/-! Reads the tree as `safe/dump.rs` writes it: what Rust shows of it with `{:?}`, as words. -/
namespace Ku.Syntax
/-- What Rust shows of any value. -/
inductive D
  | wd (s : String)
  | tx (s : String)
  | cs (n : String) (l : List D)
  | rc (n : String) (l : List (String × D))
  | ls (l : List D)
  deriving Inhabited, Repr
abbrev Ts := List String
mutual
partial def dOne : Ts → D × Ts
  | "[" :: r => let (l, r) := dMany "]" r; (.ls l, r)
  | "(" :: r => let (l, r) := dMany ")" r; (.cs "" l, r)
  | t :: r =>
    if t.startsWith "\"" then (.tx ((t.drop 1).toString.replace "~" " "), r) else
    match r with
    | "(" :: q => let (l, q) := dMany ")" q; (.cs t l, q)
    | "{" :: q => let (l, q) := dFields q; (.rc t l, q)
    | _ => (.wd t, r)
  | [] => (.wd "", [])
partial def dMany (e : String) : Ts → List D × Ts
  | [] => ([], [])
  | "," :: r => dMany e r
  | t :: r => if t = e then ([], r) else let (a, q) := dOne (t :: r); let (l, q) := dMany e q; (a :: l, q)
partial def dFields : Ts → List (String × D) × Ts
  | "}" :: r => ([], r)
  | "," :: r => dFields r
  | n :: ":" :: r => let (a, q) := dOne r; let (l, q) := dFields q; ((n, a) :: l, q)
  | r => ([], r)
end
/-- Reads or says what it does not know. -/
abbrev M := Except String
def D.get (d : D) (n : String) : M D := match d with | .rc _ l => (match l.lookup n with | some x => .ok x | _ => .error s!"no field {n}") | _ => .error s!"no fields for {n}"
def D.nm : D → String | .wd s | .cs s _ | .rc s _ => s | _ => "?"
def str : D → M String | .tx s => .ok s | d => .error s!"text: {d.nm}"
def bool : D → M Bool | .wd "true" => .ok true | .wd "false" => .ok false | d => .error s!"bool: {d.nm}"
def int : D → M Int | .wd s => (match s.toInt? with | some n => .ok n | _ => .error s!"int: {s}") | d => .error s!"int: {d.nm}"
def nat (d : D) : M Nat := do return (← int d).toNat
def opt (f : D → M α) : D → M (Option α) | .wd "None" => .ok none | .cs "Some" [d] => do return some (← f d) | d => .error s!"option: {d.nm}"
def list (f : D → M α) : D → M (List α) | .ls l => l.mapM f | d => .error s!"list: {d.nm}"
def pair (f : D → M α) (g : D → M β) : D → M (α × β) | .cs "" [a, b] => do return (← f a, ← g b) | d => .error s!"pair: {d.nm}"
def binOp (d : D) : M BinOp := match d.nm with
  | "Add" => .ok .add | "Sub" => .ok .sub | "Mul" => .ok .mul | "Div" => .ok .div | "Rem" => .ok .rem | "And" => .ok .and | "Or" => .ok .or | "Xor" => .ok .xor
  | "Shl" => .ok .shl | "Shr" => .ok .shr | "Eq" => .ok .eq | "Ne" => .ok .ne | "Lt" => .ok .lt | "Le" => .ok .le | "Gt" => .ok .gt | "Ge" => .ok .ge
  | "LAnd" => .ok .lAnd | "LOr" => .ok .lOr | n => .error s!"BinOp {n}"
def unOp (d : D) : M UnOp := match d.nm with | "Neg" => .ok .neg | "Not" => .ok .not | "LNot" => .ok .lNot | n => .error s!"UnOp {n}"
def lend (d : D) : M Lend := match d.nm with | "No" => .ok .no | "Read" => .ok .read | "Write" => .ok .write | n => .error s!"Lend {n}"
partial def pat : D → M Pat
  | .cs "Name" [n] => do return .name (← str n) | .cs "Mut" [n] => do return .mut (← str n) | .cs "Both" [l] => do return .both (← list pat l) | d => .error s!"Pat {d.nm}"
mutual
partial def tk (d : D) : M TK := do match ← d.get "k" with
  | .cs "Name" [n] => return .name (← str n)
  | .cs "Gen" [n, l] => return .gen (← str n) (← list tk l)
  | .cs "Ptr" [t] => return .ptr (← tk t)
  | .cs "Lent" [t, b] => return .lent (← tk t) (← bool b)
  | .cs "Ref" [t] => return .ref (← tk t)
  | .cs "Arr" [n, t] => return .arr (← ek n) (← tk t)
  | .cs "Slice" [t, b] => return .slice (← tk t) (← bool b)
  | .cs "List" [n, t] => return .list (← ek n) (← tk t)
  | .cs "Fn" [l, r] => return .fn (← list (pair tk lend) l) (← opt tk r)
  | k => .error s!"TK {k.nm}"
partial def ek (d : D) : M EK := do match ← d.get "k" with
  | .cs "Int" [n] => return .int (← int n)
  | .cs "Bool" [b] => return .bool (← bool b)
  | .cs "Str" [l] => return .str (← list nat l)
  | .cs "Name" [n] => return .name (← str n)
  | .cs "Un" [o, a] => return .un (← unOp o) (← ek a)
  | .cs "Bin" [o, a, b] => return .bin (← binOp o) (← ek a) (← ek b)
  | .cs "Call" [f, l] => return .call (← str f) (← list ek l)
  | .cs "Index" [a, i] => return .index (← ek a) (← ek i)
  | .cs "Slice" [a, x, y] => return .slice (← ek a) (← opt ek x) (← opt ek y)
  | .cs "Field" [a, n] => return .field (← ek a) (← str n)
  | .cs "Deref" [a] => return .deref (← ek a)
  | .cs "Print" [t, l] => return .print (← opt ek t) (← list (pair ek (opt int)) l)
  | .cs "Try" [a, t] => return .try_ (← ek a) (← opt (list nat) t)
  | .cs "Addr" [a] => return .addr (← ek a)
  | .cs "AddrMut" [a] => return .addrMut (← ek a)
  | .cs "Ref" [a, b] => return .ref (← ek a) (← bool b)
  | .cs "Mut" [a] => return .mut (← ek a)
  | .cs "As" [a, t] => return .as (← ek a) (← tk t)
  | .cs "New" [a] => return .new (← ek a)
  | .cs "SizeOf" [t] => return .sizeOf (← tk t)
  | .cs "Variant" [e, v, l] => return .variant (← str e) (← str v) (← list ek l)
  | .cs "CallP" [f, l] => return .callP (← ek f) (← list ek l)
  | .cs "Closure" [p, b, o] => return .closure (← list pat p) (← list sk b) (← bool o)
  | .cs "Range" [a, b] => return .range (← ek a) (← ek b)
  | .cs "Let" [p, x] => return .let_ (← ek p) (← ek x)
  | .cs "Unsafe" [a] => return .unsafe_ (← ek a)
  | .cs "Stmt" [s] => return .stmt (← sk s)
  | .cs "List" [l] => return .list (← list ek l)
  | k => .error s!"EK {k.nm}"
partial def sk (d : D) : M SK := do
  let b := list sk
  match ← d.get "k" with
  | .rc "Var" l => let d := D.rc "" l; return .var (← str (← d.get "name")) (← bool (← d.get "mutable")) (← opt tk (← d.get "ty")) (← opt ek (← d.get "init"))
  | .rc "Take" l => let d := D.rc "" l; return .take (← bool (← d.get "mutable")) (← str (← d.get "name")) (← list ek (← d.get "parts")) (← ek (← d.get "init"))
  | .rc "LetElse" l => let d := D.rc "" l; return .letElse (← bool (← d.get "mutable")) (← ek (← d.get "pat")) (← ek (← d.get "init")) (← b (← d.get "other"))
  | .cs "Assign" [a, o, e] => return .assign (← ek a) (← opt binOp o) (← ek e)
  | .cs "Expr" [e] => return .expr (← ek e)
  | .cs "If" [c, x, y] => return .if_ (← ek c) (← b x) (← b y)
  | .cs "While" [c, x] => return .while_ (← ek c) (← b x)
  | .cs "Loop" [x] => return .loop (← b x)
  | .rc "For" l => let d := D.rc "" l; return .for_ (← str (← d.get "var")) (← ek (← d.get "lo")) (← ek (← d.get "hi")) (← b (← d.get "body"))
  | .rc "Each" l => let d := D.rc "" l; return .each (← str (← d.get "var")) (← lend (← d.get "by_ref")) (← ek (← d.get "arr")) (← b (← d.get "body"))
  | .rc "Chain" l => let d := D.rc "" l; return .chain (← pat (← d.get "pat")) (← ek (← d.get "over")) (← b (← d.get "body"))
  | .cs "Match" [e, l, o] => return .match_ (← ek e) (← list (pair (list ek) b) l) (← opt b o)
  | .cs "Break" [e] => return .break_ (← opt ek e)
  | .wd "Continue" => return .continue_
  | .cs "Return" [e] => return .return_ (← opt ek e)
  | .cs "Block" [x] => return .block (← b x)
  | .cs "Unsafe" [x] => return .unsafe_ (← b x)
  | k => .error s!"SK {k.nm}"
end
def fst (f : D → M α) : D → M α | .cs "" (a :: _) => f a | d => .error s!"first: {d.nm}"
def param : D → M Param | .cs "" [n, t, l, m] => do return ⟨← str n, ← tk t, ← lend l, ← bool m⟩ | _ => .error "param"
def top (d : D) : M Top := do
  let i ← (← d.get "item") |> fun i => match i with
    | .cs "Func" [d] => do return Item.func { bare := ← bool (← d.get "bare"), root := ← bool (← d.get "root"), name := ← str (← d.get "name"), params := ← list param (← d.get "params"), ret := ← opt tk (← d.get "ret"), from_ := ← opt (list (fst str)) (← d.get "from"), never := ← bool (← d.get "never"), body := ← list sk (← d.get "body"), text := (← d.get "text").nm != "None" }
    | .rc "Global" l => let d := D.rc "" l; do return .global (← str (← d.get "name")) (← bool (← d.get "mutable")) (← opt tk (← d.get "ty")) (← opt ek (← d.get "init"))
    | .rc "Const" l => let d := D.rc "" l; do return .const (← str (← d.get "name")) (← opt tk (← d.get "ty")) (← ek (← d.get "val"))
    | .rc "Struct" l => let d := D.rc "" l; do return .struct (← str (← d.get "name")) (← bool (← d.get "own")) (← list str (← d.get "params")) (← list (pair str tk) (← d.get "fields")) (← opt (fst str) (← d.get "drop")) (← opt (fst str) (← d.get "next")) (← opt (fst str) (← d.get "room"))
    | .rc "Enum" l => let d := D.rc "" l; do
      let v : D → M (String × List TK) := fun | .cs "" (n :: t :: _) => do return (← str n, ← list tk t) | _ => .error "variant"
      return .enum (← str (← d.get "name")) (← list str (← d.get "params")) (← list (pair str tk) (← d.get "common")) (← list v (← d.get "variants")) (← opt (fst str) (← d.get "room"))
    | k => .error s!"Item {k.nm}"
  return { item := i, pub := ← bool (← d.get "public"), module := ← nat (← d.get "module") }
def Program.read (t : String) : M Program := do
  let ls := (t.splitOn "\n").filter (·.startsWith "T ")
  ls.mapM fun l => top (dOne ((l.splitOn " ").drop 1 |>.filter (· ≠ ""))).1
end Ku.Syntax
